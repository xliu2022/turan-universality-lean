#!/usr/bin/env python3
"""Audit a frozen, explicitly listed V5 clocked-density-dichotomy checkpoint.

The preceding checkpoint's lexer is reused unchanged.  This audit checks actual
kernel declarations, not only successful builds.  The target statement remains
a definition, and its axiom audit does not prove it.
"""
from __future__ import annotations
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REPO = next(p for p in HERE.parents if (p / "lakefile.toml").is_file())
BASE = "5f02013fc52af33d5593d0bee086524601950a70"
EXCLUDED = {'TuranUniversality/StructuralThree/ClockedCommonFrames.lean', 'TuranUniversality/StructuralThree/StructuralCylinderRelations.lean', 'TuranUniversality/StructuralThree/OrdinaryFrameDensity.lean', 'TuranUniversality/StructuralThree/PhysicalSubcoreBounds.lean', 'TuranUniversality/StructuralThree/CoreReservoirComparison.lean'}
GROUPS = {
    "three": "TuranUniversality/StructuralThree",
    "suspension": "TuranUniversality/StructuralSuspension",
    "computation": "TuranUniversality/Computation",
    "effective": "TuranUniversality/Effective",
    "target": "TuranUniversality/RegistryStructuralV5Statement.lean",
}
PARSER = HERE.parent / "v5-causal-cylinder-2026-12-10/prepare-audit.py"
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location("ordinary_baseline_audit", PARSER)
assert spec and spec.loader
scanner = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = scanner
spec.loader.exec_module(scanner)
audit = scanner.audit

def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()

def git(*args: str) -> bytes:
    return subprocess.run(["git", *args], cwd=REPO, check=True, capture_output=True).stdout

def preserve() -> dict:
    paths = git("ls-tree", "-r", "--name-only", BASE).decode().splitlines()
    controls = set(scanner.PROTECTED_CONTROLS)
    allowed = {"TuranUniversality/StructuralThree.lean"}
    import_only = "__no_import_only_exception__"
    checked = []
    for name in paths:
        if (name.endswith(".lean") or name in controls) and name not in allowed:
            before = git("show", f"{BASE}:{name}")
            after = (REPO / name).read_bytes()
            if name == import_only:
                strip = lambda b: b"\n".join(x for x in b.split(b"\n") if not x.startswith(b"public import "))
                audit.require(strip(before) == strip(after), "Grounded proof body changed")
                checked.append({"file": name, "proof_body_unchanged": True,
                                "before_sha256": digest(before), "after_sha256": digest(after)})
            else:
                audit.require(before == after, f"protected baseline file changed: {name}")
                checked.append({"file": name, "unchanged": True, "sha256": digest(after)})
    return {"baseline": BASE, "checked": len(checked), "files": checked,
            "integration_exception": sorted(allowed),
            "import_only_exception": import_only}

def generate() -> None:
    frozen = {}
    all_names = set()
    for group, path in GROUPS.items():
        root = REPO / path
        files = [root] if root.is_file() else sorted(root.glob("*.lean"))
        files = [p for p in files if str(p.relative_to(REPO)) not in EXCLUDED]
        entries, private, modules = [], [], []
        for p in files:
            relative = str(p.relative_to(REPO))
            public, local = scanner.scan_source(p.read_text(), relative)
            entries.extend(public)
            private.extend(local)
            modules.append({"file": relative, "sha256": digest(p.read_bytes())})
        names = [e["name"] for e in entries]
        audit.require(len(set(names)) == len(names), f"duplicate declaration in {group}")
        audit.require(not all_names.intersection(names), "declaration duplicated across groups")
        all_names.update(names)
        driver = "module\n\n" + "\n".join(
            "import " + str(p.relative_to(REPO).with_suffix("")).replace("/", ".") for p in files)
        driver += "\n\nset_option maxRecDepth 8000\n\n"
        driver += "\n".join("#print axioms " + n for n in names) + "\n"
        (HERE / f"{group}-axioms.lean").write_text(driver)
        inventory = {"modules": modules, "entries": entries, "private": private,
                     "public_count": len(entries), "theorems": sum(e["kind"] in {"theorem", "lemma"} for e in entries),
                     "driver_sha256": digest(driver.encode())}
        (HERE / f"{group}-inventory.json").write_text(json.dumps(inventory, indent=2) + "\n")
        frozen[group] = {"modules": len(files), "declarations": len(entries), "theorems": inventory["theorems"]}
    preservation = preserve()
    (HERE / "preservation.json").write_text(json.dumps(preservation, indent=2) + "\n")
    metadata = {"baseline": BASE, "groups": frozen, "public_count": len(all_names),
                "generator_sha256": digest(Path(__file__).read_bytes()),
                "excluded_active_sources": sorted(EXCLUDED),
                "target_status": "definition only; structuralV5Statement is not proved"}
    (HERE / "snapshot.json").write_text(json.dumps(metadata, indent=2) + "\n")
    print(json.dumps(metadata, indent=2))

def check() -> None:
    meta = json.loads((HERE / "snapshot.json").read_text())
    audit.require(meta["generator_sha256"] == digest(Path(__file__).read_bytes()), "generator changed")
    results = {}
    for group in GROUPS:
        inv = json.loads((HERE / f"{group}-inventory.json").read_text())
        for m in inv["modules"]:
            audit.require(digest((REPO / m["file"]).read_bytes()) == m["sha256"], f"frozen source changed: {m['file']}")
        audit.require(digest((HERE / f"{group}-axioms.lean").read_bytes()) == inv["driver_sha256"], "audit driver changed")
        log = (HERE / f"{group}-axioms.log").read_bytes()
        results[group] = audit.verify_records(inv["entries"], audit.parse_log(log.decode()))
        results[group]["log_sha256"] = digest(log)
    audit.require(preserve() == json.loads((HERE / "preservation.json").read_text()), "baseline preservation changed")
    result = {"baseline": BASE, "groups": results,
              "all_covered_once": True, "standard_axioms_only": True,
              "allowed_axioms": sorted(audit.ALLOWED_AXIOMS),
              "target_proved": False}
    (HERE / "audit-result.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("command", choices=["generate", "check"])
    args = parser.parse_args()
    (generate if args.command == "generate" else check)()
