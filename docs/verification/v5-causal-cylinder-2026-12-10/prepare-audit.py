#!/usr/bin/env python3
"""Prepare and check the three V5 causal-cylinder declaration audits.

The existing time-energy lexer and its fixed 2748-name baseline are imported,
not copied or modified.  Inventories cover explicitly named public declarations
in every StructuralThree module, every StructuralSuspension module, and the
RegistryStructuralV5Statement module.  Generated Lean constructors/projections
and private declarations are not additional inventory entries.  An axiom audit
of the target specification does not prove that specification.

Commands, run from the repository root:
  python3 docs/verification/v5-causal-cylinder-2026-12-10/prepare-audit.py selftest
  python3 docs/verification/v5-causal-cylinder-2026-12-10/prepare-audit.py scan
  python3 docs/verification/v5-causal-cylinder-2026-12-10/prepare-audit.py generate

Only generate writes the three inventories, baseline-preservation.json, and
V5ThreeAxioms.lean / V5StructuralAxioms.lean / V5TargetAxioms.lean.  It never edits
an aggregate or a proof module.  Run the generated drivers with the pinned Lean
compiler after building the sources.  Then check all three logs:
  python3 .../prepare-audit.py check --three-log THREE --suspension-log SUSP \
      --target-log TARGET --result RESULT
One group may be checked with --group three|suspension|target --log LOG.  Without
explicit log paths, check uses GROUP-axioms.log in the inventory directory.

scan and selftest write no audit artifacts.  check writes only an explicitly
requested --result, after all checks pass.  Compiler/package verification and
source-policy checking remain separate required release checks.
"""

from __future__ import annotations

import argparse
from collections import Counter
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys


HERE = Path(__file__).resolve().parent
DEFAULT_REPO = next(p for p in HERE.parents if (p / "lakefile.toml").is_file())
PARSER_FILE = (HERE.parent / "v5-time-energy-phase-2026-12-10" /
               "prepare-v5-time-energy-phase-audit.py")
BASE = "1cb677a87cb4806f36169f5bf32f9e971f281f2d"
SCHEMA_VERSION = 1
GROUPS = {
    "three": {"source": "TuranUniversality/StructuralThree",
              "driver": "V5ThreeAxioms.lean", "old_modules": 218, "old_names": 2748},
    "suspension": {"source": "TuranUniversality/StructuralSuspension",
                   "driver": "V5StructuralAxioms.lean", "old_modules": 53, "old_names": 447},
    "target": {"source": "TuranUniversality/RegistryStructuralV5Statement.lean",
               "driver": "V5TargetAxioms.lean", "old_modules": 0, "old_names": 0},
}
BASE_THREE_INVENTORY = (
    "docs/verification/v5-physical-grammar-phase-2026-12-10/"
    "v5-physical-grammar-phase-audit-expected.json")
BASE_SUSP_INVENTORY = (
    "docs/verification/structural-suspension-2026-12-09/"
    "v5-suspension-audit-expected.json")
BASE_SUSP_INVENTORY_SHA256 = "076b37b81706a128ee60539c4a1e2180a71e13e8297dfb75340a0863f3f74877"
BASE_SUSP_DRIVER_SHA256 = "be9ddfcd2a62696427c363be3d8fb2fcefae2e4a8d4e1a25678c4680391086ef"
MANUSCRIPT_SHA256 = "9a6245512416551ffdd1897fce782cb6bf7d52aaab1ba83e26d21bf79f41e291"
# These integration files may change relative to BASE, but are frozen by generate.
AGGREGATES = ("TuranUniversality/StructuralThree.lean",
              "TuranUniversality/StructuralSuspension.lean")
REGENERATED_OLD_DRIVERS = ("V5ThreeAxioms.lean", "V5StructuralAxioms.lean")
# All other tracked Lean files are protected as well as these non-Lean controls.
# READMEs and new phase reports may change.  Audit drivers are checked separately.
PROTECTED_CONTROLS = (
    "lean-toolchain", "lakefile.toml", "lake-manifest.json", "comparator.json",
    "scripts/verify-comparator.sh", "scripts/check-lean-sources.py",
    "source/turan_universality_V4.tex", "source/turan_universality_V5.tex",
    BASE_THREE_INVENTORY, BASE_SUSP_INVENTORY,
)

sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location("v5_causal_shared_audit_parser", PARSER_FILE)
if spec is None or spec.loader is None:
    raise RuntimeError(f"cannot load the existing audit parser: {PARSER_FILE}")
audit = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = audit
spec.loader.exec_module(audit)
require, digest, AuditError = audit.require, audit.digest, audit.AuditError


def git(repo: Path, *args: str, data: bytes | None = None) -> bytes:
    result = subprocess.run(["git", *args], cwd=repo, input=data, capture_output=True)
    require(result.returncode == 0,
            "git " + " ".join(args) + " failed: " + result.stderr.decode("utf-8", errors="replace"))
    return result.stdout


def baseline_paths(repo: Path) -> list[str]:
    require(git(repo, "rev-parse", f"{BASE}^{{commit}}").decode().strip() == BASE,
            "the required baseline commit is unavailable")
    names = git(repo, "ls-tree", "-r", "--name-only", "-z", BASE).split(b"\0")
    paths = [p.decode("utf-8") for p in names if p]
    require(all("\n" not in p and "\r" not in p for p in paths),
            "unsupported newline in a baseline path")
    return sorted(paths)


def baseline_blobs(repo: Path, paths: list[str]) -> dict[str, bytes]:
    """Read immutable baseline blobs in one process, preserving their bytes."""
    request = "".join(f"{BASE}:{p}\n" for p in paths).encode()
    response = git(repo, "cat-file", "--batch", data=request)
    blobs: dict[str, bytes] = {}
    offset = 0
    for path in paths:
        end = response.find(b"\n", offset)
        require(end >= 0, f"missing git object header: {path}")
        header = response[offset:end].split()
        require(len(header) == 3 and header[1] == b"blob" and header[2].isdigit(),
                f"baseline object is not an available blob: {path}")
        size = int(header[2])
        offset = end + 1
        require(response[offset + size:offset + size + 1] == b"\n",
                f"truncated git object: {path}")
        blobs[path] = response[offset:offset + size]
        offset += size + 1
    require(offset == len(response), "unexpected trailing data in git blob response")
    return blobs


def local_bytes(repo: Path, relative: str) -> bytes:
    path = repo / relative
    require(path.is_file() and not path.is_symlink(), f"regular file missing: {relative}")
    require(path.resolve().is_relative_to(repo.resolve()), f"file escapes repository: {relative}")
    return path.read_bytes()


def names_hash(names: list[str] | set[str]) -> str:
    return digest(("\n".join(sorted(names)) + "\n").encode())


def scan_source(text: str, relative: str) -> tuple[list[dict], list[dict]]:
    """Adapt compound Lean scopes to the unchanged shared lexical scanner.

    Lean's ``namespace A.B.C`` opens three scopes: ``end C`` leaves A.B
    active.  The old scanner treats a compound namespace as a single scope.
    Expand namespace/end names only in memory, then restore original source
    line numbers.  Declaration lines and columns are never rewritten.
    Quoted identifier components containing dots remain single components.
    """
    keywords, names = audit.without_attributes(
        audit.code_only(text), audit.code_only(text, mask_quoted_names=False))
    replacements: dict[int, tuple[int, int, str]] = {}
    for match in audit.COMMAND.finditer(keywords):
        command = match.group("command")
        if command not in {"namespace", "end"}:
            continue
        name, offset = audit.read_name(names, match.end(), same_line=True)
        if name is None:
            continue
        components = re.findall(audit.NAME_COMPONENT, name)
        require(".".join(components) == name, f"{relative}: unsupported scope identifier {name!r}")
        require(command != "namespace" or components[0] != "_root_",
                f"{relative}: root-qualified namespace requires a scanner extension")
        if len(components) <= 1:
            continue
        start = match.start("command")
        line = text.count("\n", 0, start) + 1
        line_start = text.rfind("\n", 0, start) + 1
        require(line not in replacements, f"{relative}:{line}: multiple scope commands on one line")
        order = components if command == "namespace" else reversed(components)
        replacements[line] = (start - line_start, offset + len(name) - line_start,
                              "\n".join(f"{command} {part}" for part in order))
    normalized, source_lines = [], []
    for line_number, line in enumerate(text.splitlines(keepends=True), 1):
        if line_number in replacements:
            start, end, replacement = replacements[line_number]
            line = line[:start] + replacement + line[end:]
        normalized.append(line)
        source_lines.extend([line_number] * len(line.splitlines(keepends=True)))
    public, private = audit.scan_source("".join(normalized), relative)
    for entry in public + private:
        entry["line"] = source_lines[entry["line"] - 1]
    return public, private


def baseline_metadata(group: str, blobs: dict[str, bytes]) -> dict:
    info = GROUPS[group]
    if group == "target":
        return {"commit": BASE, "modules": 0, "count": 0, "names": [],
                "names_sha256": names_hash([])}
    prefix = info["source"] + "/"
    sources = sorted(p for p in blobs if p.startswith(prefix) and p.endswith(".lean"))
    entries = [e for p in sources for e in scan_source(blobs[p].decode(), p)[0]]
    names = [e["name"] for e in entries]
    require(len(sources) == info["old_modules"] and len(names) == info["old_names"],
            f"{group} baseline source/declaration counts differ")
    require(len(names) == len(set(names)), f"duplicate names in the {group} baseline")
    driver = info["driver"]
    expected_file = BASE_THREE_INVENTORY if group == "three" else BASE_SUSP_INVENTORY
    expected_hash = (audit.BASELINE_EXPECTED_SHA256 if group == "three"
                     else BASE_SUSP_INVENTORY_SHA256)
    driver_hash = audit.BASELINE_DRIVER_SHA256 if group == "three" else BASE_SUSP_DRIVER_SHA256
    require(digest(blobs[expected_file]) == expected_hash,
            f"fixed {group} baseline inventory hash differs")
    require(digest(blobs[driver]) == driver_hash, f"fixed {group} baseline driver hash differs")
    expected = json.loads(blobs[expected_file])
    require({e["name"] for e in expected["entries"]} == set(names),
            f"{group} baseline inventory does not match its source declarations")
    driver_names = re.findall(r"(?m)^#print axioms ([^\r\n]+)$", blobs[driver].decode())
    require(len(driver_names) == len(names) and set(driver_names) == set(names),
            f"{group} baseline driver does not cover the baseline exactly once")
    if group == "three":
        require(audit.BASELINE_COMMIT == BASE and audit.BASELINE_COUNT == 2748 and
                audit.BASELINE_MODULES == 218 and audit.BASELINE_THEOREMS == 2155,
                "shared parser baseline constants differ")
        audit.verify_baseline(set(names))
        require(set(names) == set(audit.BASELINE_NAMES), "shared 2748-name baseline differs")
    return {"commit": BASE, "modules": len(sources), "count": len(names),
            "theorems": sum(e["kind"] in {"theorem", "lemma"} for e in entries),
            "names": sorted(names), "names_sha256": names_hash(names),
            "inventory_file": expected_file, "inventory_sha256": expected_hash,
            "driver_file": driver, "driver_sha256": driver_hash}


def preservation_snapshot(repo: Path) -> tuple[dict, dict[str, dict]]:
    paths = baseline_paths(repo)
    old_lean = {p for p in paths if p.endswith(".lean")}
    permitted = set(AGGREGATES) | set(REGENERATED_OLD_DRIVERS)
    protected_lean = old_lean - permitted
    protected = sorted(set(PROTECTED_CONTROLS) | protected_lean)
    needed = sorted(set(protected) | {"V5ThreeAxioms.lean", "V5StructuralAxioms.lean"})
    require(set(needed) <= set(paths), "a fixed protected baseline file is absent from Git")
    blobs = baseline_blobs(repo, needed)
    require(digest(blobs["source/turan_universality_V5.tex"]) == MANUSCRIPT_SHA256,
            "fixed V5 manuscript hash differs")
    records = []
    for relative in protected:
        before, current = blobs[relative], local_bytes(repo, relative)
        records.append({"file": relative, "baseline_sha256": digest(before),
                        "current_sha256": digest(current), "unchanged": before == current})
    changed = [r["file"] for r in records if not r["unchanged"]]
    require(not changed, "protected baseline files changed: " + ", ".join(changed))
    baseline = {group: baseline_metadata(group, blobs) for group in GROUPS}
    require(sum(baseline[g]["modules"] for g in ("three", "suspension")) == 271,
            "the old 271 proof-module baseline differs")
    integration = [{"file": p, "sha256": digest(local_bytes(repo, p))} for p in AGGREGATES]
    return ({"schema_version": SCHEMA_VERSION, "base_commit": BASE,
             "old_proof_modules": {"three": 218, "suspension": 53, "total": 271},
             "old_proof_modules_byte_identical": True,
             "old_lean_files": len(old_lean),
             "protected_old_lean_files": len(protected_lean),
             "all_protected_old_lean_files_byte_identical": True,
             "protected_files": len(records), "entries": records,
             "all_protected_files_byte_identical": True,
             "integration_files": integration,
             "allowed_changes_from_base": {
                 "aggregates": list(AGGREGATES), "readmes": True,
                 "old_audit_drivers": list(REGENERATED_OLD_DRIVERS), "new_files": True}}, baseline)


def source_paths(repo: Path, group: str) -> list[Path]:
    source = repo / GROUPS[group]["source"]
    require(source.exists() and not source.is_symlink(), f"source missing or symlink: {source}")
    paths = sorted(source.rglob("*.lean")) if source.is_dir() else [source]
    require(bool(paths), f"no {group} source modules found")
    return paths


def scan_group(repo: Path, group: str, baseline: dict) -> dict:
    entries, skipped, modules = [], [], []
    for path in source_paths(repo, group):
        relative = path.relative_to(repo).as_posix()
        data = local_bytes(repo, relative)
        public, private = scan_source(data.decode("utf-8"), relative)
        entries.extend(public)
        skipped.extend(private)
        modules.append({"module": relative[:-5].replace("/", "."), "file": relative,
                        "sha256": digest(data), "declarations": len(public),
                        "private_declarations": len(private)})
    names = [e["name"] for e in entries]
    require(len(names) == len(set(names)), f"duplicate public source names in {group}")
    missing = sorted(set(baseline["names"]) - set(names))
    require(not missing, f"{group} baseline names missing: " + ", ".join(missing))
    return {"schema_version": SCHEMA_VERSION, "group": group, "base_commit": BASE,
            "source": GROUPS[group]["source"], "modules": len(modules),
            "declarations": len(entries),
            "theorems": sum(e["kind"] in {"theorem", "lemma"} for e in entries),
            "kind_counts": dict(sorted(Counter(e["kind"] for e in entries).items())),
            "entries": entries, "module_entries": modules, "skipped_private": skipped,
            "names_sha256": names_hash(names), "baseline": baseline,
            "baseline_covered": len(baseline["names"]),
            "allowed_axioms": sorted(audit.ALLOWED_AXIOMS),
            "scope": "explicitly named public declarations; target specification is not a proof"}


def snapshot(repo: Path) -> tuple[dict, dict[str, dict]]:
    preservation, baseline = preservation_snapshot(repo)
    inventories = {g: scan_group(repo, g, baseline[g]) for g in GROUPS}
    names = [e["name"] for i in inventories.values() for e in i["entries"]]
    require(len(names) == len(set(names)), "public declaration names overlap between audit groups")
    return preservation, inventories


def lean_driver(inventory: dict) -> str:
    lines = ["module", ""]
    lines.extend("public import " + m["module"] for m in inventory["module_entries"])
    lines += ["", "/-! Generated by docs/verification/v5-causal-cylinder-2026-12-10/prepare-audit.py.",
              f"Public declaration axiom audit: {inventory['group']}.",
              "An axiom audit of a specification does not prove that specification.", "-/", ""]
    previous = None
    for entry in inventory["entries"]:
        if entry["file"] != previous:
            lines += ["", "-- " + entry["file"]]
            previous = entry["file"]
        lines.append("#print axioms " + entry["name"])
    return "\n".join(lines) + "\n"


def tooling_snapshot() -> dict:
    return {"generator_sha256": digest(Path(__file__).read_bytes()),
            "parser_file": PARSER_FILE.relative_to(DEFAULT_REPO).as_posix(),
            "parser_sha256": digest(PARSER_FILE.read_bytes())}


def summary(preservation: dict, inventories: dict[str, dict]) -> dict:
    return {"base_commit": BASE,
            "groups": {g: {k: inv[k] for k in ("modules", "declarations", "theorems", "baseline_covered")}
                       for g, inv in inventories.items()},
            "old_proof_modules_byte_identical": preservation["old_proof_modules"],
            "protected_old_lean_files_byte_identical": preservation["protected_old_lean_files"],
            "old_lean_files": preservation["old_lean_files"],
            "protected_files_byte_identical": preservation["protected_files"],
            "target_audit_proves_theorem_1_3": False}


def json_text(value: dict) -> str:
    return json.dumps(value, ensure_ascii=False, indent=2) + "\n"


def generate(args: argparse.Namespace) -> None:
    preservation, inventories = snapshot(args.repo)
    require(args.output_dir.is_dir(), f"inventory directory missing: {args.output_dir}")
    preservation_text = json_text(preservation)
    preservation_hash = digest(preservation_text.encode())
    prepared = [(args.output_dir / "baseline-preservation.json", preservation_text)]
    for group, inventory in inventories.items():
        driver = lean_driver(inventory)
        inventory.update(tooling_snapshot())
        inventory["preservation_sha256"] = preservation_hash
        inventory["driver"] = {"file": GROUPS[group]["driver"], "sha256": digest(driver.encode())}
        prepared.extend([(args.repo / GROUPS[group]["driver"], driver),
                         (args.output_dir / f"{group}-inventory.json", json_text(inventory))])
    # Prepare every output in memory and reject all collisions before any write.
    require(len({p.resolve() for p, _ in prepared}) == len(prepared), "audit output paths overlap")
    for path, _ in prepared:
        require(path.parent.is_dir() and not path.is_symlink(), f"invalid audit output path: {path}")
        require(not path.with_name(path.name + ".tmp").exists(), f"temporary output exists: {path}.tmp")
    for path, text in prepared:
        audit.atomic_write(path, text)
    print(json_text({"status": "generated", **summary(preservation, inventories),
                     "outputs": [str(p) for p, _ in prepared]}), end="")


def check(args: argparse.Namespace) -> None:
    preservation, current = snapshot(args.repo)
    frozen_bytes = (args.output_dir / "baseline-preservation.json").read_bytes()
    require(json.loads(frozen_bytes) == preservation, "protected/integration source hashes changed since generation")
    groups = list(GROUPS) if args.group == "all" else [args.group]
    results = {}
    # Validate all frozen inventories and all drivers, even for a single-group log check.
    inventories = {}
    for group in GROUPS:
        inventory_bytes = (args.output_dir / f"{group}-inventory.json").read_bytes()
        inventory = json.loads(inventory_bytes)
        driver_bytes = local_bytes(args.repo, GROUPS[group]["driver"])
        expected = {**current[group], **tooling_snapshot(),
                    "preservation_sha256": digest(frozen_bytes),
                    "driver": {"file": GROUPS[group]["driver"],
                               "sha256": digest(lean_driver(current[group]).encode())}}
        require(inventory == expected, f"{group} inventory/source/parser/driver metadata changed since generation")
        require(digest(driver_bytes) == inventory["driver"]["sha256"],
                f"{group} driver hash differs")
        require(driver_bytes == lean_driver(inventory).encode(),
                f"{group} driver does not enumerate every source declaration exactly once")
        inventories[group] = (inventory, digest(inventory_bytes))
    for group in groups:
        inventory, inventory_hash = inventories[group]
        log = args.log if args.group != "all" and args.log is not None else getattr(args, group + "_log")
        if log is None:
            log = args.output_dir / f"{group}-axioms.log"
        log_bytes = log.read_bytes()
        records = audit.parse_log(log_bytes.decode("utf-8"))
        result = audit.verify_records(inventory["entries"], records)
        names = {r["name"] for r in records}
        require(set(inventory["baseline"]["names"]) <= names,
                f"{group} old baseline is not fully covered in the log")
        results[group] = {**result, "modules": inventory["modules"],
                          "theorems": inventory["theorems"],
                          "baseline_covered": inventory["baseline_covered"],
                          "inventory_sha256": inventory_hash,
                          "driver_sha256": inventory["driver"]["sha256"],
                          "log": str(log), "log_sha256": digest(log_bytes),
                          "warning_lines": sum("warning:" in line for line in log_bytes.decode().splitlines())}
    result = {"status": "passed", "checked_groups": groups,
              "all_three_logs_checked": args.group == "all", "results": results,
              "base_commit": BASE, "all_source_hashes_verified": True,
              "all_driver_hashes_verified": True, "generator_and_parser_hashes_verified": True,
              "old_271_proof_modules_byte_identical": True,
              "all_protected_old_lean_files_byte_identical": True,
              "protected_old_lean_files": preservation["protected_old_lean_files"],
              "protected_files_byte_identical": preservation["protected_files"],
              "preservation_sha256": digest(frozen_bytes),
              "target_audit_proves_theorem_1_3": False}
    if args.result is not None:
        audit.atomic_write(args.result, json_text(result))
    print(json_text(result), end="")


def selftest() -> None:
    audit.selftest()
    scopes = ("module\npublic section\nnamespace Top.Middle.Leaf\n"
              "def a := 0\nend Leaf\ndef b := 0\nend Top.Middle\ndef c := 0\n"
              "namespace Outer.«A.B»\ndef d := 0\nend «A.B»\ndef e := 0\nend Outer\n")
    entries, private = scan_source(scopes, "scope-selftest.lean")
    require([(e["name"], e["line"]) for e in entries] ==
            [("Top.Middle.Leaf.a", 4), ("Top.Middle.b", 6), ("c", 8),
             ("Outer.«A.B».d", 10), ("Outer.e", 12)] and not private,
            "compound-scope suffix closing or original-line mapping self-test failed")
    for group in GROUPS:
        sample = {"group": group,
                  "module_entries": [{"module": "Sample.Audit"}],
                  "entries": [{"name": "Sample.first", "file": "Sample/Audit.lean"},
                              {"name": "Sample.second'", "file": "Sample/Audit.lean"}]}
        driver = lean_driver(sample)
        require(driver.count("public import Sample.Audit") == 1, "driver import self-test failed")
        require(re.findall(r"(?m)^#print axioms (.+)$", driver) ==
                [e["name"] for e in sample["entries"]], "driver coverage self-test failed")
        records = audit.parse_log("'Sample.first' does not depend on any axioms\n"
                                  "'Sample.second\'' depends on axioms: [propext]\n")
        audit.verify_records(sample["entries"], records)
    print("Compound-scope/line-map and three-group driver self-tests passed; no audit artifacts were written.")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("selftest", help="run shared parser and three-group driver tests without outputs")
    for command in ("scan", "generate", "check"):
        sub = commands.add_parser(command)
        sub.add_argument("--repo", type=Path, default=DEFAULT_REPO)
        if command != "scan":
            sub.add_argument("--output-dir", type=Path, default=HERE)
        if command == "check":
            sub.add_argument("--group", choices=["all", *GROUPS], default="all")
            sub.add_argument("--log", type=Path, help="log for a selected single group")
            for group in GROUPS:
                sub.add_argument(f"--{group}-log", type=Path)
            sub.add_argument("--result", type=Path)
    args = parser.parse_args()
    try:
        if args.command == "selftest":
            selftest()
        elif args.command == "scan":
            preservation, inventories = snapshot(args.repo)
            print(json_text({"status": "read_only_scan_passed", **summary(preservation, inventories)}), end="")
        elif args.command == "generate":
            generate(args)
        else:
            require(args.group != "all" or args.log is None, "--log requires a single --group")
            check(args)
    except (AuditError, OSError, UnicodeError, json.JSONDecodeError, KeyError, TypeError) as error:
        print(f"AUDIT FAILED: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
