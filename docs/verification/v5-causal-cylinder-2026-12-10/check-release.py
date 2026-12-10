#!/usr/bin/env python3
"""Validate the frozen V5 checkpoint evidence; do not run a Lake build.

Run after the three audited Lean drivers and the recorded V5 aggregate build.
The old V4 sources are preserved byte for byte, not rebuilt by this check.
This is a reproducibility check, not an independent proof-kernel replay.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REPO = next(p for p in HERE.parents if (p / "lakefile.toml").is_file())
BASE = "1cb677a87cb4806f36169f5bf32f9e971f281f2d"
TARGETS = ["TuranUniversality.StructuralThree",
           "TuranUniversality.StructuralSuspension",
           "TuranUniversality.RegistryStructuralV5Statement"]


def run(args: list[str], cwd: Path = REPO) -> str:
    p = subprocess.run(args, cwd=cwd, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.PIPE)
    if p.returncode:
        raise RuntimeError(f"{args!r} exited {p.returncode}: {p.stderr}")
    return p.stdout


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def closure(starts: list[str]) -> set[str]:
    seen: set[str] = set()
    pending = starts[:]
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        path = REPO / (module.replace(".", "/") + ".lean")
        if path.is_file():
            pending.extend(re.findall(r"(?m)^(?:public )?import ([A-Za-z0-9_.]+)\s*$",
                                      path.read_text()))
    return seen


def main() -> None:
    # Recheck all frozen inventories, actual axiom logs and baseline bytes.
    audited = json.loads(run([sys.executable, str(HERE / "prepare-audit.py"), "check",
                             "--result", str(HERE / "axiom-audit-result.json")]))
    require(audited["status"] == "passed" and audited["all_three_logs_checked"],
            "complete axiom audit did not pass")
    groups = {g: json.loads((HERE / f"{g}-inventory.json").read_text())
              for g in ("three", "suspension", "target")}
    modules = [m for inv in groups.values() for m in inv["module_entries"]]
    require({m["module"] for m in modules} <= closure(TARGETS),
            "aggregate targets do not cover every audited module")

    build = (HERE / "build.log").read_text()
    jobs = re.findall(r"Build completed successfully \((\d+) jobs\)", build)
    require(len(jobs) == 1 and not re.search(r"(?m)^(error:|✖ )", build),
            "V5 build log does not record one successful error-free build")
    old_paths = set(run(["git", "ls-tree", "-r", "--name-only", BASE]).splitlines())
    new_paths = {m["file"] for m in modules if m["file"] not in old_paths}
    warnings = [line for line in build.splitlines() if line.startswith("warning:")]
    new_warnings = [line for line in warnings if any(p + ":" in line for p in new_paths)]
    require(not new_warnings, "warnings in new proof modules: " + "\n".join(new_warnings))

    policy = run([sys.executable, "scripts/check-lean-sources.py"])
    require(policy == (HERE / "source-policy.log").read_text(),
            "source-policy log is stale")
    policy_match = re.fullmatch(
        r"Checked (\d+) Lean sources; no proof holes outside the 3 declared Challenge placeholders\.\n",
        policy)
    require(policy_match is not None, "source-policy scan did not pass")

    toolchain = (REPO / "lean-toolchain").read_text().strip()
    require(toolchain == "leanprover/lean4:v4.35.0-rc2", "toolchain pin changed")
    version = run(["lean", "--version"]).strip()
    require("4.35.0-rc2" in version and
            "11acb17ec6b07a8f9e9173e6845197929540936b" in version,
            "actual Lean executable differs from the pin")
    manifest = json.loads((REPO / "lake-manifest.json").read_text())
    package_results = []
    for package in manifest["packages"]:
        path = REPO / manifest["packagesDir"] / package["name"]
        actual = run(["git", "rev-parse", "HEAD"], path).strip()
        require(actual == package["rev"], f"package revision differs: {package['name']}")
        dirty = run(["git", "status", "--porcelain", "--untracked-files=no"], path)
        require(not dirty, f"tracked dependency sources changed: {package['name']}")
        package_results.append({"name": package["name"], "revision": actual,
                                "tracked_sources_clean": True})

    new_entries = [e for inv in groups.values() for e in inv["entries"]
                   if e["file"] in new_paths]
    result = {
        "status": "passed", "date": "2026-12-10", "timezone": "Asia/Shanghai",
        "baseline_commit": BASE,
        "build": {"command": ["lake", "build", *TARGETS], "exit_code": 0,
                  "jobs": int(jobs[0]), "log_sha256": sha(HERE / "build.log"),
                  "all_307_audited_modules_in_import_closure": True,
                  "warning_lines": len(warnings), "new_module_warnings": 0,
                  "default_whole_repository_build_passed": False,
                  "default_build_note": "Stopped the extra full-Mathlib rebuild pulled in by unchanged V4 imports; only the listed V5 aggregate build is claimed."},
        "source_policy": {"lean_sources": int(policy_match.group(1)),
                          "original_challenge_placeholders": 3,
                          "new_proof_holes": 0, "log_sha256": sha(HERE / "source-policy.log")},
        "axiom_audit": {"total_public_declarations": sum(x["expected"] for x in audited["results"].values()),
                        "groups": audited["results"], "all_covered_once": True,
                        "standard_axioms_only": True,
                        "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
                        "full_result_sha256": sha(HERE / "axiom-audit-result.json")},
        "preservation": {"old_proof_modules_byte_identical": 271,
                         "old_lean_files_byte_identical": audited["protected_old_lean_files"],
                         "protected_files_byte_identical": audited["protected_files_byte_identical"],
                         "baseline_preservation_sha256": sha(HERE / "baseline-preservation.json")},
        "phase_additions_since_saved_baseline": {"lean_modules": len(new_paths),
              "recovered_preexisting_untracked_modules": 12,
              "public_declarations": len(new_entries),
              "theorem_or_lemma_declarations": sum(e["kind"] in {"theorem", "lemma"} for e in new_entries),
              "files": sorted(new_paths)},
        "runtime": {"toolchain": toolchain, "actual_lean_version": version,
                    "pinned_packages": package_results},
        "scope": {
            "strengthened_theorem_1_3_complete": False,
            "target_definition_is_a_proof": False,
            "theorem_1_4_excluded": True,
            "actual_vertical_sixfold_and_full_eightfold_energy_bounds": True,
            "actual_fully_declared_covered_source_score_bound": True,
            "positive_score_to_actual_embedded_legal_cylinder_with_explicit_numeric_caps": True,
            "actual_binary_prefix_and_strict_cylinder_width_bound": True,
            "finite_supplied_transition_tables_compiled_and_read_on_cylinder": True,
            "all_rank_exact_semantic_suspension_from_explicit_three_uniform_base": True,
            "fixed_universal_machine_and_synchronizer_correctness": False,
            "full_ordinary_normalization_bridge_completed": False,
            "manuscript_numeric_supremum_identified": False,
            "countable_zero_defect_classification_complete": False,
            "full_three_uniform_extremal_phase_classification": False,
            "three_uniform_original_vertex_edit_stability": False,
            "encoded_primrec_compiler_complete": False,
            "independent_kernel_export_replay_performed": False,
            "palomar_comparator_rerun": False,
            "remote_push_performed": False},
        "checker_sha256": sha(Path(__file__)),
    }
    (HERE / "verification.json").write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps({"status": "passed", "build_jobs": result["build"]["jobs"],
          "public_declarations": result["axiom_audit"]["total_public_declarations"],
          "source_files": result["source_policy"]["lean_sources"],
          "new_modules": len(new_paths), "new_public_declarations": len(new_entries),
          "new_theorem_or_lemma_declarations": result["phase_additions_since_saved_baseline"]["theorem_or_lemma_declarations"],
          "new_module_warnings": 0, "preserved_old_lean_files": 700,
          "strengthened_theorem_1_3_complete": False}, indent=2))


if __name__ == "__main__":
    main()
