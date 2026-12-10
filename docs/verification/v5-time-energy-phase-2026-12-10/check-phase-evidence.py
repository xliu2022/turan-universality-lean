#!/usr/bin/env python3
"""Check the time-energy phase after source freeze, build and both axiom runs.

This script does not run Lean proofs or Lake builds. It validates exact axiom
coverage, frozen source and driver hashes, the unchanged verified baseline,
the installed pinned compiler/packages, and a fresh source-policy result.
It writes the final phase result only after every required check succeeds.

Expected evidence in this directory:
  v5-time-energy-phase-audit-expected.json
  v5-time-energy-phase-build.log
  v5-time-energy-phase-axioms.log
  v5-suspension-axioms.log
  v5-time-energy-phase-source-policy.log

Run with the pinned Lean bin directory in PATH, or pass --lean /path/to/lean.
"""

from __future__ import annotations

import argparse
import contextlib
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REPO = next(p for p in HERE.parents if (p / "lakefile.toml").is_file())
BASE = '1cb677a87cb4806f36169f5bf32f9e971f281f2d'
PREFIX = 'v5-time-energy-phase'
BASE_EXPECTED = 'docs/verification/v5-physical-grammar-phase-2026-12-10/v5-physical-grammar-phase-audit-expected.json'
BASE_EXPECTED_SHA256 = '0ce82a85541dc7d18836460bd69ec3561842b11e607723b474bd3ac0f13f9545'
BASE_DRIVER_SHA256 = '14ca7e5f10294cf772e695e411ce1be3c398805e1fb4b68b34a8a0f435ffd4dd'
SUSP_EXPECTED = "docs/verification/structural-suspension-2026-12-09/v5-suspension-audit-expected.json"
SUSP_EXPECTED_SHA256 = "076b37b81706a128ee60539c4a1e2180a71e13e8297dfb75340a0863f3f74877"
SUSP_DRIVER = "V5StructuralAxioms.lean"
SUSP_DRIVER_SHA256 = "be9ddfcd2a62696427c363be3d8fb2fcefae2e4a8d4e1a25678c4680391086ef"
MANUSCRIPT_SHA256 = "9a6245512416551ffdd1897fce782cb6bf7d52aaab1ba83e26d21bf79f41e291"
LEAN_TOOLCHAIN = "leanprover/lean4:v4.35.0-rc2"
LEAN_COMMIT = "11acb17ec6b07a8f9e9173e6845197929540936b"
MATHLIB_COMMIT = "065356127b1dc0016f66b7283ce0ce2c4055aa55"
PROTECTED = ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "Challenge.lean",
             "Solution.lean", "comparator.json", "scripts/verify-comparator.sh"]
CONTROLS = [SUSP_DRIVER, SUSP_EXPECTED, "scripts/check-lean-sources.py",
            "TuranUniversality/StructuralSuspension.lean"]

PHASE_DECLARATIONS = (
    'TuranUniversality.Weighted.PartialMatching.gainDefect',
    'TuranUniversality.Weighted.PartialMatching.gainDefect_nonneg',
    'TuranUniversality.Weighted.PartialMatching.gainDefect_one',
    'TuranUniversality.Weighted.PartialMatching.gainDefect_identity',
    'TuranUniversality.Weighted.PartialMatching.gainDefect_two_identity',
    'TuranUniversality.Weighted.PartialMatching.sum_liftWeight_sq_eq',
    'TuranUniversality.Weighted.PartialMatching.gainDefect_targetwise',
    'TuranUniversality.Weighted.PartialMatching.gainDefect_pairs_le',
    'TuranUniversality.StructuralThree.GainMatchingDefect.doublingNetwork',
    'TuranUniversality.StructuralThree.GainMatchingDefect.doublingNetwork_energy',
    'TuranUniversality.StructuralThree.GainMatchingDefect.doublingNetwork_energy_le',
    'TuranUniversality.StructuralThree.GainMatchingDefect.doublingNetwork_step',
    'TuranUniversality.StructuralThree.GainMatchingDefect.missing_source_grounded',
    'TuranUniversality.StructuralThree.CausalEnergyComparison.missingTime_sum_le',
    'TuranUniversality.StructuralThree.CausalEnergyComparison.network_energy_le',
    'TuranUniversality.StructuralThree.TwoLeafTime.fiber',
    'TuranUniversality.StructuralThree.TwoLeafTime.mem_fiber',
    'TuranUniversality.StructuralThree.TwoLeafTime.fiber_subset',
    'TuranUniversality.StructuralThree.TwoLeafTime.fiber_subset_matched',
    'TuranUniversality.StructuralThree.TwoLeafTime.fiber_card_le_one',
    'TuranUniversality.StructuralThree.TwoLeafTime.fiber_index_unique',
    'TuranUniversality.StructuralThree.TwoLeafTime.fiber_eq_singleton',
    'TuranUniversality.StructuralThree.TwoLeafTime.fiber_mass',
    'TuranUniversality.StructuralThree.TwoLeafTime.System',
    'TuranUniversality.StructuralThree.TwoLeafTime.System.Components',
    'TuranUniversality.StructuralThree.TwoLeafTime.System.centerBlock',
    'TuranUniversality.StructuralThree.TwoLeafTime.System.leafBlock',
    'TuranUniversality.StructuralThree.TwoLeafTime.System.centerBlock_index_unique',
    'TuranUniversality.StructuralThree.TwoLeafTime.System.centerBlock_subset',
    'TuranUniversality.StructuralThree.TwoLeafTime.System.centerBlock_cover',
    'TuranUniversality.StructuralThree.TwoLeafTime.System.fibers_disjoint',
    'TuranUniversality.StructuralThree.TwoLeafTime.System.leafBlock_subset',
    'TuranUniversality.StructuralThree.TwoLeafTime.System.leafBlock_index_unique',
    'TuranUniversality.StructuralThree.TwoLeafTime.System.leafBlock_cover',
    'TuranUniversality.StructuralThree.TwoLeafTime.System.centerPartition',
    'TuranUniversality.StructuralThree.TwoLeafTime.System.leafPartition',
    'TuranUniversality.StructuralThree.TwoLeafTime.System.toStarForest',
    'TuranUniversality.StructuralThree.TwoLeafTime.System.leaf_card_le_two',
    'TuranUniversality.StructuralThree.TwoLeafTime.System.toStarForest_recorded',
    'TuranUniversality.StructuralThree.TwoLeafTime.System.center_mass',
    'TuranUniversality.StructuralThree.TwoLeafTime.System.leaf_mass',
    'TuranUniversality.StructuralThree.TwoLeafTime.System.isolatedH_center_mass',
    'TuranUniversality.StructuralThree.TwoLeafTime.System.isolatedH_leaf_mass',
    'TuranUniversality.StructuralThree.TwoLeafTime.System.isolatedB_center_mass',
    'TuranUniversality.StructuralThree.TwoLeafTime.System.isolatedB_leaf_mass',
    'TuranUniversality.StructuralThree.TwoLeafTime.System.defect',
    'TuranUniversality.StructuralThree.TwoLeafTime.System.toStarForest_defect',
    'TuranUniversality.StructuralThree.TwoLeafTime.System.defect_nonneg',
    'TuranUniversality.StructuralThree.StructuralTimeExtraction.kcMatching',
    'TuranUniversality.StructuralThree.StructuralTimeExtraction.timeHMatching',
    'TuranUniversality.StructuralThree.StructuralTimeExtraction.timeBMatching',
    'TuranUniversality.StructuralThree.StructuralTimeExtraction.mem_kcMatching',
    'TuranUniversality.StructuralThree.StructuralTimeExtraction.mem_timeHMatching',
    'TuranUniversality.StructuralThree.StructuralTimeExtraction.mem_timeBMatching',
    'TuranUniversality.StructuralThree.StructuralTimeExtraction.declaredIn_iff_of_candidate',
    'TuranUniversality.StructuralThree.StructuralTimeExtraction.jc_domain_compat',
    'TuranUniversality.StructuralThree.StructuralTimeExtraction.jcNonterminal',
    'TuranUniversality.StructuralThree.StructuralTimeExtraction.mem_jcNonterminal',
    'TuranUniversality.StructuralThree.StructuralTimeExtraction.mem_jcNonterminal_iff_target',
    'TuranUniversality.StructuralThree.StructuralTimeExtraction.jcNonterminal_defect_le',
    'TuranUniversality.StructuralThree.StructuralTimeExtraction.horizontalRoute',
    'TuranUniversality.StructuralThree.StructuralTimeExtraction.outputRoute',
    'TuranUniversality.StructuralThree.StructuralTimeExtraction.mem_horizontalRoute',
    'TuranUniversality.StructuralThree.StructuralTimeExtraction.mem_outputRoute',
    'TuranUniversality.StructuralThree.StructuralTimeExtraction.route_same_target',
    'TuranUniversality.StructuralThree.StructuralTimeExtraction.route_same_source',
    'TuranUniversality.StructuralThree.StructuralTimeExtraction.route_union_right_unique',
    'TuranUniversality.StructuralThree.StructuralTimeExtraction.route_union_left_unique',
    'TuranUniversality.StructuralThree.StructuralTimeExtraction.routeUnionMatching',
    'TuranUniversality.StructuralThree.StructuralTimeExtraction.routeUnionMatching_pairs',
    'TuranUniversality.StructuralThree.StructuralTimeExtraction.typedVertical',
    'TuranUniversality.StructuralThree.StructuralTimeExtraction.typedVertical_pairs',
    'TuranUniversality.StructuralThree.StructuralTimeExtraction.mem_typedVertical',
    'TuranUniversality.StructuralThree.StructuralTimeExtraction.vertical_pairs_eq',
    'TuranUniversality.StructuralThree.StructuralTimeExtraction.time_centers_leaves_disjoint',
    'TuranUniversality.StructuralThree.StructuralTimeExtraction.time_leaves_disjoint',
    'TuranUniversality.StructuralThree.StructuralTimeExtraction.timeSystem',
    'TuranUniversality.StructuralThree.StructuralTimeExtraction.actual_star_recorded',
    'TuranUniversality.StructuralThree.StructuralTimeExtraction.mem_actual_star_recorded',
    'TuranUniversality.StructuralThree.StructuralTimeExtraction.actual_star_leaf_card_le_two',
    'TuranUniversality.StructuralThree.StructuralTimeExtraction.actual_star_defect',
)

PHASE_SCOPE = {'theorem_1_3_complete': False,
 'theorem_1_4_excluded': True,
 'previous_theorem_9_1_sources_preserved': True,
 'previous_physical_grammar_phase_sources_preserved': True,
 'machine_specific_causal_prefix_rules_compiled': False,
 'paper_machine_halting_equivalence_proved': False,
 'manuscript_numeric_F_identified': False,
 'full_machine_specific_extremal_phase_classification_complete': False,
 'original_vertex_edit_stability_completed': False,
 'encoded_primrec_compiler_proved': False,
 'root_code_family_remains_an_input': True,
 'independent_kernel_replay_performed': False,
 'palomar_comparator_rerun': False,
 'remote_push_performed': False,
 'actual_kc_th_tb_matchings_extracted_from_compiled_forbidden_family': True,
 'jc_nonterminal_restriction_removes_only_whole_copy_components': True,
 'jc_nonterminal_full_defect_le_original_jc_proved': True,
 'route_union_partial_matching_derived_from_actual_forward_and_reverse_coherence': True,
 'complete_vertical_pairset_equals_previous_four_incidence_certificates': True,
 'physical_time_star_forest_constructed_from_actual_typed_matchings': True,
 'actual_time_star_recorded_relations_exactly_union_of_th_tb': True,
 'actual_time_star_defect_includes_one_leaf_and_isolated_components': True,
 'actual_time_star_leaf_capacity_at_most_two_proved': True,
 'gain_two_defect_uses_unscaled_missing_source_squares': True,
 'formal_source_and_target_missing_roles_charged_separately': True,
 'causal_network_energy_comparison_with_support_aware_typed_domains': True,
 'finite_ambient_type_required_for_terminal_network_consequences': True,
 'countable_full_physical_zero_defect_classification_complete': False,
 'physical_time_link_completion_is_global_legal_graph_completion': False}

spec = importlib.util.spec_from_file_location("phase_time_energy_audit",
                                            HERE / "prepare-v5-time-energy-phase-audit.py")
audit = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = audit
spec.loader.exec_module(audit)
require = audit.require


def git(*args: str, cwd: Path = REPO) -> bytes:
    return subprocess.check_output(["git", *args], cwd=cwd)


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def paths_at(commit: str, prefix: str) -> list[str]:
    return [p for p in git("ls-tree", "-r", "--name-only", commit, prefix).decode().splitlines()
            if p.endswith(".lean")]


def closure(module: str) -> set[str]:
    visited: set[str] = set()

    def visit(name: str) -> None:
        if name in visited:
            return
        path = REPO / (name.replace(".", "/") + ".lean")
        if not path.is_file():
            return
        require(not path.is_symlink(), f"source symlink refused: {path}")
        visited.add(name)
        code = audit.code_only(path.read_text())
        for imported in re.findall(r"(?m)^\s*(?:public\s+)?import\s+(\S+)", code):
            visit(imported)

    visit(module)
    return visited


def compiler_and_packages(lean: str) -> dict:
    require((REPO / "lean-toolchain").read_text().strip() == LEAN_TOOLCHAIN,
            "pinned project toolchain differs")
    executable = shutil.which(lean)
    require(executable is not None, "Lean executable unavailable; pass --lean /path/to/pinned/lean")
    version = subprocess.check_output([executable, "--version"], cwd=REPO, text=True).strip()
    require("version 4.35.0-rc2," in version and LEAN_COMMIT in version,
            f"wrong installed compiler: {version}")
    manifest = json.loads((REPO / "lake-manifest.json").read_text())
    packages = []
    for p in manifest["packages"]:
        path = REPO / manifest["packagesDir"] / p["name"]
        actual = git("rev-parse", "HEAD", cwd=path).decode().strip()
        require(actual == p["rev"], f"package {p['name']} is not at its pinned revision")
        dirty = git("status", "--porcelain", "--untracked-files=no", cwd=path).decode().strip()
        require(not dirty, f"tracked package sources changed: {p['name']}")
        packages.append({"name": p["name"], "revision": actual, "pinned_revision": p["rev"],
                         "match": True, "tracked_sources_clean": True})
    require(len(packages) == 9, "pinned dependency count differs")
    require(any(p["name"] == "mathlib" and p["revision"] == MATHLIB_COMMIT for p in packages),
            "pinned mathlib revision missing")
    return {"lean_version": version, "lean_executable": str(Path(executable).resolve()),
            "lean_executable_sha256": sha(Path(executable).read_bytes()),
            "toolchain": LEAN_TOOLCHAIN,
            "manifest_sha256": sha((REPO / "lake-manifest.json").read_bytes()), "packages": packages}


def verify(lean: str) -> dict:
    base_bytes = git("show", f"{BASE}:{BASE_EXPECTED}")
    require(sha(base_bytes) == BASE_EXPECTED_SHA256, "fixed baseline inventory hash differs")
    baseline = json.loads(base_bytes)
    require(baseline["modules"] == 218 and baseline["declarations"] == 2748 and
            baseline["theorems"] == 2155,
            "fixed baseline size differs")
    require(sha(git("show", f"{BASE}:V5ThreeAxioms.lean")) == BASE_DRIVER_SHA256,
            "fixed baseline driver hash differs")
    require(audit.BASELINE_COMMIT == BASE and audit.BASELINE_COUNT == 2748 and
            audit.BASELINE_MODULES == 218 and audit.BASELINE_THEOREMS == 2155 and
            audit.BASELINE_DRIVER_SHA256 == BASE_DRIVER_SHA256 and
            audit.BASELINE_EXPECTED_SHA256 == BASE_EXPECTED_SHA256,
            "generator baseline constants differ")
    require(set(audit.BASELINE_NAMES) == {e["name"] for e in baseline["entries"]},
            "embedded baseline declaration names differ")

    expected_path = HERE / f"{PREFIX}-audit-expected.json"
    three_log_path = HERE / f"{PREFIX}-axioms.log"
    capture = io.StringIO()
    with contextlib.redirect_stdout(capture):
        audit.check(argparse.Namespace(repo=REPO, expected=expected_path,
                                       log=three_log_path, result=None))
    three_check = json.loads(capture.getvalue())
    current = json.loads(expected_path.read_text())

    old_three = paths_at(BASE, "TuranUniversality/StructuralThree")
    old_susp = paths_at(BASE, "TuranUniversality/StructuralSuspension")
    require(len(old_three) == 218 and len(old_susp) == 53, "baseline source file counts differ")
    require({m["file"] for m in baseline["module_entries"]} == set(old_three),
            "baseline file inventory differs from Git tree")
    preservation = []
    for path in old_three + old_susp + PROTECTED + CONTROLS:
        before = git("show", f"{BASE}:{path}")
        local = REPO / path
        require(local.is_file() and not local.is_symlink(), f"baseline regular file missing: {path}")
        now = local.read_bytes()
        preservation.append({"file": path, "baseline_sha256": sha(before),
                             "current_sha256": sha(now), "unchanged": before == now})
    changed = [e["file"] for e in preservation if not e["unchanged"]]
    require(not changed, "verified baseline files changed: " + ", ".join(changed))

    susp_expected_bytes = (REPO / SUSP_EXPECTED).read_bytes()
    require(sha(susp_expected_bytes) == SUSP_EXPECTED_SHA256, "suspension expected inventory changed")
    susp_expected = json.loads(susp_expected_bytes)
    susp_paths = sorted(p.relative_to(REPO).as_posix() for p in
                        (REPO / "TuranUniversality/StructuralSuspension").rglob("*.lean"))
    require(susp_paths == sorted(old_susp), "suspension module set changed")
    susp_entries = []
    for path in susp_paths:
        found, _ = audit.scan_source((REPO / path).read_text(), path)
        susp_entries.extend({k: v for k, v in e.items() if k != "column"} for e in found)
    require(susp_entries == susp_expected["entries"], "suspension declaration inventory differs")
    require(sha((REPO / SUSP_DRIVER).read_bytes()) == SUSP_DRIVER_SHA256,
            "suspension axiom driver changed")
    susp_log = (HERE / "v5-suspension-axioms.log").read_bytes()
    susp_check = audit.verify_records(susp_expected["entries"], audit.parse_log(susp_log.decode()))

    modules = {m["module"] for m in current["module_entries"]}
    require(modules <= closure("TuranUniversality.StructuralThree"),
            "public StructuralThree umbrella omits a current source module")
    susp_modules = {p.removesuffix(".lean").replace("/", ".") for p in old_susp}
    require(susp_modules <= closure("TuranUniversality.StructuralSuspension"),
            "public StructuralSuspension umbrella omits an existing source module")
    base_names = {e["name"] for e in baseline["entries"]}
    current_names = {e["name"] for e in current["entries"]}
    require(base_names <= current_names, "verified baseline declarations missing")
    require(set(PHASE_DECLARATIONS) <= current_names,
            "required time-energy phase declarations missing: " +
            ", ".join(sorted(set(PHASE_DECLARATIONS) - current_names)))
    new_entries = [e for e in current["entries"] if e["name"] not in base_names]
    new_modules = [m for m in current["module_entries"] if m["file"] not in old_three]
    new_paths = {m["file"] for m in new_modules}
    require(all(e["file"] in new_paths for e in new_entries),
            "new declarations occur inside a supposedly frozen old module")

    build_bytes = (HERE / f"{PREFIX}-build.log").read_bytes()
    build = audit.ANSI.sub("", build_bytes.decode())
    jobs = re.findall(r"Build completed successfully \((\d+) jobs\)", build)
    require(len(jobs) == 1 and re.search(r"(?m)^\s*error:", build) is None,
            "aggregate build evidence is not one successful error-free build")
    warnings = [line for line in build.splitlines() if line.startswith("warning:")]
    new_warnings = [line for line in warnings if any(p + ":" in line for p in new_paths)]
    require(not new_warnings, "new source warnings: " + "\n".join(new_warnings))

    policy_path = HERE / f"{PREFIX}-source-policy.log"
    policy_bytes = policy_path.read_bytes()
    policy = policy_bytes.decode().strip()
    require("no proof holes outside the 3 declared Challenge placeholders" in policy,
            "source-policy success message missing")
    fresh_policy = subprocess.run([sys.executable, str(REPO / "scripts/check-lean-sources.py")],
                                  cwd=REPO, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(fresh_policy.returncode == 0 and fresh_policy.stdout.strip() == policy,
            "source-policy evidence is stale or the current sources failed its check")
    manuscript = (REPO / "source/turan_universality_V5.tex").read_bytes()
    require(sha(manuscript) == MANUSCRIPT_SHA256, "authoritative V5 manuscript bytes differ")
    runtime = compiler_and_packages(lean)

    result = {
        "status": "passed", "date": "2026-12-10", "timezone": "Asia/Shanghai",
        "latest_previous_verified_commit": BASE,
        "baseline_inventory_sha256": BASE_EXPECTED_SHA256,
        "baseline_driver_sha256": BASE_DRIVER_SHA256,
        "aggregate_build": {"exit_code": 0, "jobs": int(jobs[0]), "sha256": sha(build_bytes),
                            "warning_lines": len(warnings), "new_module_warnings": 0},
        "three": {"modules": current["modules"], "theorems": current["theorems"],
                  "declarations": current["declarations"], **three_check},
        "suspension": {"modules": 53, "theorems": susp_expected["theorems"],
                       "declarations": susp_expected["declarations"], **susp_check,
                       "log_sha256": sha(susp_log), "driver_sha256": SUSP_DRIVER_SHA256,
                       "expected_sha256": SUSP_EXPECTED_SHA256, "source_hashes_verified": True},
        "since_verified_baseline": {"new_modules": len(new_modules),
                                    "new_public_declarations": len(new_entries),
                                    "new_theorems": sum(e["kind"] in ("theorem", "lemma") for e in new_entries),
                                    "new_module_entries": new_modules, "new_declarations": new_entries},
        "preservation": {"unchanged_old_three_modules": 218, "unchanged_suspension_modules": 53,
                         "unchanged_protected_files": len(PROTECTED),
                         "unchanged_verification_controls": len(CONTROLS),
                         "all_previous_declarations_present": True,
                         "public_umbrellas_cover_all_modules": True, "file_hashes": preservation},
        "toolchain_and_packages": runtime,
        "source_policy": {"result": policy, "log_sha256": sha(policy_bytes),
                          "fresh_check_exit_code": fresh_policy.returncode,
                          "scanner_sha256": sha((REPO / "scripts/check-lean-sources.py").read_bytes())},
        "manuscript_sha256": sha(manuscript),
        "required_phase_declarations": list(PHASE_DECLARATIONS),
        "scope": PHASE_SCOPE,
    }
    audit.atomic_write(HERE / f"{PREFIX}-audit-result.json", json.dumps(three_check, indent=2) + "\n")
    audit.atomic_write(HERE / f"{PREFIX}-verification.json",
                       json.dumps(result, ensure_ascii=False, indent=2) + "\n")
    return result


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--lean", default="lean", help="pinned Lean executable (default: lean on PATH)")
    args = parser.parse_args()
    try:
        result = verify(args.lean)
        summary = {k: result[k] for k in ("status", "aggregate_build", "three", "suspension")}
        summary["since_verified_baseline"] = {k: v for k, v in result["since_verified_baseline"].items()
                                              if k not in ("new_module_entries", "new_declarations")}
        print(json.dumps(summary, ensure_ascii=False, indent=2))
    except (audit.AuditError, OSError, UnicodeError, json.JSONDecodeError,
            subprocess.CalledProcessError) as error:
        print(f"PHASE EVIDENCE FAILED: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
