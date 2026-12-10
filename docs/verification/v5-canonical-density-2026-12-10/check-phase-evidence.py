#!/usr/bin/env python3
"""Check the canonical-density phase after source freeze, build and both axiom runs.

This script does not run Lean proofs or Lake builds. It validates exact axiom
coverage, frozen source and driver hashes, the unchanged verified baseline,
the installed pinned compiler/packages, and a fresh source-policy result.
It writes the final phase result only after every required check succeeds.

Expected evidence in this directory:
  v5-canonical-density-audit-expected.json
  v5-canonical-density-build.log
  v5-canonical-density-axioms.log
  v5-suspension-axioms.log
  v5-canonical-density-source-policy.log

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
BASE = "547c0d1fa04e5e1ff309e4b0b573f5c71e226fac"
PREFIX = "v5-canonical-density"
BASE_EXPECTED = 'docs/verification/v5-complete-rooted-2026-12-10/v5-complete-rooted-audit-expected.json'
BASE_EXPECTED_SHA256 = "f7cfaf510c3fd4ca406493c0d4de5b7be8c166895cb517b60b4413c2de8ae565"
BASE_DRIVER_SHA256 = "da9f2fb77029cc625e1184a0995f42f084435b2826f13029bc93cd40674707ed"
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
    'TuranUniversality.StructuralThree.RootedOrdinaryLagrangian.admits_iff_familyFree',
    'TuranUniversality.StructuralThree.RootedOrdinaryLagrangian.classLagrangian_eq',
    'TuranUniversality.StructuralThree.RootedOrdinaryLagrangian.polynomial_le_classLagrangian',
    'TuranUniversality.StructuralThree.RootedOrdinaryLagrangian.classLagrangian_le_iff',
    'TuranUniversality.StructuralThree.RootedCanonicalClass.Canonical',
    'TuranUniversality.StructuralThree.RootedCanonicalClass.canonical_iff_exists_homomorphicImage',
    'TuranUniversality.StructuralThree.RootedCanonicalClass.canonicalDecidable',
    'TuranUniversality.StructuralThree.RootedCanonicalClass.canonical_iff_embeds_blowup',
    'TuranUniversality.StructuralThree.RootedCanonicalClass.canonical_iff_admits_of_coversPairs',
    'TuranUniversality.StructuralThree.RootedCanonicalPresentation.rooted_free_admits',
    'TuranUniversality.StructuralThree.RootedCanonicalPresentation.collapse_hom_iff_rootClassesIndependent',
    'TuranUniversality.StructuralThree.RootedCanonicalPresentation.Presents.precomp',
    'TuranUniversality.StructuralThree.RootedCanonicalPresentation.canonical_iff_presents',
    'TuranUniversality.StructuralThree.RootedCanonicalPresentation.legalPartitions_nonempty_iff',
    'TuranUniversality.StructuralThree.RootedCanonicalPresentation.legalPartitions_card_le',
    'TuranUniversality.StructuralThree.RootedCanonicalFamily.family',
    'TuranUniversality.StructuralThree.RootedCanonicalFamily.homomorphicClosure_family',
    'TuranUniversality.StructuralThree.RootedCanonicalFamily.free_iff_homFree',
    'TuranUniversality.StructuralThree.RootedCanonicalFamily.cutoff',
    'TuranUniversality.StructuralThree.RootedCanonicalFamily.card_extensionVertex',
    'TuranUniversality.StructuralThree.RootedCanonicalFamily.basis_free_of_pairCovered_free',
    'TuranUniversality.StructuralThree.RootedCanonicalFamily.admits_of_pairCovered_free',
    'TuranUniversality.StructuralThree.RootedCanonicalFamily.free_iff_admits_of_pairCovered',
    'TuranUniversality.StructuralThree.RootedCanonicalFamily.family_has_edges_of_edgeless',
    'TuranUniversality.StructuralThree.RootedCompleteCanonical.family',
    'TuranUniversality.StructuralThree.RootedCompleteCanonical.canonical_iff_exists_model_hom',
    'TuranUniversality.StructuralThree.RootedCompleteCanonical.mem_family_iff',
    'TuranUniversality.StructuralThree.RootedCompleteCanonical.exists_model_iff_of_pairCovered',
    'TuranUniversality.StructuralThree.RootedCompleteCanonical.family_order_le',
    'TuranUniversality.StructuralThree.PartialRootedWeights.probability',
    'TuranUniversality.StructuralThree.PartialRootedWeights.edgePolynomial_weights',
    'TuranUniversality.StructuralThree.PartialRootedWeights.weightedHomDensity_weights',
    'TuranUniversality.StructuralThree.PartialRootedWeights.lagrangian_graph',
    'TuranUniversality.StructuralThree.RootedCanonicalReduction.exists_rooted_presentation_profiles',
    'TuranUniversality.StructuralThree.RootedCanonicalReduction.exists_normalized_reduced_of_canonical',
    'TuranUniversality.StructuralThree.RootedCanonicalReduction.score_le_of_normalized_reduced_bound',
    'TuranUniversality.StructuralThree.RootedCanonicalDensity.exists_admissible_compression',
    'TuranUniversality.StructuralThree.RootedCanonicalDensity.free_polynomial_le',
    'TuranUniversality.StructuralThree.RootedCanonicalDensity.free_lagrangian_le',
    'TuranUniversality.StructuralThree.RootedCanonicalDensity.density_eq',
    'TuranUniversality.StructuralThree.RootedCanonicalDensity.density_cutoff_eq',
    'TuranUniversality.StructuralThree.RootedCanonicalDensity.density_independent_cutoff',
    'TuranUniversality.StructuralThree.RootedCanonicalDensity.lt_density_iff',
    'TuranUniversality.StructuralThree.RootedCanonicalDensity.exists_admissible_lagrangian_support',
    'TuranUniversality.StructuralThree.RootedCanonicalStructure.canonical_of_symmetrized_free',
    'TuranUniversality.StructuralThree.RootedCanonicalStructure.exists_canonical_symmetrization',
    'TuranUniversality.StructuralThree.RootedCanonicalStructure.exists_canonical_extremal',
    'TuranUniversality.StructuralThree.RootedWeightedSupremum.exists_numbered_model',
    'TuranUniversality.StructuralThree.RootedWeightedSupremum.weightedValues_eq',
    'TuranUniversality.StructuralThree.RootedWeightedSupremum.supremum_eq_classLagrangian',
    'TuranUniversality.StructuralThree.RootedWeightedSupremum.lt_supremum_iff',
    'TuranUniversality.StructuralThree.RootedCompleteDensity.modelWeightedValues_eq',
    'TuranUniversality.StructuralThree.RootedCompleteDensity.modelSupremum_eq_classLagrangian',
    'TuranUniversality.StructuralThree.RootedCompleteDensity.density_eq',
    'TuranUniversality.StructuralThree.RootedCompleteDensity.free_polynomial_le',
    'TuranUniversality.StructuralThree.RootedCompleteDensity.free_lagrangian_le',
    'TuranUniversality.StructuralThree.RootedCompleteDensity.lt_density_iff_exists_model',
    'TuranUniversality.StructuralThree.RootedFreeReduction.exists_normalized_reduced',
    'TuranUniversality.StructuralThree.RootedFreeReduction.score_le_of_normalized_reduced_bound',
    'TuranUniversality.StructuralThree.RootedFreeReduction.lagrangian_le_of_normalized_reduced_bound',
    'TuranUniversality.StructuralThree.RootedFreeReduction.density_le_of_normalized_reduced_bound',
    'TuranUniversality.StructuralThree.RootedFreeReduction.normalized_reduced_score_le_density',
    'TuranUniversality.StructuralThree.RootedFreeReduction.density_eq_of_normalized_reduced_maximum',
    'TuranUniversality.StructuralThree.RootedFreeReduction.lt_density_iff_normalized_reduced',
)

spec = importlib.util.spec_from_file_location("phase_canonical_density_audit",
                                            HERE / "prepare-v5-canonical-density-audit.py")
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
    require(baseline["modules"] == 179 and baseline["declarations"] == 2037 and
            baseline["theorems"] == 1632,
            "fixed baseline size differs")
    require(sha(git("show", f"{BASE}:V5ThreeAxioms.lean")) == BASE_DRIVER_SHA256,
            "fixed baseline driver hash differs")
    require(audit.BASELINE_COMMIT == BASE and audit.BASELINE_COUNT == 2037 and
            audit.BASELINE_MODULES == 179 and audit.BASELINE_THEOREMS == 1632 and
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
    require(len(old_three) == 179 and len(old_susp) == 53, "baseline source file counts differ")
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
            "required canonical-density phase declarations missing: " +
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
        "preservation": {"unchanged_old_three_modules": 179, "unchanged_suspension_modules": 53,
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
        "scope": {
          "theorem_1_3_complete": False,
          "theorem_1_4_excluded": True,
          "given_positive_grammar_rooted_compilation": True,
          "arbitrary_inner_forbidden_graph_condition_compiled": True,
          "complete_rooted_family_exactly_characterizes_semantic_model": True,
          "complete_rooted_family_feeds_normalized_reducer": True,
          "ordinary_embedding_basis_for_supplied_grammar_compiled": True,
          "ordinary_embedding_basis_exactly_characterizes_partial_models": True,
          "named_roots_eliminated_for_supplied_finite_graph_family": True,
          "canonical_class_is_actual_inverse_homomorphism_closure": True,
          "computable_canonical_membership_by_bounded_simple_images": True,
          "canonical_class_equals_subgraph_blowup_closure": True,
          "canonical_class_exact_partition_presentation_proved": True,
          "collapsed_union_target_retains_each_data_vertex": True,
          "root_class_independence_iff_no_collapsed_edge": True,
          "computable_legal_partition_enumeration": True,
          "partial_root_presentation_preserves_probability_and_actual_score": True,
          "partial_root_presentation_preserves_weighted_hom_profiles": True,
          "canonical_models_feed_actual_normalized_reduction": True,
          "canonical_output_family_is_actual_bounded_enumeration": True,
          "canonical_output_closed_under_simple_homomorphic_images": True,
          "canonical_output_ordinary_free_iff_hom_free": True,
          "pair_covered_free_graphs_admit_actual_partial_rooting": True,
          "pair_covered_bridge_needs_no_nonempty_edge_input_premise": True,
          "symmetrized_free_graphs_are_canonical": True,
          "finite_extremal_number_has_canonical_witness_under_nonempty_edge_condition": True,
          "all_free_graphs_are_canonical_without_additional_hypotheses": False,
          "free_weighted_scores_bounded_by_actual_base_class_supremum": True,
          "minimum_support_maximizers_have_admissible_positive_support": True,
          "canonical_homomorphic_closure_transfer_connected": True,
          "ordinary_density_equals_six_times_actual_base_class_supremum": True,
          "density_transfer_needs_no_edgeless_admissibility_premise": True,
          "density_independent_of_larger_sufficient_cutoff": True,
          "complete_supplied_grammar_canonical_family_compiled": True,
          "complete_supplied_grammar_canonical_family_explicit_order_bound": True,
          "rooted_and_ordinary_actual_weighted_value_sets_equal": True,
          "complete_semantic_model_supremum_equals_actual_base_class_supremum": True,
          "complete_supplied_grammar_ordinary_density_equals_six_times_model_supremum": True,
          "strict_density_excess_has_actual_finite_complete_model_witness": True,
          "all_ordinary_output_free_weightings_reach_actual_normalized_reduced_models": True,
          "normalized_reduction_preserves_inner_graph_of_legal_intermediate_presentation": True,
          "ordinary_free_reduction_preserves_original_unpresented_graph_inner_structure": False,
          "terminal_upper_bound_transfers_to_ordinary_density": True,
          "actual_normalized_reduced_model_gives_ordinary_density_lower_bound": True,
          "terminal_bound_plus_actual_attaining_witness_identifies_density": True,
          "strict_density_excess_iff_actual_normalized_reduced_witness": True,
          "root_code_family_and_logical_rule_list_remain_inputs": True,
          "inner_forbidden_graph_P_remains_an_input": True,
          "paper_machine_specific_ordinary_family_compiled": False,
          "machine_specific_pattern_list_compiled": False,
          "base_class_supremum_identified_with_manuscript_F": False,
          "terminal_bound_identified_with_manuscript_F": False,
          "encoded_primrec_compiler_proved": False,
          "full_machine_specific_extremal_phase_classification_complete": False,
          "original_vertex_edit_stability_completed": False,
          "rooted_catalogue_realizes_uses_fixed_roots_and_data_sort": True,
          "ordinary_output_embeddings_require_root_or_sort_preservation": False,
          "independent_kernel_replay_performed": False,
          "palomar_comparator_rerun": False,
          "remote_push_performed": False
        },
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
