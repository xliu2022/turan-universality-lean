#!/usr/bin/env python3
"""Check the physical-grammar phase after source freeze, build and both axiom runs.

This script does not run Lean proofs or Lake builds. It validates exact axiom
coverage, frozen source and driver hashes, the unchanged verified baseline,
the installed pinned compiler/packages, and a fresh source-policy result.
It writes the final phase result only after every required check succeeds.

Expected evidence in this directory:
  v5-physical-grammar-phase-audit-expected.json
  v5-physical-grammar-phase-build.log
  v5-physical-grammar-phase-axioms.log
  v5-suspension-axioms.log
  v5-physical-grammar-phase-source-policy.log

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
BASE = '1d5f5d31f9af46b53dc4c25e45113b12b1b27065'
PREFIX = 'v5-physical-grammar-phase'
BASE_EXPECTED = 'docs/verification/v5-canonical-density-2026-12-10/v5-canonical-density-audit-expected.json'
BASE_EXPECTED_SHA256 = '5a7037b486866b2a5695b37fff02d1c3d7418ee885d87f274d22ea3f32f1425a'
BASE_DRIVER_SHA256 = '8b23abef4a65ae6da6c40e642297c03a6bef5cb4d411042b5ce89e1955ebb455'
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
    'TuranUniversality.StructuralThree.StructuralPhysicalTypes.kind_card',
    'TuranUniversality.StructuralThree.StructuralPhysicalTypes.schema',
    'TuranUniversality.StructuralThree.StructuralPhysicalTypes.modules',
    'TuranUniversality.StructuralThree.StructuralPhysicalTypes.phase_modules_equal',
    'TuranUniversality.StructuralThree.StructuralPhysicalTypes.terminal_no_output',
    'TuranUniversality.StructuralThree.StructuralPhysicalTypes.initial_no_time_center',
    'TuranUniversality.StructuralThree.ElementaryTypeRules.family',
    'TuranUniversality.StructuralThree.ElementaryTypeRules.family_positive',
    'TuranUniversality.StructuralThree.ElementaryTypeRules.family_card_le',
    'TuranUniversality.StructuralThree.ElementaryTypeRules.free_iff',
    'TuranUniversality.StructuralThree.ComputationalGrammar.catalogue',
    'TuranUniversality.StructuralThree.ComputationalGrammar.catalogue_positive',
    'TuranUniversality.StructuralThree.ComputationalGrammar.catalogue_count_le',
    'TuranUniversality.StructuralThree.ComputationalGrammar.catalogue_atoms_card_le',
    'TuranUniversality.StructuralThree.ComputationalGrammar.catalogue_card_le',
    'TuranUniversality.StructuralThree.ComputationalSemantics.free_catalogue_iff',
    'TuranUniversality.StructuralThree.ComputationalArrows.horizontal_right_unique',
    'TuranUniversality.StructuralThree.ComputationalArrows.horizontal_left_unique',
    'TuranUniversality.StructuralThree.ComputationalArrows.vertical_right_unique',
    'TuranUniversality.StructuralThree.ComputationalArrows.vertical_left_unique',
    'TuranUniversality.StructuralThree.ComputationalArrows.routes_same_target',
    'TuranUniversality.StructuralThree.ComputationalArrows.routes_same_source',
    'TuranUniversality.StructuralThree.ComputationalArrows.exists_vertical_iff_routes',
    'TuranUniversality.StructuralThree.ComputationalArrows.exists_vertical_predecessor_iff_routes',
    'TuranUniversality.StructuralThree.ComputationalArrows.jCopies_of_relation',
    'TuranUniversality.StructuralThree.ComputationalArrows.kCopies_of_relation',
    'TuranUniversality.StructuralThree.ComputationalArrows.leaf_pair_not_time',
    'TuranUniversality.StructuralThree.ComputationalArrows.mem_horizontalMatching',
    'TuranUniversality.StructuralThree.ComputationalArrows.mem_verticalMatching',
    'TuranUniversality.StructuralThree.ComputationalArrows.complete_arrows_unique_of_reduced',
    'TuranUniversality.StructuralThree.PhysicalComputationalArrows.unitJ_state_eq',
    'TuranUniversality.StructuralThree.PhysicalComputationalArrows.unitK_state_eq',
    'TuranUniversality.StructuralThree.PhysicalComputationalArrows.horizontal_iff_state_certificate',
    'TuranUniversality.StructuralThree.PhysicalComputationalArrows.vertical_iff_state_certificate',
    'TuranUniversality.StructuralThree.PhysicalComputationalArrows.vertical_source_nonterminal',
    'TuranUniversality.StructuralThree.PhysicalComputationalArrows.vertical_target_noninitial',
    'TuranUniversality.StructuralThree.PhysicalComputationalArrows.terminal_no_vertical',
    'TuranUniversality.StructuralThree.PhysicalComputationalArrows.initial_no_vertical_predecessor',
    'TuranUniversality.StructuralThree.PhysicalComputationalArrows.terminal_horizontal_not_time_leaf',
    'TuranUniversality.StructuralThree.StructuralPhaseRules.family',
    'TuranUniversality.StructuralThree.StructuralPhaseRules.positive_family',
    'TuranUniversality.StructuralThree.StructuralPhaseRules.family_count_le',
    'TuranUniversality.StructuralThree.StructuralPhaseRules.family_atoms_le',
    'TuranUniversality.StructuralThree.StructuralPhaseRules.free_opposition_iff',
    'TuranUniversality.StructuralThree.StructuralPhaseRules.opposite_of_free',
    'TuranUniversality.StructuralThree.DecodedMatchingExtraction.matching',
    'TuranUniversality.StructuralThree.DecodedMatchingExtraction.matching_pairs',
    'TuranUniversality.StructuralThree.DecodedMatchingExtraction.covered_of_reduced',
    'TuranUniversality.StructuralThree.DecodedPhaseSystem.matchingAt_pairs',
    'TuranUniversality.StructuralThree.DecodedPhaseSystem.system',
    'TuranUniversality.StructuralThree.PhaseRelations.System.no_common_JF',
    'TuranUniversality.StructuralThree.PhaseRelations.System.defect_nonneg',
    'TuranUniversality.StructuralThree.PhaseCompletion.exists_completion',
    'TuranUniversality.StructuralThree.PhaseCompletion.connected_iff_four',
    'TuranUniversality.StructuralThree.PhaseCompletion.third_matching_dichotomy',
    'TuranUniversality.StructuralThree.PhaseCompletion.Completion.distinct',
    'TuranUniversality.StructuralThree.PhaseCompletion.Completion.component_card',
    'TuranUniversality.StructuralThree.PhasePathEnergy.grounded_path_bound',
    'TuranUniversality.StructuralThree.PhasePathEnergy.graph_grounded_bound',
    'TuranUniversality.StructuralThree.PhaseEnergy.Matching.groundEdges_energy_le',
    'TuranUniversality.StructuralThree.PhaseEnergy.groundEdges_energy_le',
    'TuranUniversality.StructuralThree.PhaseEnergy.open_grounded_bound',
    'TuranUniversality.StructuralThree.PhaseEnergy.closed_of_small_defect',
    'TuranUniversality.StructuralThree.PhaseEnergy.completion_square_distance',
    'TuranUniversality.StructuralThree.PhaseEnergy.completion_of_small_defect',
    'TuranUniversality.StructuralThree.EffectiveEnergy.Network.energy_eq_zero_iff',
    'TuranUniversality.StructuralThree.EffectiveEnergy.horizontal_copy_bound',
    'TuranUniversality.StructuralThree.EffectiveEnergy.vertical_copy_bound',
    'TuranUniversality.StructuralThree.EffectiveEnergy.incomplete_component_bound',
    'TuranUniversality.StructuralThree.EffectiveEnergy.Network.first_drop_barrier',
    'TuranUniversality.StructuralThree.EffectiveEnergy.Network.reachable_weight_gt_half',
    'TuranUniversality.StructuralThree.EffectiveEnergy.Network.reachable_not_grounded',
    'TuranUniversality.StructuralThree.EffectiveEnergy.Network.no_reachable_doubling_cycle',
    'TuranUniversality.StructuralThree.EffectiveEnergy.positive_gain_budget',
    'TuranUniversality.StructuralThree.EffectiveEnergy.port_weight_gt_quarter',
    'TuranUniversality.StructuralThree.EffectiveEnergy.positive_gain_port_budget',
    'TuranUniversality.StructuralThree.RootedStrictComplete.free_expanded_separated_iff',
    'TuranUniversality.StructuralThree.RootedStrictComplete.semantic_iff',
    'TuranUniversality.StructuralThree.RootedStrictComplete.model_iff',
    'TuranUniversality.StructuralThree.RootedStrictComplete.rootedFamily_order_le',
    'TuranUniversality.StructuralThree.RootedStrictComplete.weightedValues_eq',
    'TuranUniversality.StructuralThree.RootedStrictComplete.density_eq',
    'TuranUniversality.StructuralThree.RootedStrictComplete.lt_density_iff',
    'TuranUniversality.StructuralThree.StructuralLocalGrammar.positive',
    'TuranUniversality.StructuralThree.StructuralLocalGrammar.count_le',
    'TuranUniversality.StructuralThree.StructuralLocalGrammar.atoms_le',
    'TuranUniversality.StructuralThree.StructuralLocalGrammar.free_laws_iff',
    'TuranUniversality.StructuralThree.StructuralLocalGrammar.allowed_of_free',
    'TuranUniversality.StructuralThree.StructuralLocalCompiler.rooted_order_le',
    'TuranUniversality.StructuralThree.StructuralLocalCompiler.ordinary_order_le',
    'TuranUniversality.StructuralThree.StructuralLocalCompiler.density_eq',
    'TuranUniversality.StructuralThree.StructuralLocalCompiler.model_iff',
    'TuranUniversality.StructuralThree.StructuralLocalCompiler.computational_laws',
    'TuranUniversality.StructuralThree.StructuralLocalCompiler.phaseSystem',
    'TuranUniversality.StructuralThree.StructuralLocalCompiler.horizontalMatching',
    'TuranUniversality.StructuralThree.StructuralLocalCompiler.verticalMatching',
    'TuranUniversality.StructuralThree.StructuralPhaseCompletion.Witness',
    'TuranUniversality.StructuralThree.StructuralPhaseCompletion.witness_of_completion',
    'TuranUniversality.StructuralThree.StructuralPhaseCompletion.of_small_defect',
    'TuranUniversality.StructuralThree.StructuralPhaseCompletion.of_zero_defect',
    'TuranUniversality.StructuralThree.StructuralPhaseCompletion.covered_of_reduced',
    'TuranUniversality.StructuralThree.CausalTermination.ArrowSystem.ofMatchings',
    'TuranUniversality.StructuralThree.CausalTermination.ArrowSystem.missingTime',
    'TuranUniversality.StructuralThree.CausalTermination.ArrowSystem.network',
    'TuranUniversality.StructuralThree.CausalTermination.ArrowSystem.network_energy',
    'TuranUniversality.StructuralThree.CausalTermination.ArrowSystem.TimeReachable.exists_path',
    'TuranUniversality.StructuralThree.CausalTermination.ArrowSystem.outgoing_of_reachable',
    'TuranUniversality.StructuralThree.CausalTermination.ArrowSystem.exists_terminal_of_reachable',
    'TuranUniversality.StructuralThree.CausalTermination.ArrowSystem.exists_terminal',
    'TuranUniversality.StructuralThree.CausalTermination.ArrowSystem.exists_terminal_path',
    'TuranUniversality.StructuralThree.CausalTermination.ArrowSystem.exists_terminal_of_positive_gain',
    'TuranUniversality.Weighted.PartialMatching.compose',
    'TuranUniversality.Weighted.PartialMatching.mem_compose',
    'TuranUniversality.Weighted.PartialMatching.compose_defect_le',
    'TuranUniversality.Weighted.PartialMatching.restrict_defect_le',
    'TuranUniversality.StructuralThree.PhysicalComputationalArrows.terminal_not_unitK',
    'TuranUniversality.StructuralThree.PhaseAttachment.mem_attachment',
    'TuranUniversality.StructuralThree.PhaseAttachment.card_pairs_le_one',
    'TuranUniversality.StructuralThree.PhaseAttachment.defect_le',
    'TuranUniversality.StructuralThree.PhaseAttachment.defect_eq_zero',
    'TuranUniversality.StructuralThree.PhaseAttachment.pairs_eq_singleton_of_completion',
    'TuranUniversality.StructuralThree.PhaseAttachment.payload_has_partner_of_zero',
    'TuranUniversality.StructuralThree.PhaseAttachment.seed_has_partner_of_zero',
    'TuranUniversality.StructuralThree.PhaseZeroEnergy.closed_of_nonzero',
    'TuranUniversality.StructuralThree.PhaseZeroEnergy.completion_of_nonzero',
    'TuranUniversality.StructuralThree.PhaseZeroEnergy.nonzero_connects_payload',
    'TuranUniversality.StructuralThree.PhaseZeroEnergy.nonzero_support_subset_four',
    'TuranUniversality.StructuralThree.PhaseZeroEnergy.zero_outside_four',
    'TuranUniversality.StructuralThree.PhaseZeroEnergy.phase_mass_eq_four',
    'TuranUniversality.StructuralThree.PhaseTemplates.system',
    'TuranUniversality.StructuralThree.PhaseTemplates.completion',
    'TuranUniversality.StructuralThree.PhaseTemplates.systems_ne',
    'TuranUniversality.StructuralThree.PhaseTemplates.weightedDefect_false',
    'TuranUniversality.StructuralThree.PhaseTemplates.weightedDefect_true',
    'TuranUniversality.StructuralThree.PhaseTemplates.weightedDefect_swap',
    'TuranUniversality.StructuralThree.PhaseTemplates.positive_zero_defect_realization',
    'TuranUniversality.StructuralThree.EffectiveEnergy.Network.append_energy',
    'TuranUniversality.StructuralThree.EffectiveEnergy.Network.append_energy_le',
    'TuranUniversality.StructuralThree.HorizontalEffectiveEnergy.unitNetwork_energy_le',
    'TuranUniversality.StructuralThree.HorizontalEffectiveEnergy.horizontal_mem',
    'TuranUniversality.StructuralThree.HorizontalEffectiveEnergy.horizontal_defect_le',
    'TuranUniversality.StructuralThree.HorizontalEffectiveEnergy.horizontal_network_energy_le',
    'TuranUniversality.StructuralThree.HorizontalEffectiveEnergy.attachment_network_energy_le',
    'TuranUniversality.StructuralThree.HorizontalEffectiveEnergy.assembled_energy_le_eight',
    'TuranUniversality.StructuralThree.StructuralHorizontalEnergy.capacityMatching',
    'TuranUniversality.StructuralThree.StructuralHorizontalEnergy.jcMatching',
    'TuranUniversality.StructuralThree.StructuralHorizontalEnergy.rcMatching',
    'TuranUniversality.StructuralThree.StructuralHorizontalEnergy.mem_jcMatching',
    'TuranUniversality.StructuralThree.StructuralHorizontalEnergy.mem_rcMatching',
    'TuranUniversality.StructuralThree.StructuralHorizontalEnergy.typedHorizontal',
    'TuranUniversality.StructuralThree.StructuralHorizontalEnergy.mem_typedHorizontal',
    'TuranUniversality.StructuralThree.StructuralHorizontalEnergy.horizontal_pairs_eq',
    'TuranUniversality.StructuralThree.StructuralHorizontalEnergy.horizontal_defect_le',
    'TuranUniversality.StructuralThree.StructuralCausalTermination.timeExempt',
    'TuranUniversality.StructuralThree.StructuralCausalTermination.timeExempt_declared',
    'TuranUniversality.StructuralThree.StructuralCausalTermination.timeExempt_false_iff',
    'TuranUniversality.StructuralThree.StructuralCausalTermination.arrows',
    'TuranUniversality.StructuralThree.StructuralCausalTermination.mem_vertical',
    'TuranUniversality.StructuralThree.StructuralCausalTermination.time_reachable_master',
    'TuranUniversality.StructuralThree.StructuralCausalTermination.missingTime_iff',
    'TuranUniversality.StructuralThree.StructuralCausalTermination.terminal_path_of_reachable',
    'TuranUniversality.StructuralThree.StructuralCausalTermination.phase_and_terminal_of_small_defect',
)

PHASE_SCOPE = {'theorem_1_3_complete': False,
 'theorem_1_4_excluded': True,
 'previous_theorem_9_1_sources_preserved': True,
 'previous_canonical_density_transfer_sources_preserved': True,
 'physical_type_schema_has_exactly_seven_indexed_modules': True,
 'physical_output_types_exist_only_for_nonterminal_states': True,
 'finite_elementary_one_root_permission_catalogue_compiled': True,
 'concrete_computational_capacity_copy_coherence_catalogue_compiled': True,
 'computational_catalogue_includes_all_compatible_role_identifications': True,
 'computational_catalogue_exact_semantic_laws_proved': True,
 'common_time_star_leaf_incidence_excluded_by_actual_pattern': True,
 'complete_physical_horizontal_and_vertical_certificates_are_partial_injections_on_covered_support': True,
 'reduced_positive_support_supplies_actual_required_guards': True,
 'physical_unit_copies_preserve_actual_state': True,
 'complete_vertical_sources_nonterminal_and_targets_noninitial': True,
 'concrete_finite_phase_rule_family_compiled': True,
 'phase_opposition_includes_identified_two_position_common_edge_witness': True,
 'actual_phase_system_derived_from_phase_family_avoidance_on_covered_support': True,
 'closed_payload_phase_component_has_four_vertices_and_two_third_matching_options': True,
 'actual_phase_matching_defect_controls_grounded_open_components': True,
 'small_actual_phase_defect_forces_phase_completion_and_component_weight_lower_bounds': True,
 'indexed_effective_network_retains_parallel_edge_residuals': True,
 'effective_first_drop_and_grounding_barriers_proved': True,
 'reachable_doubling_cycles_excluded_under_energy_budget': True,
 'local_horizontal_vertical_copy_error_scalar_bounds_proved': True,
 'global_physical_to_effective_energy_bound_E_le_eight_D_proved': False,
 'strict_pattern_semantics_preserved_by_separation_before_complete_compiler': True,
 'concrete_local_physical_rule_family_count_at_most_five_atoms_at_most_ten': True,
 'local_physical_rule_family_compiled_to_actual_complete_rooted_family': True,
 'local_physical_rule_family_compiled_to_actual_ordinary_canonical_family': True,
 'local_physical_family_explicit_rooted_and_ordinary_order_bounds_proved': True,
 'local_physical_family_density_equals_six_times_actual_model_supremum': True,
 'local_physical_catalogue_includes_causal_transition_commutation_prefix_rules': False,
 'root_code_family_remains_an_input': True,
 'inner_forbidden_graph_P_remains_an_input': True,
 'finite_state_type_initial_terminal_and_seed_predicates_remain_inputs': True,
 'full_machine_specific_L_beta_pattern_list_compiled': False,
 'paper_machine_specific_ordinary_family_compiled': False,
 'base_class_supremum_identified_with_manuscript_F': False,
 'terminal_bound_identified_with_manuscript_F': False,
 'encoded_primrec_compiler_proved': False,
 'full_machine_specific_extremal_phase_classification_complete': False,
 'original_vertex_edit_stability_completed': False,
 'independent_kernel_replay_performed': False,
 'palomar_comparator_rerun': False,
 'remote_push_performed': False,
 'small_phase_defect_in_actual_compiled_rooted_graph_yields_four_vertex_root_block_witness': True,
 'zero_phase_defect_in_actual_compiled_rooted_graph_gives_equal_four_weights': True,
 'phase_grammar_alone_forces_closed_components_without_energy_or_completeness': False,
 'finite_effective_network_computed_from_actual_arrow_pair_sets': True,
 'finite_terminal_path_proved_under_effective_energy_gate': True,
 'finite_terminal_path_has_length_less_than_vertex_count_and_half_mass_bound': True,
 'positive_gain_terminal_path_requires_separate_physical_energy_bound': True,
 'terminal_path_alone_proves_paper_machine_halting_equivalence': False,
 'countable_physical_zero_defect_component_classification_complete': False,
 'kc_capacity_copy_and_coherence_use_prescribed_nonterminal_source_domain': True,
 'terminal_master_unrelated_kc_block_baseline_not_decoded_as_unitK': True,
 'actual_matching_composition_defect_includes_all_unmatched_endpoint_squares': True,
 'derived_phase_attachment_actual_pair_set_and_at_most_one_edge_proved': True,
 'derived_phase_attachment_complete_defect_le_two_JF_defects_proved': True,
 'complete_horizontal_defect_comparison_for_actual_unit_matchings_proved': True,
 'typed_Jc_Rc_matchings_extracted_from_actual_compiled_graph': True,
 'typed_horizontal_pairs_equal_existing_actual_complete_H_certificates': True,
 'complete_horizontal_defect_bound_connected_to_actual_compiled_graph': True,
 'horizontal_missing_incidence_domains_include_only_declared_masters': True,
 'assembled_eightfold_energy_bound_conditional_on_vertical_comparison_proved': True,
 'full_vertical_physical_defect_comparison_proved': False,
 'effective_terminal_network_and_master_exemptions_extracted_from_actual_compiled_graph': True,
 'compiled_graph_actual_seed_to_terminal_state_path_under_two_explicit_energy_bounds': True,
 'complete_paper_effective_network_all_named_missing_incidence_energy_identified': False,
 'zero_phase_nonzero_support_unique_four_without_fintype_ambient': True,
 'zero_phase_support_theorem_still_uses_finite_phase_domains': True,
 'two_distinct_Fin4_phase_templates_and_positive_zero_defect_realizations_constructed': True,
 'actual_phase_weighted_defect_formulas_and_port_root_swap_proved': True,
 'full_physical_hypergraph_realization_of_both_extremal_phases_proved': False}

spec = importlib.util.spec_from_file_location("phase_physical_grammar_audit",
                                            HERE / "prepare-v5-physical-grammar-phase-audit.py")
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
    require(baseline["modules"] == 191 and baseline["declarations"] == 2229 and
            baseline["theorems"] == 1799,
            "fixed baseline size differs")
    require(sha(git("show", f"{BASE}:V5ThreeAxioms.lean")) == BASE_DRIVER_SHA256,
            "fixed baseline driver hash differs")
    require(audit.BASELINE_COMMIT == BASE and audit.BASELINE_COUNT == 2229 and
            audit.BASELINE_MODULES == 191 and audit.BASELINE_THEOREMS == 1799 and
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
    require(len(old_three) == 191 and len(old_susp) == 53, "baseline source file counts differ")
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
            "required physical-grammar phase declarations missing: " +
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
        "preservation": {"unchanged_old_three_modules": 191, "unchanged_suspension_modules": 53,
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
