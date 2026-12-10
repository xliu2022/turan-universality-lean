#!/usr/bin/env python3
"""Generate and verify the full StructuralThree #print-axioms inventory.

The lexer follows scripts/check-lean-sources.py: comments (including nested
ones), strings, raw strings, and quoted identifiers cannot impersonate Lean
commands. Quoted identifiers are retained separately when reading real names.
Namespace and section scopes are distinct; private declarations are excluded.
This is a source inventory, not a substitute for Lean elaboration or its kernel.
Unrecognized declaration placement fails closed instead of dropping a name.

Commands (all paths have useful defaults relative to this script):
  python3 prepare-v5-rooted-compiler-audit.py selftest
  python3 prepare-v5-rooted-compiler-audit.py generate
  python3 prepare-v5-rooted-compiler-audit.py check --log LOG

Only generate writes the Lean driver and expected inventory. Check verifies
exact log coverage, no duplicated records, standard axioms only, the fixed
1567-name baseline, and unchanged source/driver hashes. It optionally writes a
machine-readable result using --result. No command invokes Lean or lake.
"""

from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
import sys


RUNTIME = Path(__file__).resolve().parent
DEFAULT_REPO = next((p for p in RUNTIME.parents if (p / "lakefile.toml").is_file()),
                    RUNTIME.parent / "recovery-v4-baseline")
SOURCE_SUBDIR = Path("TuranUniversality/StructuralThree")
ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
DECLARATION_KINDS = frozenset({"theorem", "lemma", "def", "abbrev", "structure", "inductive"})
BASELINE_COUNT = 1567
BASELINE_COMMIT = "31033e71dc8b2d1270aa4501cb754ca5911b8393"
BASELINE_EXPECTED_SHA256 = "59900b114f890ff99d13eee0d9be0d67bb4e79f0506f7c51e4777617ae4f3217"
BASELINE_DRIVER_SHA256 = "b70da79e84a60a588320407e59947bb25eaea462f634e69b332cdb55e316c0ae"
BASELINE_NAMES = (
    'TuranUniversality.StructuralThree.ActiveFirstCompletion.ActiveCovered',
    'TuranUniversality.StructuralThree.ActiveFirstCompletion.reduced_of_exterior',
    'TuranUniversality.StructuralThree.ActiveFirstCompletion.ExteriorCertificate.all_active_fixed',
    'TuranUniversality.StructuralThree.ActiveFirstCompletion.ExteriorCertificate.all_reduced',
    'TuranUniversality.StructuralThree.ActiveFirstCompletion.ExteriorCertificate.mean_active_cube',
    'TuranUniversality.StructuralThree.ActiveFirstCompletion.ExteriorCertificate.mean_score',
    'TuranUniversality.StructuralThree.ActiveFirstCompletion.Certificate',
    'TuranUniversality.StructuralThree.ActiveFirstCompletion.active_covered',
    'TuranUniversality.StructuralThree.ActiveFirstCompletion.exists_certificate_of_active_first',
    'TuranUniversality.StructuralThree.ActiveFirstCompletion.exists_certificate',
    'TuranUniversality.StructuralThree.ActiveFirstCompletion.Certificate.mean_score',
    'TuranUniversality.StructuralThree.ActiveFirstCompletion.Certificate.mean_upgraded_score',
    'TuranUniversality.StructuralThree.ActiveFirstCompletion.Certificate.mean_category',
    'TuranUniversality.StructuralThree.ActiveFirstCompletion.Certificate.original_nonneg',
    'TuranUniversality.StructuralThree.ActiveFirstCompletion.Certificate.upgraded_gain_le_deficit',
    'TuranUniversality.StructuralThree.ActiveFirstCompletion.Certificate.coefficient_and_nonneighbor_deficit',
    'TuranUniversality.StructuralThree.ActiveFirstCompletion.Certificate.coefficient_and_nonneighbor_rigidity',
    'TuranUniversality.StructuralThree.ActiveFirstCompletion.exists_canonical_certificate',
    'TuranUniversality.StructuralThree.ActiveFirstReduction.nonneighbors',
    'TuranUniversality.StructuralThree.ActiveFirstReduction.mem_nonneighbors',
    'TuranUniversality.StructuralThree.ActiveFirstReduction.nonneighbors_subset',
    'TuranUniversality.StructuralThree.ActiveFirstReduction.active_not_mem_nonneighbors',
    'TuranUniversality.StructuralThree.ActiveFirstReduction.nonneighbors_positive',
    'TuranUniversality.StructuralThree.ActiveFirstReduction.nonneighbors_uncovered',
    'TuranUniversality.StructuralThree.ActiveFirstReduction.covered_of_not_mem_nonneighbors',
    'TuranUniversality.StructuralThree.ActiveFirstReduction.Certificate',
    'TuranUniversality.StructuralThree.ActiveFirstReduction.Certificate.zero_stays_zero',
    'TuranUniversality.StructuralThree.ActiveFirstReduction.exists_certificate',
    'TuranUniversality.StructuralThree.ActiveFirstReduction.exists_canonical_certificate',
    'TuranUniversality.StructuralThree.ActiveFirstReduction.Certificate.mean_active',
    'TuranUniversality.StructuralThree.ActiveFirstReduction.Certificate.mean_active_cube',
    'TuranUniversality.StructuralThree.ActiveFirstReduction.Certificate.mean_score',
    'TuranUniversality.StructuralThree.ActiveFirstReduction.Certificate.mean_upgraded_score',
    'TuranUniversality.StructuralThree.ActiveFirstReduction.Certificate.mean_category',
    'TuranUniversality.StructuralThree.ActiveFirstRigidity.expectedGain',
    'TuranUniversality.StructuralThree.ActiveFirstRigidity.expectedGain_eq',
    'TuranUniversality.StructuralThree.ActiveFirstRigidity.scalar_gain_le_expectedGain',
    'TuranUniversality.StructuralThree.ActiveFirstRigidity.expected_gain_quantitative',
    'TuranUniversality.StructuralThree.ActiveFirstRigidity.active_first_deficit',
    'TuranUniversality.StructuralThree.ActiveFirstRigidity.active_first_weighted_nonneighbor_deficit',
    'TuranUniversality.StructuralThree.ActiveFirstRigidity.active_first_rigidity',
    'TuranUniversality.StructuralThree.ActualCodeCompletion.compatible_iff_rootLink_subset',
    'TuranUniversality.StructuralThree.ActualCodeCompletion.candidates_bridge',
    'TuranUniversality.StructuralThree.ActualCodeCompletion.model',
    'TuranUniversality.StructuralThree.ActualCodeCompletion.model_matchingCode',
    'TuranUniversality.StructuralThree.ActualCodeCompletion.model_rootLink',
    'TuranUniversality.StructuralThree.ActualCodeCompletion.model_rootTriples',
    'TuranUniversality.StructuralThree.ActualCodeCompletion.model_dataLink',
    'TuranUniversality.StructuralThree.ActualCodeCompletion.model_dataTriples',
    'TuranUniversality.StructuralThree.ActualCodeCompletion.model_edges_subset',
    'TuranUniversality.StructuralThree.ActualCodeCompletion.model_idempotent',
    'TuranUniversality.StructuralThree.ActualCodeCompletion.graph',
    'TuranUniversality.StructuralThree.ActualCodeCompletion.graph_rootLink',
    'TuranUniversality.StructuralThree.ActualCodeCompletion.graph_rootTriples',
    'TuranUniversality.StructuralThree.ActualCodeCompletion.graph_dataLink',
    'TuranUniversality.StructuralThree.ActualCodeCompletion.graph_dataTriples',
    'TuranUniversality.StructuralThree.ActualCodeCompletion.edges_subset',
    'TuranUniversality.StructuralThree.ActualCodeCompletion.candidates_graph',
    'TuranUniversality.StructuralThree.ActualCodeCompletion.compatible_graph_iff',
    'TuranUniversality.StructuralThree.ActualCodeCompletion.oneRoot_edge_iff',
    'TuranUniversality.StructuralThree.ActualCodeCompletion.oneRoot_block_iff',
    'TuranUniversality.StructuralThree.ActualCodeCompletion.shadow_iff',
    'TuranUniversality.StructuralThree.ActualCodeCompletion.dataOnly_edge_iff',
    'TuranUniversality.StructuralThree.ActualCodeCompletion.isOuter',
    'TuranUniversality.StructuralThree.ActualCodeCompletion.idempotent',
    'TuranUniversality.StructuralThree.ActualCodeCompletion.score_mono',
    'TuranUniversality.StructuralThree.ActualRootedLinks.model_ext',
    'TuranUniversality.StructuralThree.ActualRootedLinks.model_ext_of_links',
    'TuranUniversality.StructuralThree.ActualRootedLinks.mem_toRGraph',
    'TuranUniversality.StructuralThree.ActualRootedLinks.mem_ofRGraph',
    'TuranUniversality.StructuralThree.ActualRootedLinks.ofRGraph_toRGraph',
    'TuranUniversality.StructuralThree.ActualRootedLinks.rootPair_mem',
    'TuranUniversality.StructuralThree.ActualRootedLinks.dataPair_mem',
    'TuranUniversality.StructuralThree.ActualRootedLinks.isOuter_iff_dataTriples_empty',
    'TuranUniversality.StructuralThree.ActualTypeCertificates.Realized',
    'TuranUniversality.StructuralThree.ActualTypeCertificates.realized_iff_edges',
    'TuranUniversality.StructuralThree.ActualTypeCertificates.Realized.mono',
    'TuranUniversality.StructuralThree.ActualTypeCertificates.realized_iff_twoRoot_edges',
    'TuranUniversality.StructuralThree.ActualTypeCertificates.declarationCertificates',
    'TuranUniversality.StructuralThree.ActualTypeCertificates.illegalCertificates',
    'TuranUniversality.StructuralThree.ActualTypeCertificates.mem_declarationCertificates',
    'TuranUniversality.StructuralThree.ActualTypeCertificates.mem_illegalCertificates',
    'TuranUniversality.StructuralThree.ActualTypeCertificates.exists_declarationCertificate',
    'TuranUniversality.StructuralThree.ActualTypeCertificates.declared_iff_certificate',
    'TuranUniversality.StructuralThree.ActualTypeCertificates.illegal_iff_certificate',
    'TuranUniversality.StructuralThree.ActualTypeCertificates.nonempty_iff_no_illegal_certificate',
    'TuranUniversality.StructuralThree.ActualTypeCertificates.declared_iff_certificate_of_no_illegal',
    'TuranUniversality.StructuralThree.ActualTypeCertificates.declarationCertificate_card_le',
    'TuranUniversality.StructuralThree.ActualTypeCertificates.illegalCertificate_card_le',
    'TuranUniversality.StructuralThree.AlgebraicOptimization.isAlgebraic_of_isLocalMax_of_negative_curvature',
    'TuranUniversality.StructuralThree.AlgebraicOptimization.finite_adjoin_of_isLocalMax_of_negative_curvature',
    'TuranUniversality.StructuralThree.AmbiguityDeletion.normalize',
    'TuranUniversality.StructuralThree.AmbiguityDeletion.weights',
    'TuranUniversality.StructuralThree.AmbiguityDeletion.weights_eq_scale',
    'TuranUniversality.StructuralThree.AmbiguityDeletion.weights_zero',
    'TuranUniversality.StructuralThree.AmbiguityDeletion.weights_at_original',
    'TuranUniversality.StructuralThree.AmbiguityDeletion.normalize_nonneg',
    'TuranUniversality.StructuralThree.AmbiguityDeletion.weights_nonneg',
    'TuranUniversality.StructuralThree.AmbiguityDeletion.normalize_mass',
    'TuranUniversality.StructuralThree.AmbiguityDeletion.weights_mass',
    'TuranUniversality.StructuralThree.AmbiguityDeletion.normalize_probability',
    'TuranUniversality.StructuralThree.AmbiguityDeletion.cubic',
    'TuranUniversality.StructuralThree.AmbiguityDeletion.cubicSlope',
    'TuranUniversality.StructuralThree.AmbiguityDeletion.cubicMarginal',
    'TuranUniversality.StructuralThree.AmbiguityDeletion.hasDerivAt_cubic',
    'TuranUniversality.StructuralThree.AmbiguityDeletion.continuous_cubic',
    'TuranUniversality.StructuralThree.AmbiguityDeletion.cubic_euler',
    'TuranUniversality.StructuralThree.AmbiguityDeletion.value',
    'TuranUniversality.StructuralThree.AmbiguityDeletion.slope',
    'TuranUniversality.StructuralThree.AmbiguityDeletion.marginal',
    'TuranUniversality.StructuralThree.AmbiguityDeletion.value_eq_polynomial',
    'TuranUniversality.StructuralThree.AmbiguityDeletion.marginal_eq_polynomial',
    'TuranUniversality.StructuralThree.AmbiguityDeletion.hasDerivAt_value',
    'TuranUniversality.StructuralThree.AmbiguityDeletion.continuous_value',
    'TuranUniversality.StructuralThree.AmbiguityDeletion.deriv_value',
    'TuranUniversality.StructuralThree.AmbiguityDeletion.euler_identity',
    'TuranUniversality.StructuralThree.AmbiguityDeletion.deriv_euler_identity',
    'TuranUniversality.StructuralThree.AmbiguityDeletion.value_at_original',
    'TuranUniversality.StructuralThree.AmbiguityDeletion.value_zero',
    'TuranUniversality.StructuralThree.AmbiguityDirectionArithmetic.g',
    'TuranUniversality.StructuralThree.AmbiguityDirectionArithmetic.d',
    'TuranUniversality.StructuralThree.AmbiguityDirectionArithmetic.center_gap',
    'TuranUniversality.StructuralThree.AmbiguityDirectionArithmetic.g_shift',
    'TuranUniversality.StructuralThree.AmbiguityDirectionArithmetic.deviation_le',
    'TuranUniversality.StructuralThree.AmbiguityDirectionArithmetic.center_slope_abs_le',
    'TuranUniversality.StructuralThree.AmbiguityDirectionArithmetic.g_le_center',
    'TuranUniversality.StructuralThree.AmbiguityDirectionArithmetic.above_turning_point',
    'TuranUniversality.StructuralThree.AmbiguityDirectionArithmetic.d_pos',
    'TuranUniversality.StructuralThree.AmbiguityDirectionArithmetic.error_budget_le',
    'TuranUniversality.StructuralThree.AmbiguityDirectionArithmetic.reserve_le',
    'TuranUniversality.StructuralThree.AmbiguityDirectionArithmetic.high_score_gap',
    'TuranUniversality.StructuralThree.AmbiguityDirectionArithmetic.g_add_le',
    'TuranUniversality.StructuralThree.type_pairs_variance_identity',
    'TuranUniversality.StructuralThree.ScalarData.ambiguousPhi',
    'TuranUniversality.StructuralThree.ScalarData.cappedPhi',
    'TuranUniversality.StructuralThree.ScalarData.cappedScore',
    'TuranUniversality.StructuralThree.ScalarData.ambiguousPhi_le_cappedPhi',
    'TuranUniversality.StructuralThree.ScalarData.full_code_sum_bound',
    'TuranUniversality.StructuralThree.ScalarData.cappedPhi_le_single_code',
    'TuranUniversality.StructuralThree.ScalarData.cappedPhi_le_strong_code',
    'TuranUniversality.StructuralThree.ScalarData.ambiguity_linear_bound',
    'TuranUniversality.StructuralThree.ScalarData.cappedScore_le_refined',
    'TuranUniversality.StructuralThree.AmbiguityHomogeneity.elementary_scale',
    'TuranUniversality.StructuralThree.AmbiguityHomogeneity.rootMass_scale',
    'TuranUniversality.StructuralThree.AmbiguityHomogeneity.typeMass_scale',
    'TuranUniversality.StructuralThree.AmbiguityHomogeneity.rootVariance_scale',
    'TuranUniversality.StructuralThree.AmbiguityHomogeneity.moduleCorrection_scale',
    'TuranUniversality.StructuralThree.AmbiguityHomogeneity.codeCoefficient_scale',
    'TuranUniversality.StructuralThree.AmbiguityHomogeneity.ambiguityCap_scale',
    'TuranUniversality.StructuralThree.AmbiguityHomogeneity.moduleWeight_scale',
    'TuranUniversality.StructuralThree.AmbiguityHomogeneity.correction_scale',
    'TuranUniversality.StructuralThree.AmbiguityHomogeneity.phi_scale',
    'TuranUniversality.StructuralThree.AmbiguityHomogeneity.cappedPhi_scale',
    'TuranUniversality.StructuralThree.ScalarData.cappedAmbiguousScore',
    'TuranUniversality.StructuralThree.ScalarData.cappedAmbiguousScore_zero',
    'TuranUniversality.StructuralThree.ScalarData.cappedAmbiguousScore_le_cappedScore',
    'TuranUniversality.StructuralThree.ScalarData.ambiguity_direction_margin',
    'TuranUniversality.StructuralThree.ScalarData.ambiguityGap',
    'TuranUniversality.StructuralThree.ScalarData.ambiguityPenalty',
    'TuranUniversality.StructuralThree.ScalarData.ambiguous_marginal_le',
    'TuranUniversality.StructuralThree.ScalarData.ambiguity_lt_one_of_high_score',
    'TuranUniversality.StructuralThree.ScalarData.ambiguity_path_slope_le',
    'TuranUniversality.StructuralThree.ScalarData.capped_ambiguity_deletion',
    'TuranUniversality.StructuralThree.AmbiguityThresholds',
    'TuranUniversality.StructuralThree.AmbiguityThresholds.roots_pos',
    'TuranUniversality.StructuralThree.AmbiguityThresholds.kinds_le_roots',
    'TuranUniversality.StructuralThree.AmbiguityThresholds.kinds_ge_twelve',
    'TuranUniversality.StructuralThree.AmbiguityThresholds.budget_nonneg',
    'TuranUniversality.StructuralThree.AmbiguityThresholds.score_lower',
    'TuranUniversality.StructuralThree.AmbiguityThresholds.error_components',
    'TuranUniversality.StructuralThree.AmbiguousModel.edgePolynomial_eq_macroMaximum_iff',
    'TuranUniversality.StructuralThree.AmbiguousModel.positive_aggregate_and_balanced_of_eq_macroMaximum',
    'TuranUniversality.StructuralThree.AmbiguousInnerSupport.support',
    'TuranUniversality.StructuralThree.AmbiguousInnerSupport.mem_support_iff',
    'TuranUniversality.StructuralThree.AmbiguousInnerSupport.inr_mem_support',
    'TuranUniversality.StructuralThree.AmbiguousInnerSupport.inl_not_mem_support',
    'TuranUniversality.StructuralThree.AmbiguousInnerSupport.innerMass_support',
    'TuranUniversality.StructuralThree.AmbiguousInnerSupport.weights_nonneg_on_support',
    'TuranUniversality.StructuralThree.AmbiguousInnerSupport.edgePolynomial_factor',
    'TuranUniversality.StructuralThree.AmbiguousInnerSupport.innerCoefficient_le',
    'TuranUniversality.StructuralThree.AmbiguousInnerSupport.edgePolynomial_le',
    'TuranUniversality.StructuralThree.AmbiguousInnerSupport.edgePolynomial_eq_zero_of_mass_zero',
    'TuranUniversality.StructuralThree.AmbiguityRigidityThresholds',
    'TuranUniversality.StructuralThree.ScalarData.ambiguityGap_pos',
    'TuranUniversality.StructuralThree.ScalarData.ambiguityPenalty_pos',
    'TuranUniversality.StructuralThree.ScalarData.cappedAmbiguousScore_near_deficit',
    'TuranUniversality.StructuralThree.ScalarData.cappedAmbiguousScore_deficit',
    'TuranUniversality.StructuralThree.ScalarData.cappedAmbiguousScore_le_macroMaximum',
    'TuranUniversality.StructuralThree.ScalarData.ambiguity_mass_le_deficit',
    'TuranUniversality.StructuralThree.ScalarData.cappedAmbiguousScore_eq_macroMaximum_iff',
    'TuranUniversality.StructuralThree.ScalarData.cappedAmbiguousScore_eq_iff_maximumWeights',
    'TuranUniversality.StructuralThree.AmbiguousModel.rootLink',
    'TuranUniversality.StructuralThree.AmbiguousModel.rootLink_uniform',
    'TuranUniversality.StructuralThree.AmbiguousModel.links',
    'TuranUniversality.StructuralThree.AmbiguousModel.model',
    'TuranUniversality.StructuralThree.AmbiguousModel.commonCodePairs_disjoint_iff',
    'TuranUniversality.StructuralThree.AmbiguousModel.candidates_inr',
    'TuranUniversality.StructuralThree.AmbiguousModel.ambiguous_inr',
    'TuranUniversality.StructuralThree.AmbiguousModel.sum_rootLink_weight',
    'TuranUniversality.StructuralThree.AmbiguousModel.sum_dataLink_weight',
    'TuranUniversality.StructuralThree.AmbiguousModel.edgePolynomial',
    'TuranUniversality.StructuralThree.AmbiguousModel.edgePolynomial_expanded',
    'TuranUniversality.StructuralThree.AmbiguousModel.totalDefect',
    'TuranUniversality.StructuralThree.AmbiguousModel.totalDefect_nonneg',
    'TuranUniversality.StructuralThree.AmbiguousModel.edgePolynomial_budget',
    'TuranUniversality.StructuralThree.AmbiguousModel.edges_subset',
    'TuranUniversality.StructuralThree.AmbiguousModel.edgePolynomial_le',
    'TuranUniversality.StructuralThree.AmbiguousPairs.liftDeclared',
    'TuranUniversality.StructuralThree.AmbiguousPairs.mixedPairs',
    'TuranUniversality.StructuralThree.AmbiguousPairs.link',
    'TuranUniversality.StructuralThree.AmbiguousPairs.liftDeclared_uniform',
    'TuranUniversality.StructuralThree.AmbiguousPairs.mem_lift_all_iff',
    'TuranUniversality.StructuralThree.AmbiguousPairs.mem_mixedPairs_iff',
    'TuranUniversality.StructuralThree.AmbiguousPairs.mixedPairs_uniform',
    'TuranUniversality.StructuralThree.AmbiguousPairs.liftDeclared_subset_all',
    'TuranUniversality.StructuralThree.AmbiguousPairs.all_declared_subset_pairs',
    'TuranUniversality.StructuralThree.AmbiguousPairs.liftDeclared_disjoint_mixed',
    'TuranUniversality.StructuralThree.AmbiguousPairs.link_uniform',
    'TuranUniversality.StructuralThree.AmbiguousPairs.liftDeclared_weight',
    'TuranUniversality.StructuralThree.AmbiguousPairs.mixedPairs_weight',
    'TuranUniversality.StructuralThree.AmbiguousPairs.mixedPairs_weight_le',
    'TuranUniversality.StructuralThree.AmbiguousPairs.link_weight',
    'TuranUniversality.StructuralThree.AmbiguousInnerSupport.edgePolynomial_scale',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.ambiguousCoefficientA',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.ambiguousCoefficientU',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.score_eq_cubic_of_ambiguous',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.ambiguousCoefficientA_le',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.ambiguousCoefficientU_le',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.hasDerivAt_score_of_ambiguous',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.subgraphSlope_completion_of_ambiguous',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.subgraphMarginal_completion_of_ambiguous',
    'TuranUniversality.StructuralThree.AmbiguousModel.edgePolynomial_add_fullDefect_le_cappedAmbiguousScore',
    'TuranUniversality.StructuralThree.AmbiguousModel.edgePolynomial_add_defect_penalty_le_macroMaximum',
    'TuranUniversality.StructuralThree.AmbiguousModel.edgePolynomial_le_macroMaximum',
    'TuranUniversality.StructuralThree.AmbiguousModel.rigidity_of_eq_macroMaximum',
    'TuranUniversality.StructuralThree.AmbiguousModel.edges_agree_on_positive_support_of_eq',
    'TuranUniversality.StructuralThree.AmbiguousModel.heavy_missing_count_le_gap',
    'TuranUniversality.StructuralThree.AmbiguousModel.edgePolynomial_eq_ambiguousPhi',
    'TuranUniversality.StructuralThree.AmbiguousModel.saturationLoss',
    'TuranUniversality.StructuralThree.AmbiguousModel.saturationLoss_nonneg',
    'TuranUniversality.StructuralThree.AmbiguousModel.fullDefect',
    'TuranUniversality.StructuralThree.AmbiguousModel.fullDefect_nonneg',
    'TuranUniversality.StructuralThree.AmbiguousModel.edgePolynomial_eq_sub_fullDefect',
    'TuranUniversality.StructuralThree.AmbiguousModel.inner_reward_sum_bound',
    'TuranUniversality.StructuralThree.AmbiguousModel.edgePolynomial_le_cappedScore',
    'TuranUniversality.StructuralThree.AmbiguousModel.edgePolynomial_le_cappedScore_of_sublinks',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.subgraphScore_le_cappedScore_of_ambiguous',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.subgraphMarginal_le_of_ambiguous',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.either_subgraphScore_le_cappedScore',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.either_subgraphMarginal_le',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.either_subgraph_slope_le',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.either_subgraph_lt_one_of_high_score',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.either_subgraph_ambiguity_deletion',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.either_subgraph_ambiguity_deficit',
    'TuranUniversality.StructuralThree.ScalarData.cappedScore_le_coarse',
    'TuranUniversality.StructuralThree.ScalarData.dataMass_sq_le_of_cappedScore',
    'TuranUniversality.StructuralThree.localizationError',
    'TuranUniversality.StructuralThree.localizationError_nonneg',
    'TuranUniversality.StructuralThree.ScalarData.fine_localization_of_cappedScore',
    'TuranUniversality.StructuralThree.ScalarData.localizationRadius',
    'TuranUniversality.StructuralThree.ScalarData.localizationBudget',
    'TuranUniversality.StructuralThree.ScalarData.coeffA_le_of_near_reference',
    'TuranUniversality.StructuralThree.ScalarData.fine_localization_near_reference',
    'TuranUniversality.StructuralThree.HasPositiveInnerEdge.of_edge_subset',
    'TuranUniversality.StructuralThree.PositiveMixedLegal.of_inner_subgraph',
    'TuranUniversality.StructuralThree.PositiveMixedLegal.clean',
    'TuranUniversality.StructuralThree.PositiveMixedLegal.cleaned_clone',
    'TuranUniversality.StructuralThree.CleanedEndpointCodes.candidates_after_cloning',
    'TuranUniversality.StructuralThree.CleanedEndpointCodes.endpoint_code_preserved',
    'TuranUniversality.StructuralThree.CleanedEndpointCodes.cleaned_endpoints_shadow_independent',
    'TuranUniversality.StructuralThree.CleanedProtectedReduction.exists_positive_endpoint_certificate',
    'TuranUniversality.StructuralThree.CoarseEnvelope.pairLink_bound',
    'TuranUniversality.StructuralThree.CoarseEnvelope.code_sum_bound',
    'TuranUniversality.StructuralThree.CoarseEnvelope.one_root_sum_bound',
    'TuranUniversality.StructuralThree.CoarseEnvelope.typedModel_bound',
    'TuranUniversality.StructuralThree.CoarseEnvelope.cubic_expansion',
    'TuranUniversality.StructuralThree.CoarseEnvelope.expanded_le_relaxed',
    'TuranUniversality.StructuralThree.CoarseEnvelope.typedModel_expanded_bound',
    'TuranUniversality.StructuralThree.CoarseEnvelope.typedModel_relaxed_bound',
    'TuranUniversality.StructuralThree.CoarseEnvelope.typedModel_dataMass_sq_le',
    'TuranUniversality.StructuralThree.CoarseEnvelope.typedModel_dataMass_le_sqrt',
    'TuranUniversality.StructuralThree.CodeCandidates.candidates',
    'TuranUniversality.StructuralThree.CodeCandidates.mem_candidates',
    'TuranUniversality.StructuralThree.CodeCandidates.candidates_empty',
    'TuranUniversality.StructuralThree.CodeCandidates.candidates_antitone',
    'TuranUniversality.StructuralThree.CodeCandidates.not_mem_candidates_iff',
    'TuranUniversality.StructuralThree.CodeCandidates.completion',
    'TuranUniversality.StructuralThree.CodeCandidates.mem_completion',
    'TuranUniversality.StructuralThree.CodeCandidates.completion_subset',
    'TuranUniversality.StructuralThree.CodeCandidates.subset_completion',
    'TuranUniversality.StructuralThree.CodeCandidates.candidates_completion',
    'TuranUniversality.StructuralThree.CodeCandidates.completion_idempotent',
    'TuranUniversality.StructuralThree.CodeCandidates.completion_of_singleton',
    'TuranUniversality.StructuralThree.CodeCandidates.completion_of_no_candidates',
    'TuranUniversality.StructuralThree.CodeCandidates.exists_certificate',
    'TuranUniversality.StructuralThree.CodeCandidates.exists_declaration_certificate',
    'TuranUniversality.StructuralThree.CodeCandidates.exists_illegal_certificate',
    'TuranUniversality.StructuralThree.CodeCandidates.certificates',
    'TuranUniversality.StructuralThree.CodeCandidates.mem_certificates',
    'TuranUniversality.StructuralThree.CodeCandidates.certificates_nonempty',
    'TuranUniversality.StructuralThree.CodeCandidates.candidates_subset_of_certificate',
    'TuranUniversality.StructuralThree.CodeCandidates.declaration_persists',
    'TuranUniversality.StructuralThree.CodeCandidates.illegality_persists',
    'TuranUniversality.StructuralThree.CodeCandidates.matchingCode',
    'TuranUniversality.StructuralThree.CodeCandidates.matchingCode_subset',
    'TuranUniversality.StructuralThree.CodeCandidates.rootLink_subset_pairs',
    'TuranUniversality.StructuralThree.CodeCandidates.matching_candidates_eq',
    'TuranUniversality.StructuralThree.CodeCandidates.present_exclusion_iff',
    'TuranUniversality.StructuralThree.CodeCandidates.matching_declaration_certificate',
    'TuranUniversality.StructuralThree.CodeCandidates.matching_illegal_certificate',
    'TuranUniversality.StructuralThree.CodeCandidates.completedModel',
    'TuranUniversality.StructuralThree.CodeCandidates.completedModel_rootLink',
    'TuranUniversality.StructuralThree.CodeCandidates.completedModel_candidates',
    'TuranUniversality.StructuralThree.CodeCandidates.completedModel_rootTriples',
    'TuranUniversality.StructuralThree.CodeCandidates.completedModel_dataLink',
    'TuranUniversality.StructuralThree.CodeCandidates.completedModel_dataTriples',
    'TuranUniversality.StructuralThree.CodeCandidates.edges_subset_completedModel',
    'TuranUniversality.StructuralThree.ModuleData.correction_le_half_sum_sq',
    'TuranUniversality.StructuralThree.ModuleData.abs_correction_le_half_typeMass_sq',
    'TuranUniversality.StructuralThree.ModuleData.abs_correction_le_typeMass_sq',
    'TuranUniversality.StructuralThree.rootVariance_univ_nonneg',
    'TuranUniversality.StructuralThree.root_coordinate_sq_deviation_le',
    'TuranUniversality.StructuralThree.root_coordinate_abs_deviation_le_sqrt',
    'TuranUniversality.StructuralThree.root_coordinate_le_mean_add_sqrt',
    'TuranUniversality.StructuralThree.ScalarData.moduleWeight_nonneg',
    'TuranUniversality.StructuralThree.ScalarData.sum_moduleWeight_le_rootMass',
    'TuranUniversality.StructuralThree.ScalarData.moduleWeight_le_mean_add_sqrt',
    'TuranUniversality.StructuralThree.ScalarData.correction_le_rootMass_half_sum_sq',
    'TuranUniversality.StructuralThree.ScalarData.type_main_add_correction_le',
    'TuranUniversality.StructuralThree.ScalarData.abs_correction_le_sum_moduleWeight',
    'TuranUniversality.StructuralThree.ScalarData.abs_correction_le',
    'TuranUniversality.StructuralThree.ScalarData.abs_correction_le_of_rootMass_le_one',
    'TuranUniversality.StructuralThree.young_sqrt_variance',
    'TuranUniversality.StructuralThree.ScalarData.abs_correction_le_young',
    'TuranUniversality.StructuralThree.ModuleData.polarization',
    'TuranUniversality.StructuralThree.ModuleData.correction_add_mul',
    'TuranUniversality.StructuralThree.ModuleData.abs_correction_le_sum_sq',
    'TuranUniversality.StructuralThree.ModuleData.abs_polarization_le',
    'TuranUniversality.StructuralThree.ScalarData.moduleWeight_add_mul',
    'TuranUniversality.StructuralThree.ScalarData.correctionSecondVariation',
    'TuranUniversality.StructuralThree.ScalarData.correction_symmetric_difference',
    'TuranUniversality.StructuralThree.ScalarData.correction_midpoint_identity',
    'TuranUniversality.StructuralThree.ScalarData.moduleWeight_le_of_le',
    'TuranUniversality.StructuralThree.ScalarData.moduleWeight_mul_sum_abs_le',
    'TuranUniversality.StructuralThree.ScalarData.abs_correctionSecondVariation_le',
    'TuranUniversality.StructuralThree.ScalarData.correctionSecondVariation_le',
    'TuranUniversality.StructuralThree.CurvatureArithmetic.base_bound',
    'TuranUniversality.StructuralThree.CurvatureArithmetic.correction_bound',
    'TuranUniversality.StructuralThree.CurvatureArithmetic.combined_bound',
    'TuranUniversality.StructuralThree.CurvatureFiniteSums.sum_sq_le_card_mul_sum_sq',
    'TuranUniversality.StructuralThree.CurvatureFiniteSums.weighted_sum_sq_le',
    'TuranUniversality.StructuralThree.CurvatureFiniteSums.abs_root_cross_le',
    'TuranUniversality.StructuralThree.CurvatureFiniteSums.abs_type_cross_le',
    'TuranUniversality.StructuralThree.DeclaredInnerSupport.vertices',
    'TuranUniversality.StructuralThree.DeclaredInnerSupport.Supported',
    'TuranUniversality.StructuralThree.DeclaredInnerSupport.edgePolynomial_eq',
    'TuranUniversality.StructuralThree.DeclaredInnerSupport.edgePolynomial_scale',
    'TuranUniversality.StructuralThree.DeclaredInnerSupport.innerMass_eq',
    'TuranUniversality.StructuralThree.DeclaredInnerSupport.edgePolynomial_le_reward',
    'TuranUniversality.StructuralThree.DecodedGuardedPatterns.Atom',
    'TuranUniversality.StructuralThree.DecodedGuardedPatterns.Pattern',
    'TuranUniversality.StructuralThree.DecodedGuardedPatterns.Relation',
    'TuranUniversality.StructuralThree.DecodedGuardedPatterns.Holds',
    'TuranUniversality.StructuralThree.DecodedGuardedPatterns.CoreGuarded',
    'TuranUniversality.StructuralThree.DecodedGuardedPatterns.Occurs',
    'TuranUniversality.StructuralThree.DecodedGuardedPatterns.Free',
    'TuranUniversality.StructuralThree.DecodedGuardedPatterns.CoreGuarded.injective',
    'TuranUniversality.StructuralThree.DecodedGuardedPatterns.CoreGuarded.at_most_one',
    'TuranUniversality.StructuralThree.DecodedGuardedPatterns.holds_congr',
    'TuranUniversality.StructuralThree.DecodedGuardedPatterns.occurs_congr',
    'TuranUniversality.StructuralThree.DecodedGuardedPatterns.free_congr',
    'TuranUniversality.StructuralThree.DecodedGuardedPatterns.redirect',
    'TuranUniversality.StructuralThree.DecodedGuardedPatterns.candidates_clone',
    'TuranUniversality.StructuralThree.DecodedGuardedPatterns.relation_clone_to_original',
    'TuranUniversality.StructuralThree.DecodedGuardedPatterns.shadow_clone_to_original',
    'TuranUniversality.StructuralThree.DecodedGuardedPatterns.core_clone_to_original',
    'TuranUniversality.StructuralThree.DecodedGuardedPatterns.endpoint_redirect',
    'TuranUniversality.StructuralThree.DecodedGuardedPatterns.occurs_clone_to_original',
    'TuranUniversality.StructuralThree.DecodedGuardedPatterns.free_clone',
    'TuranUniversality.StructuralThree.DecodedGuardedReduction.clone',
    'TuranUniversality.StructuralThree.DecodedGuardedReduction.free_of_fixed_or_clone',
    'TuranUniversality.StructuralThree.DecodedGuardedReduction.certificate_terminals',
    'TuranUniversality.StructuralThree.DecodedGuardedReduction.exists_reduction_all_masses',
    'TuranUniversality.StructuralThree.DecodedGuardedReduction.score_le_of_reduced_bound',
    'TuranUniversality.StructuralThree.DecodedMatchingRules.matchingForkAtoms',
    'TuranUniversality.StructuralThree.DecodedMatchingRules.matchingFork',
    'TuranUniversality.StructuralThree.DecodedMatchingRules.singleAnchorAtoms',
    'TuranUniversality.StructuralThree.DecodedMatchingRules.singleAnchor',
    'TuranUniversality.StructuralThree.DecodedMatchingRules.matchingFork_atoms_iff',
    'TuranUniversality.StructuralThree.DecodedMatchingRules.singleAnchor_atoms_iff',
    'TuranUniversality.StructuralThree.DecodedMatchingRules.ForkConfiguration',
    'TuranUniversality.StructuralThree.DecodedMatchingRules.AnchorConfiguration',
    'TuranUniversality.StructuralThree.DecodedMatchingRules.occurs_matchingFork_iff',
    'TuranUniversality.StructuralThree.DecodedMatchingRules.occurs_singleAnchor_iff',
    'TuranUniversality.StructuralThree.DecodedMatchingRules.no_matchingFork_of_free',
    'TuranUniversality.StructuralThree.DecodedMatchingRules.no_singleAnchor_of_free',
    'TuranUniversality.StructuralThree.DecodedMatchingRules.relation_shadow',
    'TuranUniversality.StructuralThree.DecodedMatchingRules.relation_symm',
    'TuranUniversality.StructuralThree.DecodedMatchingRules.coreGuarded_three',
    'TuranUniversality.StructuralThree.DecodedMatchingRules.matching_right_unique',
    'TuranUniversality.StructuralThree.DecodedMatchingRules.matching_left_unique',
    'TuranUniversality.StructuralThree.DecodedMatchingRules.declared_ne',
    'TuranUniversality.StructuralThree.DecodedMatchingRules.anchor_pair_unique',
    'TuranUniversality.StructuralThree.DecodedModelNormalization.IsModel',
    'TuranUniversality.StructuralThree.DecodedModelNormalization.of_conditions',
    'TuranUniversality.StructuralThree.DecodedModelNormalization.IsModel.innerPart_homFree',
    'TuranUniversality.StructuralThree.DecodedModelNormalization.IsModel.no_illegal_certificates',
    'TuranUniversality.StructuralThree.DecodedModelNormalization.IsModel.declared_iff_certificate',
    'TuranUniversality.StructuralThree.DecodedModelNormalization.IsModel.clone',
    'TuranUniversality.StructuralThree.DecodedModelNormalization.IsModel.of_fixed_or_clone',
    'TuranUniversality.StructuralThree.DecodedModelNormalization.IsModel.normalize',
    'TuranUniversality.StructuralThree.DecodedModelNormalization.reduced_normalize',
    'TuranUniversality.StructuralThree.DecodedModelNormalization.exists_normalized_reduction',
    'TuranUniversality.StructuralThree.DecodedModelNormalization.score_le_of_normalized_reduced_bound',
    'TuranUniversality.StructuralThree.DecodedPatternOperations.relation_codeCompletion',
    'TuranUniversality.StructuralThree.DecodedPatternOperations.occurs_codeCompletion',
    'TuranUniversality.StructuralThree.DecodedPatternOperations.free_codeCompletion',
    'TuranUniversality.StructuralThree.DecodedPatternOperations.relation_blockUnion',
    'TuranUniversality.StructuralThree.DecodedPatternOperations.occurs_blockUnion',
    'TuranUniversality.StructuralThree.DecodedPatternOperations.free_blockUnion',
    'TuranUniversality.StructuralThree.DecodedPatternOperations.codeCompletion_blockUnion_commute',
    'TuranUniversality.StructuralThree.DecodedPatternOperations.normalize',
    'TuranUniversality.StructuralThree.DecodedPatternOperations.normalize_code_fixed',
    'TuranUniversality.StructuralThree.DecodedPatternOperations.normalize_block_fixed',
    'TuranUniversality.StructuralThree.DecodedPatternOperations.normalize_idempotent',
    'TuranUniversality.StructuralThree.DecodedPatternOperations.candidates_normalize',
    'TuranUniversality.StructuralThree.DecodedPatternOperations.compatible_normalize',
    'TuranUniversality.StructuralThree.DecodedPatternOperations.relation_normalize',
    'TuranUniversality.StructuralThree.DecodedPatternOperations.shadow_normalize',
    'TuranUniversality.StructuralThree.DecodedPatternOperations.free_normalize',
    'TuranUniversality.StructuralThree.DecodedPatternOperations.isOuter_normalize',
    'TuranUniversality.StructuralThree.DecodedPatternOperations.edges_subset_normalize',
    'TuranUniversality.StructuralThree.DecodedPatternOperations.union_edges_subset_normalize',
    'TuranUniversality.StructuralThree.DecodedPatternOperations.union_score_normalize',
    'TuranUniversality.StructuralThree.DecodedRootChoices.isRelation',
    'TuranUniversality.StructuralThree.DecodedRootChoices.guardPairs',
    'TuranUniversality.StructuralThree.DecodedRootChoices.mem_guardPairs',
    'TuranUniversality.StructuralThree.DecodedRootChoices.relationAtoms',
    'TuranUniversality.StructuralThree.DecodedRootChoices.mem_relationAtoms',
    'TuranUniversality.StructuralThree.DecodedRootChoices.Occurrence',
    'TuranUniversality.StructuralThree.DecodedRootChoices.AtomRootWitness',
    'TuranUniversality.StructuralThree.DecodedRootChoices.exists_atomRootWitness_iff',
    'TuranUniversality.StructuralThree.DecodedRootChoices.WitnessAt',
    'TuranUniversality.StructuralThree.DecodedRootChoices.Realizes',
    'TuranUniversality.StructuralThree.DecodedRootChoices.occurs_iff_rootChoices',
    'TuranUniversality.StructuralThree.DecodedRootChoices.choices',
    'TuranUniversality.StructuralThree.DecodedRootChoices.mem_choices',
    'TuranUniversality.StructuralThree.DecodedRootChoices.occurs_iff_choice_mem',
    'TuranUniversality.StructuralThree.DecodedRootChoices.choices_card',
    'TuranUniversality.StructuralThree.DecodedRootChoices.occurrence_card_le',
    'TuranUniversality.StructuralThree.DecodedRootChoices.choices_card_le',
    'TuranUniversality.StructuralThree.DecodedRootChoices.choices_card_of_no_occurrences',
    'TuranUniversality.StructuralThree.DecoratedMerge.score',
    'TuranUniversality.StructuralThree.DecoratedMerge.gain',
    'TuranUniversality.StructuralThree.DecoratedMerge.gain_nonneg',
    'TuranUniversality.StructuralThree.DecoratedMerge.expected_inner',
    'TuranUniversality.StructuralThree.DecoratedMerge.expected_score',
    'TuranUniversality.StructuralThree.DecoratedMerge.score_le_expected_score',
    'TuranUniversality.StructuralThree.DecoratedMerge.step',
    'TuranUniversality.StructuralThree.DecoratedMerge.step_expect_coordinate',
    'TuranUniversality.StructuralThree.DecoratedMerge.step_expect_outer',
    'TuranUniversality.StructuralThree.DecoratedMerge.step_expect_score',
    'TuranUniversality.StructuralThree.DeletionBarrier.path_ge_terminal_of_high_deriv_neg',
    'TuranUniversality.StructuralThree.DeletionBarrier.linear_gain_le_log_gain',
    'TuranUniversality.StructuralThree.DeletionBarrier.deletion_barrier',
    'TuranUniversality.StructuralThree.DeletionBarrier.deletion_barrier_of_hasDerivAt',
    'TuranUniversality.RGraph.missingEdgeWeight',
    'TuranUniversality.RGraph.missingEdgeWeight_eq_sum',
    'TuranUniversality.RGraph.missingEdgeWeight_eq_sub',
    'TuranUniversality.RGraph.edgePolynomial_eq_add_missingEdgeWeight',
    'TuranUniversality.RGraph.edgePolynomial_eq_sub_missingEdgeWeight',
    'TuranUniversality.RGraph.missingEdgeWeight_nonneg_on_edges',
    'TuranUniversality.RGraph.missingEdgeWeight_nonneg',
    'TuranUniversality.RGraph.edgePolynomial_le_of_subset_on_edges',
    'TuranUniversality.RGraph.missingEdgeWeight_mono_left',
    'TuranUniversality.RGraph.missingEdgeWeight_antitone_right',
    'TuranUniversality.RGraph.missingEdgeWeight_pos',
    'TuranUniversality.RGraph.missingEdgeWeight_eq_zero_iff',
    'TuranUniversality.RGraph.edges_eq_of_edgePolynomial_eq',
    'TuranUniversality.RGraph.eq_of_edgePolynomial_eq',
    'TuranUniversality.StructuralThree.EndpointPatternLegality.HasInnerEdge',
    'TuranUniversality.StructuralThree.EndpointPatternLegality.hasInnerEdge_iff_mem_endpoints',
    'TuranUniversality.StructuralThree.EndpointPatternLegality.EndpointWitness',
    'TuranUniversality.StructuralThree.EndpointPatternLegality.EndpointFree',
    'TuranUniversality.StructuralThree.EndpointPatternLegality.MarkedFree',
    'TuranUniversality.StructuralThree.EndpointPatternLegality.MixedLegal',
    'TuranUniversality.StructuralThree.EndpointPatternLegality.HasInnerEdge.of_edge_subset',
    'TuranUniversality.StructuralThree.EndpointPatternLegality.MixedLegal.of_inner_subgraph',
    'TuranUniversality.StructuralThree.EndpointPatternLegality.EndpointFree.positive',
    'TuranUniversality.StructuralThree.EndpointPatternLegality.MixedLegal.positive',
    'TuranUniversality.StructuralThree.EndpointPatternLegality.EndpointFree.clone',
    'TuranUniversality.StructuralThree.EndpointPatternLegality.MixedLegal.clone',
    'TuranUniversality.StructuralThree.EndpointPatternLegality.MixedLegal.clone_of_mem_endpoints',
    'TuranUniversality.StructuralThree.EndpointProtectedReduction.certificate_terminals',
    'TuranUniversality.StructuralThree.EndpointProtectedReduction.exists_reduction',
    'TuranUniversality.StructuralThree.EndpointProtectedReduction.score_le_of_reduced_bound',
    'TuranUniversality.StructuralThree.EndpointProtectedReduction.exists_reduction_all_masses',
    'TuranUniversality.StructuralThree.EndpointUnmarkedReduction.zero_on_of_mass_zero',
    'TuranUniversality.StructuralThree.EndpointUnmarkedReduction.inner_score_zero',
    'TuranUniversality.StructuralThree.EndpointUnmarkedReduction.certificate_zero_endpoints',
    'TuranUniversality.StructuralThree.EndpointUnmarkedReduction.certificate_expected_actual_score',
    'TuranUniversality.StructuralThree.EndpointUnmarkedReduction.exists_reduction',
    'TuranUniversality.StructuralThree.ScalarData.phi_le_cappedScore_zero',
    'TuranUniversality.StructuralThree.ScalarData.fine_localization_near_maximum',
    'TuranUniversality.StructuralThree.ScalarData.pointwise_strict_margins_near_maximum',
    'TuranUniversality.StructuralThree.ScalarData.maximizer_strict_margins',
    'TuranUniversality.StructuralThree.ScalarData.maximizer_positive',
    'TuranUniversality.StructuralThree.ScalarData.exists_positive_blockConstant_maximizer',
    'TuranUniversality.StructuralThree.RandomClone.endpointLaw',
    'TuranUniversality.StructuralThree.RandomClone.endpointLaw_all',
    'TuranUniversality.StructuralThree.RandomClone.endpointLaw_expect',
    'TuranUniversality.StructuralThree.RandomClone.endpointLaw_all_of',
    'TuranUniversality.StructuralThree.RandomClone.endpointLaw_expected_coordinate',
    'TuranUniversality.StructuralThree.RandomClone.endpointLaw_expected_category',
    'TuranUniversality.StructuralThree.RandomClone.endpointLaw_expected_outer',
    'TuranUniversality.StructuralThree.RandomClone.endpointLaw_all_active_mass',
    'TuranUniversality.StructuralThree.RandomClone.endpointLaw_expected_decorated_score',
    'TuranUniversality.StructuralThree.RandomClone.poolingLaw',
    'TuranUniversality.StructuralThree.RandomClone.poolingLaw_all_of',
    'TuranUniversality.StructuralThree.RandomClone.poolingLaw_all_outside',
    'TuranUniversality.StructuralThree.RandomClone.poolingLaw_all_singleton',
    'TuranUniversality.StructuralThree.RandomClone.poolingLaw_all_mass',
    'TuranUniversality.StructuralThree.RandomClone.poolingLaw_all_probability',
    'TuranUniversality.StructuralThree.RandomClone.poolingLaw_expected_coordinate',
    'TuranUniversality.StructuralThree.RandomClone.poolingLaw_expected_category',
    'TuranUniversality.StructuralThree.RandomClone.poolingLaw_expected_outer',
    'TuranUniversality.StructuralThree.RandomClone.poolingLaw_expected_total_score',
    'TuranUniversality.StructuralThree.FiniteDecoratedReduction.support',
    'TuranUniversality.StructuralThree.FiniteDecoratedReduction.mem_support',
    'TuranUniversality.StructuralThree.FiniteDecoratedReduction.support_weights',
    'TuranUniversality.StructuralThree.FiniteDecoratedReduction.support_card_weights',
    'TuranUniversality.StructuralThree.FiniteDecoratedReduction.support_card_lt',
    'TuranUniversality.StructuralThree.FiniteDecoratedReduction.Reduced',
    'TuranUniversality.StructuralThree.FiniteDecoratedReduction.exists_uncovered_of_not_reduced',
    'TuranUniversality.StructuralThree.FiniteDecoratedReduction.Certificate',
    'TuranUniversality.StructuralThree.FiniteDecoratedReduction.exists_certificate',
    'TuranUniversality.StructuralThree.FiniteDecoratedReduction.Certificate.mean_category',
    'TuranUniversality.StructuralThree.FiniteDecoratedReduction.Certificate.mean_linear_statistic',
    'TuranUniversality.StructuralThree.FiniteDecoratedReduction.Certificate.zero_stays_zero',
    'TuranUniversality.StructuralThree.FiniteDecoratedReduction.Certificate.exists_reduced_ge',
    'TuranUniversality.StructuralThree.FiniteLaw.attach',
    'TuranUniversality.StructuralThree.FiniteLaw.attach_pure',
    'TuranUniversality.StructuralThree.FiniteLaw.attach_mix',
    'TuranUniversality.StructuralThree.FiniteLaw.expect_attach',
    'TuranUniversality.StructuralThree.FiniteLaw.all_attach',
    'TuranUniversality.StructuralThree.FiniteLaw.all_attach_val',
    'TuranUniversality.StructuralThree.FiniteLaw.depth_attach',
    'TuranUniversality.StructuralThree.FiniteLaw.exists_of_finset',
    'TuranUniversality.StructuralThree.FiniteLaw.exists_of_weights',
    'TuranUniversality.StructuralThree.FiniteLaw.ofWeights',
    'TuranUniversality.StructuralThree.FiniteLaw.ofWeights_all_pos',
    'TuranUniversality.StructuralThree.FiniteLaw.ofWeights_expect',
    'TuranUniversality.StructuralThree.FiniteLaw.expect_deficit',
    'TuranUniversality.StructuralThree.FiniteLaw.linear_deficit',
    'TuranUniversality.StructuralThree.FiniteLaw.mass_le_deficit',
    'TuranUniversality.StructuralThree.FiniteLaw.badMass',
    'TuranUniversality.StructuralThree.FiniteLaw.badMass_nonneg',
    'TuranUniversality.StructuralThree.FiniteLaw.badMass_le_one',
    'TuranUniversality.StructuralThree.FiniteLaw.badMass_mul_le_deficit',
    'TuranUniversality.StructuralThree.FiniteLaw.badMass_le_deficit',
    'TuranUniversality.StructuralThree.FiniteLaw.category_expect_bounds',
    'TuranUniversality.StructuralThree.FiniteLaw.category_expect_bounds_of_deficit',
    'TuranUniversality.StructuralThree.FiniteLaw.deterministic_bounds_of_high_score',
    'TuranUniversality.StructuralThree.FiniteLaw.cube_expect_le',
    'TuranUniversality.StructuralThree.FiniteLaw.square_expect_le',
    'TuranUniversality.StructuralThree.FiniteLaw.cubic_deficit',
    'TuranUniversality.StructuralThree.FiniteLaw',
    'TuranUniversality.StructuralThree.FiniteLaw.expect',
    'TuranUniversality.StructuralThree.FiniteLaw.All',
    'TuranUniversality.StructuralThree.FiniteLaw.expect_pure',
    'TuranUniversality.StructuralThree.FiniteLaw.expect_mix',
    'TuranUniversality.StructuralThree.FiniteLaw.all_pure',
    'TuranUniversality.StructuralThree.FiniteLaw.all_mix',
    'TuranUniversality.StructuralThree.FiniteLaw.all_of_forall',
    'TuranUniversality.StructuralThree.FiniteLaw.All.imp',
    'TuranUniversality.StructuralThree.FiniteLaw.all_and',
    'TuranUniversality.StructuralThree.FiniteLaw.All.and',
    'TuranUniversality.StructuralThree.FiniteLaw.all_forall',
    'TuranUniversality.StructuralThree.FiniteLaw.Leaf',
    'TuranUniversality.StructuralThree.FiniteLaw.all_iff_forall_leaf',
    'TuranUniversality.StructuralThree.FiniteLaw.All.of_leaf',
    'TuranUniversality.StructuralThree.FiniteLaw.exists_leaf',
    'TuranUniversality.StructuralThree.FiniteLaw.depth',
    'TuranUniversality.StructuralThree.FiniteLaw.depth_pure',
    'TuranUniversality.StructuralThree.FiniteLaw.depth_mix',
    'TuranUniversality.StructuralThree.FiniteLaw.expect_const',
    'TuranUniversality.StructuralThree.FiniteLaw.expect_add',
    'TuranUniversality.StructuralThree.FiniteLaw.expect_sub',
    'TuranUniversality.StructuralThree.FiniteLaw.expect_smul',
    'TuranUniversality.StructuralThree.FiniteLaw.expect_mul_const',
    'TuranUniversality.StructuralThree.FiniteLaw.expect_sum',
    'TuranUniversality.StructuralThree.FiniteLaw.expect_nonneg',
    'TuranUniversality.StructuralThree.FiniteLaw.expect_mono',
    'TuranUniversality.StructuralThree.FiniteLaw.expect_congr',
    'TuranUniversality.StructuralThree.FiniteLaw.expect_le',
    'TuranUniversality.StructuralThree.FiniteLaw.le_expect',
    'TuranUniversality.StructuralThree.FiniteLaw.exists_leaf_ge_expect',
    'TuranUniversality.StructuralThree.FiniteLaw.exists_leaf_le_expect',
    'TuranUniversality.StructuralThree.FiniteLaw.bind',
    'TuranUniversality.StructuralThree.FiniteLaw.bind_pure',
    'TuranUniversality.StructuralThree.FiniteLaw.bind_mix',
    'TuranUniversality.StructuralThree.FiniteLaw.expect_bind',
    'TuranUniversality.StructuralThree.FiniteLaw.all_bind',
    'TuranUniversality.StructuralThree.FiniteLaw.map',
    'TuranUniversality.StructuralThree.FiniteLaw.expect_map',
    'TuranUniversality.StructuralThree.FiniteLaw.all_map',
    'TuranUniversality.StructuralThree.FourPortPhase.J',
    'TuranUniversality.StructuralThree.FourPortPhase.F',
    'TuranUniversality.StructuralThree.FourPortPhase.injective_two_ports',
    'TuranUniversality.StructuralThree.FourPortPhase.CompleteMatching',
    'TuranUniversality.StructuralThree.FourPortPhase.complete_matching_is_J_or_F',
    'TuranUniversality.StructuralThree.FourPortPhase.J_complete',
    'TuranUniversality.StructuralThree.FourPortPhase.F_complete',
    'TuranUniversality.StructuralThree.FourPortPhase.same_phase_of_common_payload_edge',
    'TuranUniversality.RGraph.functionalPullback',
    'TuranUniversality.RGraph.mem_functionalPullback',
    'TuranUniversality.RGraph.functionalPullback_isHom',
    'TuranUniversality.RGraph.homFree_functionalPullback',
    'TuranUniversality.RGraph.familyHomFree_functionalPullback',
    'TuranUniversality.RGraph.familyFree_homomorphicClosure_functionalPullback',
    'TuranUniversality.RGraph.functionalPullback_fixed_edge_iff',
    'TuranUniversality.StructuralThree.ScalarData.controlled_cubic_lt_one_of_high_score',
    'TuranUniversality.StructuralThree.ScalarData.controlled_cubic_deficit',
    'TuranUniversality.StructuralThree.ScalarData.controlled_cubic_le_upper',
    'TuranUniversality.StructuralThree.ScalarData.controlled_cubic_mass_le_deficit',
    'TuranUniversality.StructuralThree.ScalarData.controlled_cubic_le_cappedPhi',
    'TuranUniversality.StructuralThree.ScalarData.controlled_cubic_le_cappedScore',
    'TuranUniversality.StructuralThree.ScalarData.controlled_cubic_marginal_le',
    'TuranUniversality.StructuralThree.ScalarData.controlled_cubic_slope_le',
    'TuranUniversality.StructuralThree.ScalarData.controlled_cubic_ambiguity_deletion',
    'TuranUniversality.StructuralThree.GraphDeletionDerivative.weights',
    'TuranUniversality.StructuralThree.GraphDeletionDerivative.direction',
    'TuranUniversality.StructuralThree.GraphDeletionDerivative.ambiguousDirection',
    'TuranUniversality.StructuralThree.GraphDeletionDerivative.hasDerivAt_weights',
    'TuranUniversality.StructuralThree.GraphDeletionDerivative.coordinate_euler',
    'TuranUniversality.StructuralThree.GraphDeletionDerivative.weights_nonneg',
    'TuranUniversality.StructuralThree.GraphDeletionDerivative.ambiguousDirection_nonneg',
    'TuranUniversality.StructuralThree.GraphDeletionDerivative.value',
    'TuranUniversality.StructuralThree.GraphDeletionDerivative.slope',
    'TuranUniversality.StructuralThree.GraphDeletionDerivative.marginal',
    'TuranUniversality.StructuralThree.GraphDeletionDerivative.hasDerivAt_edgeProduct',
    'TuranUniversality.StructuralThree.GraphDeletionDerivative.hasDerivAt_value',
    'TuranUniversality.StructuralThree.GraphDeletionDerivative.deriv_value',
    'TuranUniversality.StructuralThree.GraphDeletionDerivative.edge_euler_identity',
    'TuranUniversality.StructuralThree.GraphDeletionDerivative.euler_identity',
    'TuranUniversality.StructuralThree.GraphDeletionDerivative.marginal_eq_deriv',
    'TuranUniversality.StructuralThree.GraphDeletionDerivative.value_nonneg',
    'TuranUniversality.StructuralThree.GraphDeletionDerivative.marginal_nonneg',
    'TuranUniversality.StructuralThree.GraphDeletionDerivative.value_mono',
    'TuranUniversality.StructuralThree.GraphDeletionDerivative.marginal_mono',
    'TuranUniversality.StructuralThree.GuardedCloneExpectation.outer_score_expectation',
    'TuranUniversality.StructuralThree.GuardedCloneExpectation.outer_score_expectation_of_shadow',
    'TuranUniversality.StructuralThree.GuardedCloneExpectation.homFree_clean_inner',
    'TuranUniversality.StructuralThree.GuardedCloneExpectation.cleaned_endpoint_shadowIndependent',
    'TuranUniversality.StructuralThree.GuardedCloneExpectation.cleaned_clone_legal_and_expected',
    'TuranUniversality.StructuralThree.GuardedCloneExpectation.full_cleaned_score_expectation',
    'TuranUniversality.StructuralThree.GuardedCloneExpectation.actual_cloned_union_score_expectation',
    'TuranUniversality.StructuralThree.GuardedCore.PairGuarded',
    'TuranUniversality.StructuralThree.GuardedCore.CoreHomFree',
    'TuranUniversality.StructuralThree.GuardedCore.PairGuarded.injOn',
    'TuranUniversality.StructuralThree.GuardedCore.CoreHomFree.of_hom',
    'TuranUniversality.StructuralThree.GuardedCore.coreHomFree_iff_homFree',
    'TuranUniversality.StructuralThree.GuardedEndpointModel.endpoint_eq_iff',
    'TuranUniversality.StructuralThree.GuardedEndpointModel.IsModel',
    'TuranUniversality.StructuralThree.GuardedEndpointModel.innerPart',
    'TuranUniversality.StructuralThree.GuardedEndpointModel.mem_innerPart',
    'TuranUniversality.StructuralThree.GuardedEndpointModel.IsModel.inner_edges',
    'TuranUniversality.StructuralThree.GuardedEndpointModel.IsModel.endpoint_mem',
    'TuranUniversality.StructuralThree.GuardedEndpointModel.IsModel.data_endpoints',
    'TuranUniversality.StructuralThree.GuardedEndpointModel.IsModel.atMostOne',
    'TuranUniversality.StructuralThree.GuardedEndpointModel.IsModel.innerPart_union_eq',
    'TuranUniversality.StructuralThree.GuardedEndpointModel.IsModel.innerPart_homFree',
    'TuranUniversality.StructuralThree.GuardedEndpointModel.IsModel.clone',
    'TuranUniversality.StructuralThree.GuardedEndpointModel.IsModel.of_fixed_or_clone',
    'TuranUniversality.StructuralThree.GuardedEndpointModel.IsModel.cloned_innerPart_homFree',
    'TuranUniversality.StructuralThree.GuardedEndpointReduction.certificate_terminals',
    'TuranUniversality.StructuralThree.GuardedEndpointReduction.exists_reduction_all_masses',
    'TuranUniversality.StructuralThree.GuardedEndpointReduction.score_le_of_reduced_bound',
    'TuranUniversality.StructuralThree.GuardedFiberWeights.fiber_sum_ite',
    'TuranUniversality.StructuralThree.GuardedFiberWeights.root_weight',
    'TuranUniversality.StructuralThree.GuardedFiberWeights.carrier_weight',
    'TuranUniversality.StructuralThree.GuardedFiberWeights.noncarrier_weight',
    'TuranUniversality.StructuralThree.GuardedFiberWeights.exterior_weight',
    'TuranUniversality.StructuralThree.GuardedFiberWeights.pushforward_eq_cloneWeights',
    'TuranUniversality.StructuralThree.GuardedFiberWeights.literal_clone_score',
    'TuranUniversality.StructuralThree.cloneWeights_positiveHomFree',
    'TuranUniversality.StructuralThree.mergeWeights_positiveHomFree',
    'TuranUniversality.StructuralThree.ProtectedRandomReduction.Certificate.all_positiveHomFree',
    'TuranUniversality.StructuralThree.guardedClone_positiveHomFree',
    'TuranUniversality.StructuralThree.exists_positiveLegal_terminal',
    'TuranUniversality.StructuralThree.MarkedOuterPattern',
    'TuranUniversality.StructuralThree.PositiveMarkedFree',
    'TuranUniversality.StructuralThree.PositiveMixedLegal',
    'TuranUniversality.StructuralThree.PositiveMixedLegal.of_support_subset',
    'TuranUniversality.StructuralThree.PositiveMixedLegal.clone',
    'TuranUniversality.StructuralThree.PositiveMixedLegal.clean_score',
    'TuranUniversality.StructuralThree.GuardedCore.atMostOne_innerEndpoint',
    'TuranUniversality.StructuralThree.GuardedReducedSupport.collapse_fixes_positive',
    'TuranUniversality.StructuralThree.GuardedReducedSupport.adjacent_clone_iff_of_positive',
    'TuranUniversality.StructuralThree.GuardedReducedSupport.shadowReduced_clone',
    'TuranUniversality.StructuralThree.GuardedReducedSupport.reduced_clone',
    'TuranUniversality.StructuralThree.GuardedReductionBridge.legal_reduction_law',
    'TuranUniversality.StructuralThree.GuardedReductionBridge.exists_legal_reduced_ge',
    'TuranUniversality.StructuralThree.GuardedReductionBridge.cloned_outer_supported_free',
    'TuranUniversality.StructuralThree.GuardedReductionBridge.exists_legal_reduced_ge_actual_inner',
    'TuranUniversality.StructuralThree.GuardedRootClone.collapse',
    'TuranUniversality.StructuralThree.GuardedRootClone.collapse_root',
    'TuranUniversality.StructuralThree.GuardedRootClone.collapse_data_mem',
    'TuranUniversality.StructuralThree.GuardedRootClone.collapse_data_not_mem',
    'TuranUniversality.StructuralThree.GuardedRootClone.graph',
    'TuranUniversality.StructuralThree.GuardedRootClone.mem_graph',
    'TuranUniversality.StructuralThree.GuardedRootClone.graph_hom',
    'TuranUniversality.StructuralThree.GuardedRootClone.graph_isOuter',
    'TuranUniversality.StructuralThree.GuardedRootClone.graph_atMostOne',
    'TuranUniversality.StructuralThree.GuardedRootClone.adjacent_cloned_iff',
    'TuranUniversality.StructuralThree.GuardedRootClone.shadow_independent',
    'TuranUniversality.StructuralThree.GuardedRootClone.familyFree_cloned',
    'TuranUniversality.StructuralThree.GuardedRootCode.twoRoot_edge_iff',
    'TuranUniversality.StructuralThree.GuardedRootCode.CodeCompatible',
    'TuranUniversality.StructuralThree.GuardedRootCode.compatible_cloned_iff',
    'TuranUniversality.StructuralThree.GuardedRootCode.candidates',
    'TuranUniversality.StructuralThree.GuardedRootCode.candidateSets_cloned',
    'TuranUniversality.StructuralThree.GuardedRowCloneScore.graph_eq_inverseImage',
    'TuranUniversality.StructuralThree.GuardedRowCloneScore.cloned_outer_score_pushforward',
    'TuranUniversality.StructuralThree.GuardedRowCloneScore.cloned_outer_score_of_fiber_weights',
    'TuranUniversality.StructuralThree.InnerEndpoints.endpoints',
    'TuranUniversality.StructuralThree.InnerEndpoints.mem_endpoints',
    'TuranUniversality.StructuralThree.InnerEndpoints.edge_subset_endpoints',
    'TuranUniversality.StructuralThree.InnerEndpoints.endpoints_subset_iff',
    'TuranUniversality.StructuralThree.InnerEndpoints.polynomial_zero_of_mass_zero',
    'TuranUniversality.StructuralThree.InnerEndpoints.mass_pos_of_polynomial_pos',
    'TuranUniversality.StructuralThree.InnerEndpoints.mass_pos_of_coefficient_pos',
    'TuranUniversality.StructuralThree.ProtectedRandomReduction.exists_certificate_for_endpoints',
    'TuranUniversality.StructuralThree.ProtectedRandomReduction.exists_certificate_for_endpoints_of_positive_coefficient',
    'TuranUniversality.StructuralThree.inner_reward_bound_of_lagrangian_gap',
    'TuranUniversality.StructuralThree.SaturatedPresentation.edgePolynomial_coarseEnvelope',
    'TuranUniversality.StructuralThree.SaturatedPresentation.edgePolynomial_coarseEnvelope_of_sublinks',
    'TuranUniversality.StructuralThree.SaturatedPresentation.dataMass_sq_le_of_sublinks',
    'TuranUniversality.StructuralThree.SaturatedPresentation.dataMass_le_sqrt_of_sublinks',
    'TuranUniversality.StructuralThree.innerMass',
    'TuranUniversality.StructuralThree.innerWeights',
    'TuranUniversality.StructuralThree.innerCoefficient',
    'TuranUniversality.StructuralThree.innerMass_nonneg',
    'TuranUniversality.StructuralThree.innerWeights_nonneg',
    'TuranUniversality.StructuralThree.innerWeights_zero_off',
    'TuranUniversality.StructuralThree.innerWeights_probability',
    'TuranUniversality.StructuralThree.edgePolynomial_restrict_inner',
    'TuranUniversality.StructuralThree.edgePolynomial_innerWeights',
    'TuranUniversality.StructuralThree.edgePolynomial_eq_innerCoefficient_mul_of_ne_zero',
    'TuranUniversality.StructuralThree.edgePolynomial_eq_zero_of_innerMass_zero',
    'TuranUniversality.StructuralThree.innerCoefficient_eq_zero_of_innerMass_zero',
    'TuranUniversality.StructuralThree.edgePolynomial_eq_innerCoefficient_mul',
    'TuranUniversality.StructuralThree.innerCoefficient_nonneg',
    'TuranUniversality.StructuralThree.innerCoefficient_le_lagrangian',
    'TuranUniversality.StructuralThree.normalized_edgePolynomial_le_lagrangian_mass',
    'TuranUniversality.StructuralThree.edgePolynomial_three_eq_innerCoefficient_mul',
    'TuranUniversality.StructuralThree.innerCoefficient_three_le_lagrangian',
    'TuranUniversality.StructuralThree.normalized_edgePolynomial_three_le_lagrangian_mass',
    'TuranUniversality.StructuralThree.innerMass_scale',
    'TuranUniversality.StructuralThree.innerWeights_scale',
    'TuranUniversality.StructuralThree.innerCoefficient_scale',
    'TuranUniversality.StructuralThree.innerWeights_div',
    'TuranUniversality.StructuralThree.innerCoefficient_div',
    'TuranUniversality.StructuralThree.LocalizationArithmetic.root_variance_coefficient',
    'TuranUniversality.StructuralThree.LocalizationArithmetic.type_variance_coefficient',
    'TuranUniversality.StructuralThree.LocalizationArithmetic.type_mass_cubic_absorption',
    'TuranUniversality.StructuralThree.LocalizationArithmetic.correction_quartic_absorption',
    'TuranUniversality.StructuralThree.LocalizationArithmetic.completed_square_identity',
    'TuranUniversality.StructuralThree.LocalizationArithmetic.complete_square_bound',
    'TuranUniversality.StructuralThree.LocalizationBootstrap.radius',
    'TuranUniversality.StructuralThree.LocalizationBootstrap.budget',
    'TuranUniversality.StructuralThree.LocalizationBootstrap.radius_nonneg',
    'TuranUniversality.StructuralThree.LocalizationBootstrap.budget_nonneg',
    'TuranUniversality.StructuralThree.LocalizationBootstrap.coarse_mass_sq_bound',
    'TuranUniversality.StructuralThree.LocalizationBootstrap.cubic_bound',
    'TuranUniversality.StructuralThree.LocalizationBootstrap.mass_and_error_bound',
    'TuranUniversality.StructuralThree.LocalizationBootstrap.smallness_of_coarse',
    'TuranUniversality.StructuralThree.LocalizationCoordinates.mean_shift_sq_le',
    'TuranUniversality.StructuralThree.LocalizationCoordinates.strict_margin_of_sq',
    'TuranUniversality.StructuralThree.LocalizationCoordinates.joint_error_bounds',
    'TuranUniversality.StructuralThree.LocalizationCoordinates.root_pointwise_sq',
    'TuranUniversality.StructuralThree.LocalizationCoordinates.type_pointwise_sq',
    'TuranUniversality.StructuralThree.LocalizationCoordinates.pointwise_sq_bounds',
    'TuranUniversality.StructuralThree.LocalizationCoordinates.pointwise_strict_margins',
    'TuranUniversality.StructuralThree.MacroAffineChart.RootIndex',
    'TuranUniversality.StructuralThree.MacroAffineChart.OtherKinds',
    'TuranUniversality.StructuralThree.MacroAffineChart.Coord',
    'TuranUniversality.StructuralThree.MacroAffineChart.blockIndex',
    'TuranUniversality.StructuralThree.MacroAffineChart.representative',
    'TuranUniversality.StructuralThree.MacroAffineChart.representative_mem',
    'TuranUniversality.StructuralThree.MacroAffineChart.blockIndex_representative',
    'TuranUniversality.StructuralThree.MacroAffineChart.encode',
    'TuranUniversality.StructuralThree.MacroAffineChart.decodeWithMass',
    'TuranUniversality.StructuralThree.MacroAffineChart.decode',
    'TuranUniversality.StructuralThree.MacroAffineChart.direction',
    'TuranUniversality.StructuralThree.MacroAffineChart.map_decodeWithMass',
    'TuranUniversality.StructuralThree.MacroAffineChart.map_decode',
    'TuranUniversality.StructuralThree.MacroAffineChart.decodeWithMass_blockConstant',
    'TuranUniversality.StructuralThree.MacroAffineChart.decodeWithMass_sum',
    'TuranUniversality.StructuralThree.MacroAffineChart.encode_decodeWithMass',
    'TuranUniversality.StructuralThree.MacroAffineChart.decodeWithMass_encode',
    'TuranUniversality.StructuralThree.MacroAffineChart.encode_decode',
    'TuranUniversality.StructuralThree.MacroAffineChart.encode_direction',
    'TuranUniversality.StructuralThree.MacroAffineChart.decode_injective',
    'TuranUniversality.StructuralThree.MacroAffineChart.direction_injective',
    'TuranUniversality.StructuralThree.MacroAffineChart.direction_zero',
    'TuranUniversality.StructuralThree.MacroAffineChart.direction_eq_zero_iff',
    'TuranUniversality.StructuralThree.MacroAffineChart.direction_ne_zero_iff',
    'TuranUniversality.StructuralThree.MacroAffineChart.direction_sum',
    'TuranUniversality.StructuralThree.MacroAffineChart.decode_affine',
    'TuranUniversality.StructuralThree.MacroAffineChart.direction_add',
    'TuranUniversality.StructuralThree.MacroAffineChart.direction_smul',
    'TuranUniversality.StructuralThree.MacroAffineChart.directionLinearMap',
    'TuranUniversality.StructuralThree.MacroAffineChart.decode_mem_affineDomain',
    'TuranUniversality.StructuralThree.MacroAffineChart.decode_encode',
    'TuranUniversality.StructuralThree.MacroAffineChart.direction_blockConstant',
    'TuranUniversality.StructuralThree.MacroAffineChart.direction_mass_zero',
    'TuranUniversality.StructuralThree.MacroAffineChart.continuous_decode',
    'TuranUniversality.StructuralThree.ScalarData.isAlgebraic_of_positive_maximizer',
    'TuranUniversality.StructuralThree.ScalarData.maximizer_isAlgebraic',
    'TuranUniversality.StructuralThree.ScalarData.macro_optimizer_algebraic',
    'TuranUniversality.StructuralThree.MacroAffineChart.coordinatePolynomial',
    'TuranUniversality.StructuralThree.MacroAffineChart.aeval_coordinatePolynomial',
    'TuranUniversality.StructuralThree.MacroAffineChart.decode_isAlgebraic',
    'TuranUniversality.StructuralThree.ScalarData.chartPolynomial',
    'TuranUniversality.StructuralThree.ScalarData.aeval_chartPolynomial',
    'TuranUniversality.StructuralThree.MacroPolarization.baseSecondVariation_le',
    'TuranUniversality.StructuralThree.ScalarData.macroSecondVariation',
    'TuranUniversality.StructuralThree.ScalarData.correction_curvature_bound',
    'TuranUniversality.StructuralThree.ScalarData.macroSecondVariation_le',
    'TuranUniversality.StructuralThree.ScalarData.macroSecondVariation_le_centered',
    'TuranUniversality.StructuralThree.ScalarData.phi_midpoint_identity',
    'TuranUniversality.StructuralThree.ScalarData.approximationDenominator',
    'TuranUniversality.StructuralThree.ScalarData.approximateWeights',
    'TuranUniversality.StructuralThree.ScalarData.approximateValue',
    'TuranUniversality.StructuralThree.ScalarData.approximateValueInterval',
    'TuranUniversality.StructuralThree.ScalarData.approximateNormalizedValueInterval',
    'TuranUniversality.StructuralThree.ScalarData.approximationDenominator_pos',
    'TuranUniversality.StructuralThree.ScalarData.approximateWeights_probability',
    'TuranUniversality.StructuralThree.ScalarData.approximateWeights_blockConstant',
    'TuranUniversality.StructuralThree.ScalarData.approximateValue_cast',
    'TuranUniversality.StructuralThree.ScalarData.approximateValueInterval_spec',
    'TuranUniversality.StructuralThree.ScalarData.approximateNormalizedValueInterval_spec',
    'TuranUniversality.StructuralThree.ScalarData.approximateValue_error',
    'TuranUniversality.StructuralThree.ScalarData.approximateWeights_coordinate_error',
    'TuranUniversality.StructuralThree.ScalarData.gridMaximumWeights',
    'TuranUniversality.StructuralThree.ScalarData.averagedGridWeights',
    'TuranUniversality.StructuralThree.ScalarData.gridValue',
    'TuranUniversality.StructuralThree.ScalarData.phiTerms_eval',
    'TuranUniversality.StructuralThree.ScalarData.jointPhi_abs_sub_le',
    'TuranUniversality.StructuralThree.ScalarData.gridMaximumWeights_probability',
    'TuranUniversality.StructuralThree.ScalarData.averagedGridWeights_probability',
    'TuranUniversality.StructuralThree.ScalarData.averagedGridWeights_blockConstant',
    'TuranUniversality.StructuralThree.ScalarData.gridValue_cast',
    'TuranUniversality.StructuralThree.ScalarData.gridMaximumWeights_error',
    'TuranUniversality.StructuralThree.ScalarData.averagedGridWeights_error',
    'TuranUniversality.StructuralThree.ScalarData.gridValue_error',
    'TuranUniversality.StructuralThree.MacroLineDerivatives.affine',
    'TuranUniversality.StructuralThree.MacroLineDerivatives.affine_zero',
    'TuranUniversality.StructuralThree.MacroLineDerivatives.affine_apply_hasDerivAt',
    'TuranUniversality.StructuralThree.MacroLineDerivatives.typeMass_affine',
    'TuranUniversality.StructuralThree.MacroLineDerivatives.typeMass_affine_hasDerivAt',
    'TuranUniversality.StructuralThree.MacroLineDerivatives.baseFirstVariation',
    'TuranUniversality.StructuralThree.MacroLineDerivatives.base_line_hasDerivAt',
    'TuranUniversality.StructuralThree.MacroLineDerivatives.baseFirstVariation_line_hasDerivAt',
    'TuranUniversality.StructuralThree.MacroLineDerivatives.base_hasDerivAt_deriv',
    'TuranUniversality.StructuralThree.MacroLineDerivatives.base_hasDerivAt_deriv_zero',
    'TuranUniversality.StructuralThree.MacroLineDerivatives.base_second_derivative_zero',
    'TuranUniversality.StructuralThree.MacroLineDerivatives.module_correction_line_hasDerivAt',
    'TuranUniversality.StructuralThree.MacroLineDerivatives.module_polarization_line_hasDerivAt',
    'TuranUniversality.StructuralThree.MacroLineDerivatives.moduleWeight_affine_hasDerivAt',
    'TuranUniversality.StructuralThree.MacroLineDerivatives.correctionFirstVariation',
    'TuranUniversality.StructuralThree.MacroLineDerivatives.correction_line_hasDerivAt',
    'TuranUniversality.StructuralThree.MacroLineDerivatives.correctionFirstVariation_line_hasDerivAt',
    'TuranUniversality.StructuralThree.MacroLineDerivatives.correction_hasDerivAt_deriv',
    'TuranUniversality.StructuralThree.MacroLineDerivatives.correction_hasDerivAt_deriv_zero',
    'TuranUniversality.StructuralThree.MacroLineDerivatives.correction_second_derivative_zero',
    'TuranUniversality.StructuralThree.ScalarData.phi_line_eq_base_add_correction',
    'TuranUniversality.StructuralThree.ScalarData.phi_hasDerivAt_deriv_zero',
    'TuranUniversality.StructuralThree.ScalarData.phi_second_derivative_zero',
    'TuranUniversality.StructuralThree.ScalarData.maximumWeights',
    'TuranUniversality.StructuralThree.ScalarData.macroMaximum',
    'TuranUniversality.StructuralThree.ScalarData.maximumWeights_probability',
    'TuranUniversality.StructuralThree.ScalarData.jointPhi_le_macroMaximum',
    'TuranUniversality.StructuralThree.ScalarData.macroMaximum_attained',
    'TuranUniversality.StructuralThree.ScalarData.jointPhi_eq_macroMaximum_of_maximizer',
    'TuranUniversality.StructuralThree.ScalarData.reference_le_macroMaximum',
    'TuranUniversality.StructuralThree.ScalarData.macroMaximum_reference_lower',
    'TuranUniversality.StructuralThree.ScalarData.macroMaximum_reference_improvement',
    'TuranUniversality.StructuralThree.ScalarData.coeffA_lt_macroMaximum',
    'TuranUniversality.StructuralThree.ScalarData.score_le_reference_add_quadratic_of_cappedScore',
    'TuranUniversality.StructuralThree.ScalarData.score_le_reference_add_localizationBudget',
    'TuranUniversality.StructuralThree.ScalarData.macroMaximum_abs_reference_le',
    'TuranUniversality.StructuralThree.ScalarData.three_quarters_lt_six_macroMaximum',
    'TuranUniversality.StructuralThree.ScalarData.phi_curvature_bound',
    'TuranUniversality.StructuralThree.ScalarData.phi_curvature_bound_on_region',
    'TuranUniversality.StructuralThree.ScalarData.macro_optimizer_and_value',
    'TuranUniversality.StructuralThree.MacroPolarization.midpoint',
    'TuranUniversality.StructuralThree.MacroPolarization.direction',
    'TuranUniversality.StructuralThree.MacroPolarization.basePolynomial',
    'TuranUniversality.StructuralThree.MacroPolarization.baseSecondVariation',
    'TuranUniversality.StructuralThree.MacroPolarization.typeMass_midpoint',
    'TuranUniversality.StructuralThree.MacroPolarization.typeMass_direction',
    'TuranUniversality.StructuralThree.MacroPolarization.base_midpoint_identity',
    'TuranUniversality.StructuralThree.ScalarData.phi_eq_base_add_correction',
    'TuranUniversality.StructuralThree.RationalPolynomialData',
    'TuranUniversality.StructuralThree.RationalPolynomialData.evalRat',
    'TuranUniversality.StructuralThree.RationalPolynomialData.eval',
    'TuranUniversality.StructuralThree.RationalPolynomialData.toPolynomial',
    'TuranUniversality.StructuralThree.RationalPolynomialData.evalRat_eq_eval',
    'TuranUniversality.StructuralThree.RationalPolynomialData.aeval_toPolynomial',
    'TuranUniversality.StructuralThree.RationalPolynomialData.eval_add',
    'TuranUniversality.StructuralThree.RationalPolynomialData.eval_finset_bind',
    'TuranUniversality.StructuralThree.RationalPolynomialData.eval_finset_map',
    'TuranUniversality.StructuralThree.RationalPolynomialData.isAlgebraic_aeval',
    'TuranUniversality.StructuralThree.ScalarData.phiTerms',
    'TuranUniversality.StructuralThree.ScalarData.phiPolynomial',
    'TuranUniversality.StructuralThree.ScalarData.aeval_phiPolynomial_expanded',
    'TuranUniversality.StructuralThree.ScalarData.aeval_phiPolynomial',
    'TuranUniversality.StructuralThree.ScalarData.aeval_phiPolynomial_sum',
    'TuranUniversality.StructuralThree.ScalarData.phiTerms_evalRat_cast',
    'TuranUniversality.StructuralThree.ScalarData.jointPhi_isAlgebraic',
    'TuranUniversality.StructuralThree.ScalarData.phi_isAlgebraic',
    'TuranUniversality.StructuralThree.MacroRegion.openBox',
    'TuranUniversality.StructuralThree.MacroRegion.convex_openBox',
    'TuranUniversality.StructuralThree.MacroRegion.isOpen_openBox',
    'TuranUniversality.StructuralThree.MacroRegion.mem_openBox_of_strict_margins',
    'TuranUniversality.StructuralThree.MacroRegion.inBox_of_mem_openBox',
    'TuranUniversality.StructuralThree.MacroRegion.positive_of_mem_openBox',
    'TuranUniversality.StructuralThree.MacroRegion.affineDomain',
    'TuranUniversality.StructuralThree.MacroRegion.region',
    'TuranUniversality.StructuralThree.MacroRegion.convex_affineDomain',
    'TuranUniversality.StructuralThree.MacroRegion.convex_region',
    'TuranUniversality.StructuralThree.MacroRegion.isOpen_region_subtype',
    'TuranUniversality.StructuralThree.MacroRegion.region_mem_nhdsWithin',
    'TuranUniversality.StructuralThree.MacroRegion.probabilityWeights_of_mem_region',
    'TuranUniversality.StructuralThree.MacroRegion.inBox_of_mem_region',
    'TuranUniversality.StructuralThree.MacroRegion.mass_of_mem_affineDomain',
    'TuranUniversality.StructuralThree.ScalarData.mem_openBox_of_near_maximum',
    'TuranUniversality.StructuralThree.ScalarData.mem_region_of_near_maximum',
    'TuranUniversality.StructuralThree.ScalarData.distance_sq_le_gap_of_inBox',
    'TuranUniversality.StructuralThree.ScalarData.distance_sq_le_gap_near_maximum',
    'TuranUniversality.StructuralThree.eventually_positive_coordinates',
    'TuranUniversality.StructuralThree.ScalarData.isLocalMax_jointPhi_comp',
    'TuranUniversality.StructuralThree.ScalarData.chart_pderiv_eq_zero',
    'TuranUniversality.StructuralThree.ScalarData.phi_midpoint_gain',
    'TuranUniversality.StructuralThree.ScalarData.blockConstant_of_eq_macroMaximum',
    'TuranUniversality.StructuralThree.ScalarData.maximizers_eq_of_inBox',
    'TuranUniversality.StructuralThree.ScalarData.maximizers_eq',
    'TuranUniversality.StructuralThree.ScalarData.existsUnique_phi_maximizer',
    'TuranUniversality.StructuralThree.ScalarData.existsUnique_positive_phi_maximizer',
    'TuranUniversality.StructuralThree.MacroWindow.InBox',
    'TuranUniversality.StructuralThree.MacroWindow.of_strict_margins',
    'TuranUniversality.StructuralThree.MacroWindow.box_midpoint',
    'TuranUniversality.StructuralThree.MacroWindow.probability_midpoint',
    'TuranUniversality.StructuralThree.MacroWindow.mass_midpoint',
    'TuranUniversality.StructuralThree.MacroWindow.direction_sq_eq_zero_iff',
    'TuranUniversality.StructuralThree.MacroWindow.direction_sq_add_eq_zero_iff',
    'TuranUniversality.StructuralThree.ScalarData.blockConstant_midpoint',
    'TuranUniversality.StructuralThree.ScalarData.maximizer_inBox',
    'TuranUniversality.StructuralThree.verticesOfTypes',
    'TuranUniversality.StructuralThree.mem_verticesOfTypes',
    'TuranUniversality.StructuralThree.verticesOfTypes_subset',
    'TuranUniversality.StructuralThree.verticesOfTypes_disjoint',
    'TuranUniversality.StructuralThree.verticesOfTypes_union',
    'TuranUniversality.StructuralThree.sum_verticesOfTypes',
    'TuranUniversality.StructuralThree.mass_verticesOfTypes',
    'TuranUniversality.StructuralThree.crossPairs_within_types_weight',
    'TuranUniversality.StructuralThree.ModuleData.leftVertices',
    'TuranUniversality.StructuralThree.ModuleData.rightVertices',
    'TuranUniversality.StructuralThree.ModuleData.domain',
    'TuranUniversality.StructuralThree.ModuleData.domain_eq',
    'TuranUniversality.StructuralThree.ModuleData.disjoint_left_right',
    'TuranUniversality.StructuralThree.ModuleData.domain_subset',
    'TuranUniversality.StructuralThree.ModuleData.left_mass',
    'TuranUniversality.StructuralThree.ModuleData.right_mass',
    'TuranUniversality.StructuralThree.ModuleData.outsidePairs',
    'TuranUniversality.StructuralThree.ModuleData.outsidePairs_uniform',
    'TuranUniversality.StructuralThree.ModuleData.outsidePairs_subset',
    'TuranUniversality.StructuralThree.ModuleData.outsidePairs_disjoint_domain',
    'TuranUniversality.StructuralThree.ModuleData.outside_weight_identity',
    'TuranUniversality.StructuralThree.ModuleData.link',
    'TuranUniversality.StructuralThree.ModuleData.link_uniform',
    'TuranUniversality.StructuralThree.ModuleData.link_subset',
    'TuranUniversality.StructuralThree.ModuleData.link_weight',
    'TuranUniversality.StructuralThree.ModuleData.link_weight_of_core_weight',
    'TuranUniversality.StructuralThree.ModuleData.matchingCore',
    'TuranUniversality.StructuralThree.ModuleData.matchingCore_subset',
    'TuranUniversality.StructuralThree.ModuleData.matchingCore_weight',
    'TuranUniversality.StructuralThree.ModuleData.matchedLink',
    'TuranUniversality.StructuralThree.ModuleData.matchedLink_eq',
    'TuranUniversality.StructuralThree.ModuleData.matchedLink_uniform',
    'TuranUniversality.StructuralThree.ModuleData.matchedLink_subset',
    'TuranUniversality.StructuralThree.ModuleData.matchedLink_weight',
    'TuranUniversality.StructuralThree.ModuleRelation',
    'TuranUniversality.StructuralThree.ModuleRelation.link',
    'TuranUniversality.StructuralThree.ModuleRelation.defect',
    'TuranUniversality.StructuralThree.ModuleRelation.link_uniform',
    'TuranUniversality.StructuralThree.ModuleRelation.link_subset',
    'TuranUniversality.StructuralThree.ModuleRelation.defect_nonneg',
    'TuranUniversality.StructuralThree.ModuleRelation.link_weight',
    'TuranUniversality.StructuralThree.NondegenerateAlgebraic.derivation_aeval',
    'TuranUniversality.StructuralThree.NondegenerateAlgebraic.eq_zero_of_det_ne_zero',
    'TuranUniversality.StructuralThree.NondegenerateAlgebraic.derivation_eq_zero_of_det_ne_zero',
    'TuranUniversality.StructuralThree.NondegenerateAlgebraic.finite_adjoin_of_det_ne_zero',
    'TuranUniversality.StructuralThree.NondegenerateAlgebraic.isAlgebraic_of_det_ne_zero',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.subgraphScore_le_cappedScore',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.subgraphMarginal_le',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.subgraph_slope_le',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.subgraph_lt_one_of_high_score',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.subgraph_ambiguity_deletion',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.subgraph_ambiguity_deficit',
    'TuranUniversality.StructuralThree.AmbiguousModel.physical_ambiguity_deletion',
    'TuranUniversality.StructuralThree.AmbiguousModel.physical_ambiguity_deficit',
    'TuranUniversality.StructuralThree.AmbiguousModel.physical_ambiguity_mass_le_deficit',
    'TuranUniversality.StructuralThree.AmbiguousModel.physical_ambiguity_zero_of_maximizer',
    'TuranUniversality.StructuralThree.SaturatedPresentation.weightedDefect_averageRoots',
    'TuranUniversality.StructuralThree.SaturatedPresentation.sum_dataLink_weight_averageRoots',
    'TuranUniversality.StructuralThree.SaturatedPresentation.edgePolynomial_averageRoots_sub',
    'TuranUniversality.StructuralThree.SaturatedPresentation.edgePolynomial_le_averageRoots_defect',
    'TuranUniversality.StructuralThree.SaturatedPresentation.edgePolynomial_le_averageRoots',
    'TuranUniversality.StructuralThree.SaturatedPresentation.edgePolynomial_lt_averageRoots',
    'TuranUniversality.StructuralThree.SaturatedPresentation.blockConstant_of_edgePolynomial_maximizer',
    'TuranUniversality.StructuralThree.SaturatedPresentation.blockConstant_of_probability_maximizer',
    'TuranUniversality.StructuralThree.SaturatedPresentation.blockConstant_of_lagrangian_maximizer',
    'TuranUniversality.StructuralThree.SaturatedPresentation.exists_blockConstant_lagrangian_maximizer',
    'TuranUniversality.StructuralThree.innerWeights_congr_on',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.deletedData',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.deletedWeights',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.path_at_original',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.path_at_zero',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.deletedWeights_at_zero',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.normalized_ambiguous_mass',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.deletedWeights_probability',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.declared_inner_weights_preserved',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.declared_inner_coefficient_preserved',
    'TuranUniversality.StructuralThree.AmbiguousModel.ambiguous_mass_lt_one_of_high_score',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.pathWeights',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.pathWeights_probability',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.coefficientA',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.coefficientB',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.coefficientC',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.score',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.score_eq_cubic',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.coefficientA_le',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.coefficientB_le',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.coefficientC_le',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.hasDerivAt_score',
    'TuranUniversality.StructuralThree.PhysicalHomogeneity.typePartition_mass_scale',
    'TuranUniversality.StructuralThree.PhysicalHomogeneity.matchingDefect_scale',
    'TuranUniversality.StructuralThree.PhysicalHomogeneity.starDefect_scale',
    'TuranUniversality.StructuralThree.PhysicalHomogeneity.relationDefect_scale',
    'TuranUniversality.StructuralThree.PhysicalHomogeneity.weightedDefect_scale',
    'TuranUniversality.StructuralThree.PhysicalHomogeneity.commonCodeCoefficient_scale',
    'TuranUniversality.StructuralThree.AmbiguousModel.fine_localization_near_reference',
    'TuranUniversality.StructuralThree.AmbiguousModel.fine_localization_near_maximum',
    'TuranUniversality.StructuralThree.AmbiguousModel.pointwise_strict_margins_near_maximum',
    'TuranUniversality.StructuralThree.SaturatedPresentation',
    'TuranUniversality.StructuralThree.SaturatedPresentation.dataLink',
    'TuranUniversality.StructuralThree.SaturatedPresentation.dataLink_uniform',
    'TuranUniversality.StructuralThree.SaturatedPresentation.model',
    'TuranUniversality.StructuralThree.SaturatedPresentation.weightedDefect',
    'TuranUniversality.StructuralThree.SaturatedPresentation.weightedDefect_nonneg',
    'TuranUniversality.StructuralThree.SaturatedPresentation.dataLink_weight',
    'TuranUniversality.StructuralThree.SaturatedPresentation.sum_dataLink_weight',
    'TuranUniversality.StructuralThree.SaturatedPresentation.edgePolynomial',
    'TuranUniversality.StructuralThree.SaturatedPresentation.edges_subset',
    'TuranUniversality.StructuralThree.SaturatedPresentation.edgePolynomial_le',
    'TuranUniversality.StructuralThree.SaturatedPresentation.edgePolynomial_le_phi_add_inner',
    'TuranUniversality.Weighted.PartialMatching.defect_eq_zero_iff',
    'TuranUniversality.Weighted.PartialMatching.left_matched_of_nonzero',
    'TuranUniversality.Weighted.PartialMatching.right_matched_of_nonzero',
    'TuranUniversality.StructuralThree.StarForest.defect_eq_zero_iff',
    'TuranUniversality.StructuralThree.StarForest.center_weight_eq_leaf_sum',
    'TuranUniversality.StructuralThree.StarForest.isolated_center_weight_eq_zero',
    'TuranUniversality.StructuralThree.StarForest.isolated_leaf_weight_eq_zero',
    'TuranUniversality.StructuralThree.ModuleRelation.BalancedWeights',
    'TuranUniversality.StructuralThree.ModuleRelation.defect_eq_zero_iff_balanced',
    'TuranUniversality.StructuralThree.ScalarData.moduleWeight_pos',
    'TuranUniversality.StructuralThree.SaturatedPresentation.weightedDefect_eq_zero_iff',
    'TuranUniversality.StructuralThree.SaturatedPresentation.relation_defect_eq_zero_of_moduleWeight_pos',
    'TuranUniversality.StructuralThree.SaturatedPresentation.relation_balanced_of_moduleWeight_pos',
    'TuranUniversality.StructuralThree.SaturatedPresentation.relation_defect_eq_zero_of_pos_roots',
    'TuranUniversality.StructuralThree.SaturatedPresentation.relation_balanced_of_pos_roots',
    'TuranUniversality.StructuralThree.SaturatedPresentation.weightedDefect_eq_zero_iff_on_nonempty_modules',
    'TuranUniversality.StructuralThree.SaturatedPresentation.weightedDefect_eq_zero_iff_balanced_on_nonempty_modules',
    'TuranUniversality.StructuralThree.PolynomialCalculus.line',
    'TuranUniversality.StructuralThree.PolynomialCalculus.line_zero',
    'TuranUniversality.StructuralThree.PolynomialCalculus.continuous_line',
    'TuranUniversality.StructuralThree.PolynomialCalculus.line_apply_hasDerivAt',
    'TuranUniversality.StructuralThree.PolynomialCalculus.aeval_line_hasDerivAt',
    'TuranUniversality.StructuralThree.PolynomialCalculus.aeval_line_deriv',
    'TuranUniversality.StructuralThree.PolynomialCalculus.aeval_line_hasDerivAt_deriv',
    'TuranUniversality.StructuralThree.PolynomialCalculus.hessian',
    'TuranUniversality.StructuralThree.PolynomialCalculus.aeval_line_second_derivative_zero',
    'TuranUniversality.StructuralThree.PolynomialCalculus.hessian_det_ne_zero_of_negative_curvature',
    'TuranUniversality.StructuralThree.PolynomialCalculus.pderiv_aeval_eq_zero_of_isLocalMax',
    'TuranUniversality.StructuralThree.PositiveDataEndpointSet.endpoints',
    'TuranUniversality.StructuralThree.PositiveDataEndpointSet.mem_endpoints_iff',
    'TuranUniversality.StructuralThree.PositiveDataEndpointSet.cleaned_edge_subset',
    'TuranUniversality.StructuralThree.PositiveDataEndpointSet.image_endpoints',
    'TuranUniversality.StructuralThree.PositiveDataEndpointSet.subset_original',
    'TuranUniversality.StructuralThree.PositiveDataEndpointSet.positive_clone_legal',
    'TuranUniversality.StructuralThree.PositiveInnerCleaning.graph',
    'TuranUniversality.StructuralThree.PositiveInnerCleaning.mem_graph',
    'TuranUniversality.StructuralThree.PositiveInnerCleaning.graph_edges_subset',
    'TuranUniversality.StructuralThree.PositiveInnerCleaning.edgePolynomial_eq',
    'TuranUniversality.StructuralThree.PositiveInnerCleaning.endpoint_has_positive_edge',
    'TuranUniversality.StructuralThree.PositiveInnerCleaning.endpoints_subset',
    'TuranUniversality.StructuralThree.PositiveInnerCleaning.graph_idempotent',
    'TuranUniversality.StructuralThree.PositiveInnerCleaning.preserves_actual_inner_score',
    'TuranUniversality.StructuralThree.HasPositiveInnerEdge',
    'TuranUniversality.StructuralThree.HasPositiveInnerEdge.vertex_positive',
    'TuranUniversality.StructuralThree.HasPositiveInnerEdge.of_support_subset',
    'TuranUniversality.StructuralThree.PositiveEndpointWitness',
    'TuranUniversality.StructuralThree.PositiveEndpointFree',
    'TuranUniversality.StructuralThree.PositiveEndpointFree.of_support_subset',
    'TuranUniversality.StructuralThree.GuardedRootClone.collapse_positive',
    'TuranUniversality.StructuralThree.PositiveEndpointFree.clone',
    'TuranUniversality.StructuralThree.PositiveHomFree',
    'TuranUniversality.StructuralThree.PositiveHomFree.of_hom',
    'TuranUniversality.StructuralThree.PositiveHomFree.of_support_subset',
    'TuranUniversality.StructuralThree.PositiveHomFree.of_familyHomFree',
    'TuranUniversality.StructuralThree.PositiveSupport.clone_positive_subset',
    'TuranUniversality.StructuralThree.PositiveSupport.merge_positive_subset',
    'TuranUniversality.StructuralThree.FiniteDecoratedReduction.Certificate.all_positiveHomFree',
    'TuranUniversality.StructuralThree.positiveSupportGraph',
    'TuranUniversality.StructuralThree.positiveSupportGraph_hom',
    'TuranUniversality.StructuralThree.positiveHomFree_iff_supported_homFree',
    'TuranUniversality.StructuralThree.positiveHomFree_iff_supported_free',
    'TuranUniversality.StructuralThree.PrecisionBudget.denominator',
    'TuranUniversality.StructuralThree.PrecisionBudget.denominator_pos',
    'TuranUniversality.StructuralThree.PrecisionBudget.denominator_cast_pos',
    'TuranUniversality.StructuralThree.PrecisionBudget.budget_le_denominator',
    'TuranUniversality.StructuralThree.PrecisionBudget.root_budget_le_denominator',
    'TuranUniversality.StructuralThree.PrecisionBudget.accuracy_budget_le_denominator',
    'TuranUniversality.StructuralThree.PrecisionBudget.ratio_le_root_cube',
    'TuranUniversality.StructuralThree.PrecisionBudget.ratio_nonneg',
    'TuranUniversality.StructuralThree.PrecisionBudget.dyadic_square',
    'TuranUniversality.StructuralThree.PrecisionBudget.eight_ratio_le_dyadic_square',
    'TuranUniversality.StructuralThree.PrecisionBudget.dyadic_square_le',
    'TuranUniversality.StructuralThree.PrecisionBudget.coordinate_error_le',
    'TuranUniversality.StructuralThree.PrecisionBudget.ratio_le_dyadic',
    'TuranUniversality.StructuralThree.PrecisionBudget.six_ratio_le_dyadic',
    'TuranUniversality.StructuralThree.PrecisionBudget.value_error_le',
    'TuranUniversality.StructuralThree.PrecisionBudget.normalized_value_error_le',
    'TuranUniversality.StructuralThree.ProtectedActiveNonneighbors.exteriorNonneighbors',
    'TuranUniversality.StructuralThree.ProtectedActiveNonneighbors.mem_exteriorNonneighbors',
    'TuranUniversality.StructuralThree.ProtectedActiveNonneighbors.exteriorMass',
    'TuranUniversality.StructuralThree.ProtectedActiveNonneighbors.exteriorMass_eq_sum',
    'TuranUniversality.StructuralThree.ProtectedActiveNonneighbors.exteriorMass_nonneg',
    'TuranUniversality.StructuralThree.ProtectedActiveNonneighbors.weightedNonadjacency',
    'TuranUniversality.StructuralThree.ProtectedActiveNonneighbors.weightedNonadjacency_nonneg',
    'TuranUniversality.StructuralThree.ProtectedActiveNonneighbors.endpointLaw_expected_exteriorMass',
    'TuranUniversality.StructuralThree.ProtectedActiveNonneighbors.mass_mul_endpointLaw_expected_exteriorMass',
    'TuranUniversality.StructuralThree.ProtectedActiveNonneighbors.nonneighbors_pool_eq',
    'TuranUniversality.StructuralThree.ProtectedActiveNonneighbors.nonneighbor_mass_pool',
    'TuranUniversality.StructuralThree.ProtectedActiveNonneighbors.endpointLaw_expected_active_nonneighbor_mass',
    'TuranUniversality.StructuralThree.ProtectedActiveNonneighbors.weightedNonadjacency_eq_zero_iff',
    'TuranUniversality.StructuralThree.ProtectedActiveRigidity.expected_gain_upper',
    'TuranUniversality.StructuralThree.ProtectedActiveRigidity.coefficient_and_nonneighbor_deficit',
    'TuranUniversality.StructuralThree.ProtectedActiveRigidity.coefficient_and_nonneighbor_rigidity',
    'TuranUniversality.StructuralThree.ProtectedActiveRigidity.endpoint_nonneighbor_mass_zero',
    'TuranUniversality.StructuralThree.ProtectedActiveRigidity.actual_coefficient_and_nonneighbor_deficit',
    'TuranUniversality.StructuralThree.ProtectedActiveRigidity.actual_coefficient_and_nonneighbor_rigidity',
    'TuranUniversality.StructuralThree.ProtectedActiveRigidity.mass_pos_of_actual_gain',
    'TuranUniversality.StructuralThree.ProtectedActiveRigidity.actual_rigidity_of_positive_gain',
    'TuranUniversality.StructuralThree.ProtectedPayload',
    'TuranUniversality.StructuralThree.ProtectedPayload.coefficient',
    'TuranUniversality.StructuralThree.ProtectedPayload.contribution',
    'TuranUniversality.StructuralThree.ProtectedPayload.coefficient_nonneg',
    'TuranUniversality.StructuralThree.ProtectedPayload.contribution_nonneg',
    'TuranUniversality.StructuralThree.ProtectedPayload.scaled_edgePolynomial',
    'TuranUniversality.StructuralThree.ProtectedPayload.scaled_mass',
    'TuranUniversality.StructuralThree.ProtectedPayload.ofInnerGraph',
    'TuranUniversality.StructuralThree.ProtectedPayload.ofInnerGraph_graph',
    'TuranUniversality.StructuralThree.ProtectedPayload.ofInnerGraph_weights',
    'TuranUniversality.StructuralThree.ProtectedPayload.ofInnerGraph_coefficient',
    'TuranUniversality.StructuralThree.ProtectedPayload.ofInnerGraph_contribution',
    'TuranUniversality.StructuralThree.ProtectedPayload.coarseScore',
    'TuranUniversality.StructuralThree.ProtectedPayload.expected_coarse_score',
    'TuranUniversality.StructuralThree.RandomClone.mass_eq_innerMass',
    'TuranUniversality.StructuralThree.RandomClone.actual_inner_factorization',
    'TuranUniversality.StructuralThree.RandomClone.actual_inner_eq_zero_of_mass_zero',
    'TuranUniversality.StructuralThree.RandomClone.expected_score_with_inner',
    'TuranUniversality.StructuralThree.RandomClone.expected_score_with_payload',
    'TuranUniversality.StructuralThree.ProtectedPayloadGraph.union',
    'TuranUniversality.StructuralThree.ProtectedPayloadGraph.union_edges',
    'TuranUniversality.StructuralThree.ProtectedPayloadGraph.mem_union_edges',
    'TuranUniversality.StructuralThree.ProtectedPayloadGraph.edgePolynomial_union',
    'TuranUniversality.StructuralThree.ProtectedPayloadGraph.outer_inner_disjoint',
    'TuranUniversality.StructuralThree.ProtectedPayloadGraph.actual_edgePolynomial',
    'TuranUniversality.StructuralThree.ProtectedPayloadGraph.actual_score_factorization',
    'TuranUniversality.StructuralThree.ProtectedPayloadGraph.expected_actual_score',
    'TuranUniversality.StructuralThree.ProtectedPayloadGraph.endpointLaw_expected_actual_score',
    'TuranUniversality.StructuralThree.ProtectedPayloadGraph.endpointLaw_expected_payload_score',
    'TuranUniversality.StructuralThree.ProtectedRandomReduction.terminalScore',
    'TuranUniversality.StructuralThree.ProtectedRandomReduction.Certificate',
    'TuranUniversality.StructuralThree.ProtectedRandomReduction.exists_certificate',
    'TuranUniversality.StructuralThree.ProtectedRandomReduction.Certificate.mean_category',
    'TuranUniversality.StructuralThree.ProtectedRandomReduction.Certificate.category_deficit',
    'TuranUniversality.StructuralThree.ProtectedRandomReduction.Certificate.active_cubic_deficit',
    'TuranUniversality.StructuralThree.ProtectedRandomReduction.Certificate.score_le',
    'TuranUniversality.StructuralThree.ProtectedRandomReduction.exists_certificate_with_inner',
    'TuranUniversality.StructuralThree.ProtectedTerminalExpansion.pushforward_weights',
    'TuranUniversality.StructuralThree.ProtectedTerminalExpansion.outer_score',
    'TuranUniversality.StructuralThree.ProtectedTerminalExpansion.actual_score',
    'TuranUniversality.StructuralThree.ProtectedTerminalExpansion.positive_mixed_legal',
    'TuranUniversality.StructuralThree.ProtectedTerminalExpansion.certificate_actual_terminals',
    'TuranUniversality.StructuralThree.ProtectedTerminalExpansion.expected_score_le_of_actual_bound',
    'TuranUniversality.StructuralThree.ProtectedTerminalExpansion.exists_actual_legal_reduction',
    'TuranUniversality.StructuralThree.ProtectedTerminalExpansion.exists_cleaned_actual_legal_reduction',
    'TuranUniversality.StructuralThree.ProtectedWeightExpansion.weights',
    'TuranUniversality.StructuralThree.ProtectedWeightExpansion.weights_mem',
    'TuranUniversality.StructuralThree.ProtectedWeightExpansion.weights_not_mem',
    'TuranUniversality.StructuralThree.ProtectedWeightExpansion.nonneg',
    'TuranUniversality.StructuralThree.ProtectedWeightExpansion.normalized_mass',
    'TuranUniversality.StructuralThree.ProtectedWeightExpansion.mass',
    'TuranUniversality.StructuralThree.ProtectedWeightExpansion.pooled_eq',
    'TuranUniversality.StructuralThree.ProtectedWeightExpansion.positive_support',
    'TuranUniversality.StructuralThree.ProtectedWeightExpansion.sum_weights',
    'TuranUniversality.StructuralThree.ProtectedWeightExpansion.probability',
    'TuranUniversality.StructuralThree.ProtectedWeightExpansion.normalized_weights',
    'TuranUniversality.StructuralThree.ProtectedWeightExpansion.erased',
    'TuranUniversality.StructuralThree.ProtectedWeightExpansion.inner_score',
    'TuranUniversality.StructuralThree.RandomClone.mass',
    'TuranUniversality.StructuralThree.RandomClone.weights',
    'TuranUniversality.StructuralThree.RandomClone.mass_nonneg',
    'TuranUniversality.StructuralThree.RandomClone.weights_self',
    'TuranUniversality.StructuralThree.RandomClone.weights_other',
    'TuranUniversality.StructuralThree.RandomClone.weights_outside',
    'TuranUniversality.StructuralThree.RandomClone.weights_nonneg',
    'TuranUniversality.StructuralThree.RandomClone.mass_weights',
    'TuranUniversality.StructuralThree.RandomClone.support_inside_singleton',
    'TuranUniversality.StructuralThree.RandomClone.weighted_coordinate',
    'TuranUniversality.StructuralThree.RandomClone.expected_coordinate',
    'TuranUniversality.StructuralThree.RandomClone.choice_weights_sum',
    'TuranUniversality.StructuralThree.RandomClone.choice_weights_nonneg',
    'TuranUniversality.StructuralThree.RandomClone.expected_category_mass',
    'TuranUniversality.StructuralThree.RandomClone.sum_weights',
    'TuranUniversality.StructuralThree.RandomClone.probabilityWeights',
    'TuranUniversality.StructuralThree.RandomClone.AtMostOne',
    'TuranUniversality.StructuralThree.RandomClone.atMostOne_of_pairUncovered',
    'TuranUniversality.StructuralThree.RandomClone.product_weights_no_endpoint',
    'TuranUniversality.StructuralThree.RandomClone.product_weights_one_endpoint',
    'TuranUniversality.StructuralThree.RandomClone.weighted_product',
    'TuranUniversality.StructuralThree.RandomClone.weighted_edgePolynomial',
    'TuranUniversality.StructuralThree.RandomClone.expected_edgePolynomial',
    'TuranUniversality.StructuralThree.RandomClone.inner_contribution_preserved',
    'TuranUniversality.StructuralThree.RandomClone.expected_total_score',
    'TuranUniversality.StructuralThree.RandomMergeArithmetic.probability_nonneg',
    'TuranUniversality.StructuralThree.RandomMergeArithmetic.probability_le_one',
    'TuranUniversality.StructuralThree.RandomMergeArithmetic.complementary_probability',
    'TuranUniversality.StructuralThree.RandomMergeArithmetic.active_cubic_identity',
    'TuranUniversality.StructuralThree.RandomMergeArithmetic.active_cubic_nondecreasing',
    'TuranUniversality.StructuralThree.RandomMergeArithmetic.active_gain_pos',
    'TuranUniversality.StructuralThree.RandomMergeArithmetic.active_gain_eq_zero_iff',
    'TuranUniversality.StructuralThree.RandomMergeArithmetic.upgraded_active_identity',
    'TuranUniversality.StructuralThree.RandomMergeArithmetic.upgraded_gain_nonneg',
    'TuranUniversality.StructuralThree.RandomMergeArithmetic.upgraded_gain_eq_zero_iff',
    'TuranUniversality.StructuralThree.RandomMergeArithmetic.upgraded_gain_quantitative',
    'TuranUniversality.StructuralThree.RandomMerge.weights',
    'TuranUniversality.StructuralThree.RandomMerge.weights_self',
    'TuranUniversality.StructuralThree.RandomMerge.weights_other',
    'TuranUniversality.StructuralThree.RandomMerge.weights_of_ne',
    'TuranUniversality.StructuralThree.RandomMerge.weights_nonneg',
    'TuranUniversality.StructuralThree.RandomMerge.weights_eq_add_sub',
    'TuranUniversality.StructuralThree.RandomMerge.weighted_coordinate',
    'TuranUniversality.StructuralThree.RandomMerge.expected_coordinate',
    'TuranUniversality.StructuralThree.RandomMerge.sum_weights',
    'TuranUniversality.StructuralThree.RandomMerge.probabilityWeights',
    'TuranUniversality.StructuralThree.RandomMerge.positiveSupport',
    'TuranUniversality.StructuralThree.RandomMerge.mem_positiveSupport',
    'TuranUniversality.StructuralThree.RandomMerge.positiveSupport_weights',
    'TuranUniversality.StructuralThree.RandomMerge.positiveSupport_card_lt',
    'TuranUniversality.StructuralThree.RandomMerge.expected_linear_statistic',
    'TuranUniversality.StructuralThree.RandomMerge.expected_category_mass',
    'TuranUniversality.StructuralThree.RandomMerge.PairUncovered',
    'TuranUniversality.StructuralThree.RandomMerge.pairUncovered_symm',
    'TuranUniversality.StructuralThree.RandomMerge.product_weights_keep',
    'TuranUniversality.StructuralThree.RandomMerge.product_weights_kill',
    'TuranUniversality.StructuralThree.RandomMerge.product_weights_unchanged',
    'TuranUniversality.StructuralThree.RandomMerge.weighted_product',
    'TuranUniversality.StructuralThree.RandomMerge.weighted_edgePolynomial',
    'TuranUniversality.StructuralThree.RandomMerge.expected_edgePolynomial',
    'TuranUniversality.StructuralThree.RandomReductionConvergence.expected_deficit_tendsto_zero',
    'TuranUniversality.StructuralThree.RandomReductionConvergence.badMass_tendsto_zero',
    'TuranUniversality.StructuralThree.RandomReductionConvergence.mass_tendsto_zero',
    'TuranUniversality.StructuralThree.RandomReductionConvergence.eventually_category_bounds',
    'TuranUniversality.StructuralThree.RandomReductionTransfer.mean',
    'TuranUniversality.StructuralThree.RandomReductionTransfer.mean_const',
    'TuranUniversality.StructuralThree.RandomReductionTransfer.mean_add',
    'TuranUniversality.StructuralThree.RandomReductionTransfer.mean_sub',
    'TuranUniversality.StructuralThree.RandomReductionTransfer.mean_mul',
    'TuranUniversality.StructuralThree.RandomReductionTransfer.mean_nonneg',
    'TuranUniversality.StructuralThree.RandomReductionTransfer.mean_mono',
    'TuranUniversality.StructuralThree.RandomReductionTransfer.mean_deficit',
    'TuranUniversality.StructuralThree.RandomReductionTransfer.linear_deficit',
    'TuranUniversality.StructuralThree.RandomReductionTransfer.mass_le_deficit',
    'TuranUniversality.StructuralThree.RandomReductionTransfer.badMass',
    'TuranUniversality.StructuralThree.RandomReductionTransfer.badMass_nonneg',
    'TuranUniversality.StructuralThree.RandomReductionTransfer.badMass_le_one',
    'TuranUniversality.StructuralThree.RandomReductionTransfer.badMass_mul_le_deficit',
    'TuranUniversality.StructuralThree.RandomReductionTransfer.badMass_le_deficit',
    'TuranUniversality.StructuralThree.RandomReductionTransfer.category_mean_bounds',
    'TuranUniversality.StructuralThree.RandomReductionTransfer.category_mean_bounds_of_deficit',
    'TuranUniversality.StructuralThree.RandomReductionTransfer.cube_mean_le',
    'TuranUniversality.StructuralThree.RandomReductionTransfer.cubic_deficit',
    'TuranUniversality.StructuralThree.RationalPolynomialData.lipschitzConstant',
    'TuranUniversality.StructuralThree.RationalPolynomialData.lipschitzConstant_nonneg',
    'TuranUniversality.StructuralThree.RationalPolynomialData.abs_prod_le_one',
    'TuranUniversality.StructuralThree.RationalPolynomialData.abs_prod_sub_prod_le',
    'TuranUniversality.StructuralThree.RationalPolynomialData.lipschitzConstant_cast',
    'TuranUniversality.StructuralThree.RationalPolynomialData.eval_sub_eval_abs_le',
    'TuranUniversality.StructuralThree.RationalPolynomialData.evalRat_cast',
    'TuranUniversality.StructuralThree.ScalarData.averageRootRat',
    'TuranUniversality.StructuralThree.ScalarData.averageWeightsRat',
    'TuranUniversality.StructuralThree.ScalarData.averageRootRat_cast',
    'TuranUniversality.StructuralThree.ScalarData.averageRootRat_eq_of_same_block',
    'TuranUniversality.StructuralThree.ScalarData.averageWeightsRat_cast',
    'TuranUniversality.StructuralThree.ScalarData.averageWeightsRat_nonneg',
    'TuranUniversality.StructuralThree.ScalarData.averageWeightsRat_blockConstant',
    'TuranUniversality.StructuralThree.ScalarData.averageWeightsRat_cast_sum',
    'TuranUniversality.StructuralThree.ScalarData.averageWeightsRat_sum',
    'TuranUniversality.StructuralThree.ScalarData.averageWeightsRat_cast_probability',
    'TuranUniversality.StructuralThree.ScalarData.jointPhi_le_averageWeightsRat',
    'TuranUniversality.StructuralThree.ScalarData.phiTerms_evalRat_le_averageWeightsRat',
    'TuranUniversality.StructuralThree.SaturatedPresentation.edgePolynomial_normalized',
    'TuranUniversality.StructuralThree.SaturatedPresentation.edgePolynomial_eq_normalized_sub_losses',
    'TuranUniversality.StructuralThree.SaturatedPresentation.edgePolynomial_le_normalized',
    'TuranUniversality.StructuralThree.SaturatedPresentation.edgePolynomial_le_innerLagrangian',
    'TuranUniversality.StructuralThree.ReducedDecodedMatching.matching_right_unique_of_reduced',
    'TuranUniversality.StructuralThree.ReducedDecodedMatching.anchor_pair_unique_of_reduced',
    'TuranUniversality.StructuralThree.FiniteDecoratedReduction.Certificate.score_le_of_reduced_bound',
    'TuranUniversality.StructuralThree.FiniteDecoratedReduction.Certificate.outer_le_of_reduced_bound',
    'TuranUniversality.StructuralThree.FiniteDecoratedReduction.Certificate.category_linear_deficit',
    'TuranUniversality.StructuralThree.FiniteDecoratedReduction.Certificate.category_mass_le_deficit',
    'TuranUniversality.StructuralThree.FiniteDecoratedReduction.Certificate.active_cubic_deficit',
    'TuranUniversality.StructuralThree.FiniteDecoratedReduction.Certificate.unmarked_outer_le',
    'TuranUniversality.StructuralThree.FiniteDecoratedReduction.lagrangian_le_of_reduced_bound',
    'TuranUniversality.StructuralThree.referenceRemainder',
    'TuranUniversality.StructuralThree.referenceErrorConstant',
    'TuranUniversality.StructuralThree.abs_referenceRemainder_le',
    'TuranUniversality.StructuralThree.ScalarData.referenceTypes',
    'TuranUniversality.StructuralThree.ScalarData.referenceRoots',
    'TuranUniversality.StructuralThree.ScalarData.referenceWeights',
    'TuranUniversality.StructuralThree.ScalarData.referenceTypes_nonneg',
    'TuranUniversality.StructuralThree.ScalarData.referenceRoots_nonneg',
    'TuranUniversality.StructuralThree.ScalarData.typeMass_referenceTypes',
    'TuranUniversality.StructuralThree.ScalarData.rootMass_referenceRoots',
    'TuranUniversality.StructuralThree.ScalarData.rootMass_referenceRoots_le_one',
    'TuranUniversality.StructuralThree.ScalarData.reference_probabilityWeights',
    'TuranUniversality.StructuralThree.ScalarData.referenceRoots_blockConstant',
    'TuranUniversality.StructuralThree.ScalarData.rootVariance_referenceRoots',
    'TuranUniversality.StructuralThree.ScalarData.centeredCubes_referenceRoots',
    'TuranUniversality.StructuralThree.ScalarData.moduleWeight_referenceRoots',
    'TuranUniversality.StructuralThree.ScalarData.moduleCorrection_referenceTypes',
    'TuranUniversality.StructuralThree.ScalarData.phi_reference_identity',
    'TuranUniversality.StructuralThree.ScalarData.abs_correction_reference_le',
    'TuranUniversality.StructuralThree.ScalarData.abs_phi_reference_sub_le',
    'TuranUniversality.StructuralThree.ScalarData.reference_lower',
    'TuranUniversality.StructuralThree.ScalarData.reference_improvement',
    'TuranUniversality.StructuralThree.ScalarData.coeffA_lt_reference',
    'TuranUniversality.StructuralThree.ScalarData.reference_lower_le_jointPhi_maximizer',
    'TuranUniversality.StructuralThree.ScalarData.reference_improvement_le_jointPhi_maximizer',
    'TuranUniversality.StructuralThree.ScalarData.coeffA_lt_jointPhi_maximizer',
    'TuranUniversality.StructuralThree.ScalarData.rootFiber',
    'TuranUniversality.StructuralThree.ScalarData.mem_rootFiber',
    'TuranUniversality.StructuralThree.ScalarData.blockMass',
    'TuranUniversality.StructuralThree.ScalarData.blockMean',
    'TuranUniversality.StructuralThree.ScalarData.averageRoots',
    'TuranUniversality.StructuralThree.ScalarData.averageRoots_eq_of_mem',
    'TuranUniversality.StructuralThree.ScalarData.averageRoots_blockConstant',
    'TuranUniversality.StructuralThree.ScalarData.sum_rootFiber',
    'TuranUniversality.StructuralThree.ScalarData.blockMass_averageRoots',
    'TuranUniversality.StructuralThree.ScalarData.rootMass_averageRoots',
    'TuranUniversality.StructuralThree.ScalarData.moduleWeight_averageRoots',
    'TuranUniversality.StructuralThree.ScalarData.correction_averageRoots',
    'TuranUniversality.StructuralThree.ScalarData.blockMass_nonneg',
    'TuranUniversality.StructuralThree.ScalarData.blockMass_le_rootMass',
    'TuranUniversality.StructuralThree.ScalarData.averageRoots_nonneg',
    'TuranUniversality.StructuralThree.ScalarData.blockMean_mul_card',
    'TuranUniversality.StructuralThree.ScalarData.sum_averageRoots_mul_sub',
    'TuranUniversality.StructuralThree.ScalarData.codeCoefficient_le_averageRoots',
    'TuranUniversality.StructuralThree.ScalarData.averagingDefect',
    'TuranUniversality.StructuralThree.ScalarData.averagingDefect_nonneg',
    'TuranUniversality.StructuralThree.ScalarData.root_triples_le_averageRoots_defect',
    'TuranUniversality.StructuralThree.ScalarData.root_triples_le_averageRoots',
    'TuranUniversality.StructuralThree.ScalarData.averagingDefect_pos',
    'TuranUniversality.StructuralThree.ScalarData.root_triples_lt_averageRoots',
    'TuranUniversality.StructuralThree.ScalarData.phi_le_averageRoots',
    'TuranUniversality.StructuralThree.ScalarData.phi_lt_averageRoots',
    'TuranUniversality.StructuralThree.ScalarData.blockConstant_of_phi_maximizer',
    'TuranUniversality.StructuralThree.ScalarData.jointPhi',
    'TuranUniversality.StructuralThree.ScalarData.continuous_jointPhi',
    'TuranUniversality.StructuralThree.ScalarData.exists_phi_maximizer',
    'TuranUniversality.StructuralThree.ScalarData.blockConstant_of_jointPhi_maximizer',
    'TuranUniversality.StructuralThree.ScalarData.exists_blockConstant_phi_maximizer',
    'TuranUniversality.StructuralThree.RootBlockUnion.blockLink',
    'TuranUniversality.StructuralThree.RootBlockUnion.mem_blockLink',
    'TuranUniversality.StructuralThree.RootBlockUnion.dataLink_subset_blockLink',
    'TuranUniversality.StructuralThree.RootBlockUnion.blockLink_uniform',
    'TuranUniversality.StructuralThree.RootBlockUnion.model',
    'TuranUniversality.StructuralThree.RootBlockUnion.model_rootTriples',
    'TuranUniversality.StructuralThree.RootBlockUnion.model_rootLink',
    'TuranUniversality.StructuralThree.RootBlockUnion.model_dataLink',
    'TuranUniversality.StructuralThree.RootBlockUnion.model_dataTriples',
    'TuranUniversality.StructuralThree.RootBlockUnion.model_edges_subset',
    'TuranUniversality.StructuralThree.RootBlockUnion.blockLink_model',
    'TuranUniversality.StructuralThree.RootBlockUnion.model_idempotent',
    'TuranUniversality.StructuralThree.RootBlockUnion.graph',
    'TuranUniversality.StructuralThree.RootBlockUnion.rootTriples_graph',
    'TuranUniversality.StructuralThree.RootBlockUnion.rootLink_graph',
    'TuranUniversality.StructuralThree.RootBlockUnion.dataLink_graph',
    'TuranUniversality.StructuralThree.RootBlockUnion.dataTriples_graph',
    'TuranUniversality.StructuralThree.RootBlockUnion.edges_subset_graph',
    'TuranUniversality.StructuralThree.RootBlockUnion.edgePolynomial_le',
    'TuranUniversality.StructuralThree.RootBlockUnion.graph_idempotent',
    'TuranUniversality.StructuralThree.RootBlockUnion.oneRoot_edge_iff',
    'TuranUniversality.StructuralThree.RootBlockUnion.BlockRelation',
    'TuranUniversality.StructuralThree.RootBlockUnion.blockRelation_graph',
    'TuranUniversality.StructuralThree.RootBlockUnion.blockRelation_graph_eq',
    'TuranUniversality.StructuralThree.RootBlockUnion.blockConnected_graph',
    'TuranUniversality.StructuralThree.RootBlockUnion.shadow_graph',
    'TuranUniversality.StructuralThree.RootBlockUnion.twoRoot_edge_iff',
    'TuranUniversality.StructuralThree.RootBlockUnion.codeCompatible_graph',
    'TuranUniversality.StructuralThree.RootBlockUnion.candidates_graph',
    'TuranUniversality.StructuralThree.RootBlockUnion.inner_edge_iff',
    'TuranUniversality.StructuralThree.RootBlockUnion.isOuter_graph_iff',
    'TuranUniversality.StructuralThree.ModuleData',
    'TuranUniversality.StructuralThree.ModuleData.correction',
    'TuranUniversality.StructuralThree.ScalarData',
    'TuranUniversality.StructuralThree.rootMass',
    'TuranUniversality.StructuralThree.typeMass',
    'TuranUniversality.StructuralThree.codePairs',
    'TuranUniversality.StructuralThree.codeCoefficient',
    'TuranUniversality.StructuralThree.commonCodePairs',
    'TuranUniversality.StructuralThree.commonCodeCoefficient',
    'TuranUniversality.StructuralThree.ambiguityCap',
    'TuranUniversality.StructuralThree.codeCoefficient_square_identity',
    'TuranUniversality.StructuralThree.codeCoefficient_le',
    'TuranUniversality.StructuralThree.commonCodePairs_subset',
    'TuranUniversality.StructuralThree.commonCodeCoefficient_le',
    'TuranUniversality.StructuralThree.commonCodeCoefficient_le_ambiguous',
    'TuranUniversality.StructuralThree.commonCodeCoefficient_le_cap',
    'TuranUniversality.StructuralThree.actual_ambiguous_rootLink_le_cap',
    'TuranUniversality.StructuralThree.root_triples_bound',
    'TuranUniversality.StructuralThree.ScalarData.moduleRoots',
    'TuranUniversality.StructuralThree.ScalarData.moduleWeight',
    'TuranUniversality.StructuralThree.ScalarData.correction',
    'TuranUniversality.StructuralThree.ScalarData.phi',
    'TuranUniversality.StructuralThree.ScalarData.BlockConstant',
    'TuranUniversality.StructuralThree.ScalarData.codeCoefficient_blockConstant',
    'TuranUniversality.StructuralThree.ScalarData.root_second_moment',
    'TuranUniversality.StructuralThree.ScalarData.codeCoefficient_centered',
    'TuranUniversality.StructuralThree.ScalarData.phi_centered_expansion',
    'TuranUniversality.StructuralThree.RootShadow.IsOuter',
    'TuranUniversality.StructuralThree.RootShadow.Adjacent',
    'TuranUniversality.StructuralThree.RootShadow.outerGraph',
    'TuranUniversality.StructuralThree.RootShadow.outerGraph_isOuter',
    'TuranUniversality.StructuralThree.RootShadow.outerGraph_edges_subset',
    'TuranUniversality.StructuralThree.RootShadow.adjacent_symm',
    'TuranUniversality.StructuralThree.RootShadow.adjacent_irrefl',
    'TuranUniversality.StructuralThree.RootShadow.adjacent_iff_pair_covered',
    'TuranUniversality.StructuralThree.RootShadow.adjacent_outerGraph_iff',
    'TuranUniversality.StructuralThree.RootShadowEndpointBridge.ShadowIndependent',
    'TuranUniversality.StructuralThree.RootShadowEndpointBridge.shadowIndependent_iff_atMostOne',
    'TuranUniversality.StructuralThree.RootedCleanedReduction.exists_positive_endpoint_certificate_of_root_shadow',
    'TuranUniversality.StructuralThree.RootedRandomReduction.dataVertices',
    'TuranUniversality.StructuralThree.RootedRandomReduction.inr_mem_dataVertices',
    'TuranUniversality.StructuralThree.RootedRandomReduction.inl_not_mem_dataVertices',
    'TuranUniversality.StructuralThree.RootedRandomReduction.ShadowReduced',
    'TuranUniversality.StructuralThree.RootedRandomReduction.reduced_iff_shadow',
    'TuranUniversality.StructuralThree.RootedRandomReduction.atMostOne_of_shadow_independent',
    'TuranUniversality.StructuralThree.RootedRandomReduction.atMostOne_iff_shadow_independent',
    'TuranUniversality.StructuralThree.RootedRandomReduction.certificate_roots_fixed',
    'TuranUniversality.StructuralThree.RootedRandomReduction.certificate_shadow_reduced',
    'TuranUniversality.StructuralThree.RootedRandomReduction.exists_shadow_reduced_ge',
    'TuranUniversality.StructuralThree.SaturatedPresentation.saturationLoss',
    'TuranUniversality.StructuralThree.SaturatedPresentation.saturationLoss_nonneg',
    'TuranUniversality.StructuralThree.SaturatedPresentation.edgePolynomial_eq_sub_losses',
    'TuranUniversality.StructuralThree.SaturatedPresentation.edgePolynomial_le_phi_add_inner_of_sublinks',
    'TuranUniversality.StructuralThree.SaturatedPresentation.zero_losses_of_score_eq',
    'TuranUniversality.StructuralThree.SaturatedPresentation.toRGraph_eq_of_score_eq',
    'TuranUniversality.StructuralThree.SimplexGrid.counts',
    'TuranUniversality.StructuralThree.SimplexGrid.weights',
    'TuranUniversality.StructuralThree.SimplexGrid.points',
    'TuranUniversality.StructuralThree.SimplexGrid.maximizer',
    'TuranUniversality.StructuralThree.SimplexGrid.mem_counts_iff',
    'TuranUniversality.StructuralThree.SimplexGrid.mem_points_iff',
    'TuranUniversality.StructuralThree.SimplexGrid.weights_mem_points',
    'TuranUniversality.StructuralThree.SimplexGrid.weights_nonneg',
    'TuranUniversality.StructuralThree.SimplexGrid.weights_sum',
    'TuranUniversality.StructuralThree.SimplexGrid.weights_probability',
    'TuranUniversality.StructuralThree.SimplexGrid.points_probability',
    'TuranUniversality.StructuralThree.SimplexGrid.counts_ne_nil',
    'TuranUniversality.StructuralThree.SimplexGrid.points_ne_nil',
    'TuranUniversality.StructuralThree.SimplexGrid.maximizer_mem_argmax',
    'TuranUniversality.StructuralThree.SimplexGrid.maximizer_mem',
    'TuranUniversality.StructuralThree.SimplexGrid.maximizer_probability',
    'TuranUniversality.StructuralThree.SimplexGrid.evalRat_le_maximizer',
    'TuranUniversality.StructuralThree.SimplexGrid.exists_near',
    'TuranUniversality.StructuralThree.sum_sq_pos_of_ne_zero',
    'TuranUniversality.StructuralThree.ScalarData.jointPhi_line_second_derivative_neg',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.ambiguousTag',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.graphWeights_eq_pathWeights',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.baseWeights_nonneg',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.subgraphScore',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.subgraphSlope',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.subgraphMarginal',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.subgraphScore_eq_value',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.hasDerivAt_subgraphScore',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.subgraph_euler',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.subgraphScore_mono',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.subgraphMarginal_mono',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.subgraphScore_completion',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.subgraphSlope_completion',
    'TuranUniversality.StructuralThree.PhysicalDeletionPolynomial.subgraphMarginal_completion',
    'TuranUniversality.RGraph.missing_product_le_loss',
    'TuranUniversality.RGraph.edge_mem_of_positive_of_zero_loss',
    'TuranUniversality.RGraph.edges_agree_on_positive_support',
    'TuranUniversality.RGraph.heavyMissingEdges',
    'TuranUniversality.RGraph.heavyMissingEdges_subset',
    'TuranUniversality.RGraph.heavy_missing_count_bound',
    'TuranUniversality.StructuralThree.ModuleData.timeLink',
    'TuranUniversality.StructuralThree.ModuleData.timeLink_subset',
    'TuranUniversality.StructuralThree.ModuleData.timeLink_uniform',
    'TuranUniversality.StructuralThree.ModuleData.timeLink_weight',
    'TuranUniversality.StructuralThree.ModuleData.timeLink_weight_le',
    'TuranUniversality.StructuralThree.StarForest',
    'TuranUniversality.StructuralThree.StarForest.recorded',
    'TuranUniversality.StructuralThree.StarForest.recordedPairs',
    'TuranUniversality.StructuralThree.StarForest.pairs',
    'TuranUniversality.StructuralThree.StarForest.defect',
    'TuranUniversality.StructuralThree.StarForest.defect_nonneg',
    'TuranUniversality.StructuralThree.StarForest.recorded_subset_product',
    'TuranUniversality.StructuralThree.StarForest.recordedPairs_subset_completePairs',
    'TuranUniversality.StructuralThree.StarForest.recordedPairs_uniform',
    'TuranUniversality.StructuralThree.StarForest.recordedPairs_subset',
    'TuranUniversality.StructuralThree.StarForest.pairs_subset',
    'TuranUniversality.StructuralThree.StarForest.pairs_uniform',
    'TuranUniversality.StructuralThree.StarForest.center_leaf_disjoint',
    'TuranUniversality.StructuralThree.StarForest.center_recorded_disjoint',
    'TuranUniversality.StructuralThree.StarForest.leaf_recorded_disjoint',
    'TuranUniversality.StructuralThree.StarForest.recordedPairs_weight',
    'TuranUniversality.StructuralThree.StarForest.center_second_moment',
    'TuranUniversality.StructuralThree.StarForest.leaf_cross_weight',
    'TuranUniversality.StructuralThree.StarForest.defect_identity',
    'TuranUniversality.StructuralThree.StarForest.pairs_weight',
    'TuranUniversality.StructuralThree.typePartition',
    'TuranUniversality.StructuralThree.mem_typePartition',
    'TuranUniversality.StructuralThree.sum_by_types',
    'TuranUniversality.StructuralThree.typeMass_mass',
    'TuranUniversality.StructuralThree.mass_nonneg',
    'TuranUniversality.StructuralThree.ScalarData.sum_moduleWeight',
    'TuranUniversality.StructuralThree.ScalarData.correction_eq_sum_roots',
    'TuranUniversality.StructuralThree.TypedModel.rootLink',
    'TuranUniversality.StructuralThree.TypedModel.declared',
    'TuranUniversality.StructuralThree.TypedModel.candidates_eq_singleton',
    'TuranUniversality.StructuralThree.SaturatedPresentation.model_declared',
    'TuranUniversality.Weighted.RootedModel.edges_subset_of_links',
    'TuranUniversality.Weighted.RootedModel.toRGraph_edges_mono',
    'TuranUniversality.StructuralThree.TypedModel.links',
    'TuranUniversality.StructuralThree.TypedModel.model',
    'TuranUniversality.StructuralThree.TypedModel.edgePolynomial',
    'TuranUniversality.StructuralThree.TypedModel.edges_subset',
    'TuranUniversality.StructuralThree.TypedModel.edgePolynomial_le',
)

# Identifier classes are copied from the repository's source-policy scanner.
ID_LETTER_LIKE = (
    r"\u03b1-\u03ba\u03bc-\u03c9\u0391-\u039f\u03a1-\u03a2\u03a4-\u03a9"
    r"\u03ca-\u03fb\u1f00-\u1ffe\u2100-\u214f\U0001d49c-\U0001d59f"
    r"\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u017f"
)
ID_FIRST = rf"A-Za-z_{ID_LETTER_LIKE}"
ID_REST = rf"{ID_FIRST}0-9'!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c"
NAME_COMPONENT = rf"(?:[{ID_FIRST}][{ID_REST}]*|«[^»\n]+»)"
NAME = re.compile(rf"{NAME_COMPONENT}(?:\.{NAME_COMPONENT})*")
MODIFIERS = "private|public|protected|noncomputable|unsafe|partial|nonrec|local|scoped"
COMMANDS = "namespace|section|end|mutual|theorem|lemma|def|abbrev|structure|inductive"
COMMAND = re.compile(
    rf"(?m)^[ \t]*(?P<modifiers>(?:(?:{MODIFIERS})\s+)*)"
    rf"(?P<command>{COMMANDS})(?![{ID_REST}.])"
)
DECLARATION_TOKEN = re.compile(
    rf"(?<![{ID_REST}.])(?:theorem|lemma|def|abbrev|structure|inductive)(?![{ID_REST}.])"
)
ANSI = re.compile(r"\x1b\[[0-?]*[ -/]*[@-~]")
AXIOM_RECORD = re.compile(
    r"'(?P<name>[^\n]*?)'\s+(?:depends on axioms:\s*\[(?P<axioms>[^\]]*)\]"
    r"|(?P<none>does not depend on any axioms))"
)


class AuditError(ValueError):
    pass


def require(condition: bool, message: str) -> None:
    if not condition:
        raise AuditError(message)


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def blank_range(chars: list[str], start: int, end: int) -> None:
    for i in range(start, end):
        if chars[i] not in "\r\n":
            chars[i] = " "


def code_only(text: str, *, mask_quoted_names: bool = True) -> str:
    """Offset-preserving masking adapted from check-lean-sources.py.

    Unterminated lexical forms are rejected. The optional unmasked-name view
    is used only after a declaration/scope keyword has been identified.
    """
    chars = list(text)
    i = 0
    while i < len(text):
        start = i
        if text.startswith("--", i):
            end = text.find("\n", i + 2)
            i = len(text) if end < 0 else end
        elif text.startswith("/-", i):
            i += 2
            depth = 1
            while depth and i < len(text):
                if text.startswith("/-", i):
                    depth += 1
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            require(depth == 0, "unterminated block comment")
        elif text[i] == "«":
            end = text.find("»", i + 1)
            require(end >= 0, "unterminated quoted identifier")
            i = end + 1
            if not mask_quoted_names:
                continue
        elif (opener := re.match(r'r(#+)"', text[i:])) is not None:
            terminator = '"' + opener.group(1)
            end = text.find(terminator, i + opener.end())
            require(end >= 0, "unterminated raw string")
            i = end + len(terminator)
        elif text[i] == '"':
            i += 1
            closed = False
            while i < len(text):
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i += 1
                    closed = True
                    break
                else:
                    i += 1
            require(closed, "unterminated string literal")
        else:
            i += 1
            continue
        blank_range(chars, start, min(i, len(chars)))
    return "".join(chars)


def without_attributes(keyword_code: str, name_code: str) -> tuple[str, str]:
    """Mask balanced attribute brackets, including attributes on several lines."""
    keywords, names = list(keyword_code), list(name_code)
    i = 0
    while i < len(keyword_code):
        if not keyword_code.startswith("@[", i):
            i += 1
            continue
        start = i
        i += 2
        depth = 1
        while depth and i < len(keyword_code):
            if keyword_code[i] == "[":
                depth += 1
            elif keyword_code[i] == "]":
                depth -= 1
            i += 1
        require(depth == 0, "unterminated attribute brackets")
        blank_range(keywords, start, i)
        blank_range(names, start, i)
    return "".join(keywords), "".join(names)


@dataclass
class Scope:
    kind: str
    label: str | None
    previous_namespace: str
    previous_public: bool
    line: int


def qualify(namespace: str, name: str) -> str:
    if name.startswith("_root_."):
        return name[len("_root_."):]
    return f"{namespace}.{name}" if namespace else name


def read_name(code: str, start: int, *, same_line: bool = False) -> tuple[str | None, int]:
    while start < len(code) and code[start] in (" \t" if same_line else " \t\r\n"):
        start += 1
    match = NAME.match(code, start)
    return (match.group(), match.start()) if match else (None, start)


def scan_source(text: str, relative: str) -> tuple[list[dict], list[dict]]:
    keywords, names = without_attributes(code_only(text), code_only(text, mask_quoted_names=False))
    namespace = ""
    public = re.match(r"\s*module(?![\w.])", keywords) is None
    scopes: list[Scope] = []
    entries, skipped = [], []
    consumed_declarations = set()
    for match in COMMAND.finditer(keywords):
        command = match.group("command")
        modifiers = match.group("modifiers").split()
        line = text.count("\n", 0, match.start("command")) + 1
        context = f"{relative}:{line}"
        require(not ({"public", "private"} <= set(modifiers)), f"{context}: conflicting visibility")
        if command in {"namespace", "section", "mutual"}:
            label, _ = read_name(names, match.end(), same_line=True)
            if command == "namespace":
                require(label is not None, f"{context}: namespace name missing")
            elif command == "mutual":
                require(label is None, f"{context}: unexpected mutual label")
            scopes.append(Scope(command, label, namespace, public, line))
            if command == "namespace":
                namespace = qualify(namespace, label)
            if "public" in modifiers:
                public = True
            elif "private" in modifiers:
                public = False
            continue
        if command == "end":
            label, _ = read_name(names, match.end(), same_line=True)
            require(bool(scopes), f"{context}: end without an opening scope")
            scope = scopes.pop()
            require(label is None or label == scope.label,
                    f"{context}: end {label!r} does not match {scope.kind} {scope.label!r}")
            namespace, public = scope.previous_namespace, scope.previous_public
            continue
        consumed_declarations.add(match.start("command"))
        name, name_offset = read_name(names, match.end())
        require(name is not None, f"{context}: {command} name missing or unsupported")
        entry = {"name": qualify(namespace, name), "kind": command,
                 "file": relative, "line": line,
                 "column": match.start("command") - text.rfind("\n", 0, match.start("command"))}
        require(not name.endswith("."), f"{context}: malformed declaration name")
        require(name_offset >= match.end(), f"{context}: invalid name offset")
        if "private" in modifiers or ("public" not in modifiers and not public):
            skipped.append({**entry, "reason": "private"})
        else:
            entries.append(entry)
    # A newly introduced wrapper/syntax form must not silently hide a declaration.
    for match in DECLARATION_TOKEN.finditer(keywords):
        require(match.start() in consumed_declarations,
                f"{relative}:{text.count(chr(10), 0, match.start()) + 1}: "
                f"unrecognized placement of declaration keyword {match.group()!r}")
    for scope in scopes:
        require(scope.kind == "section" and scope.label is None,
                f"{relative}:{scope.line}: unclosed {scope.kind} {scope.label!r}")
    return entries, skipped


def verify_baseline(names: set[str]) -> dict:
    require(len(BASELINE_NAMES) == BASELINE_COUNT and len(set(BASELINE_NAMES)) == BASELINE_COUNT,
            "embedded 1567-name baseline is invalid")
    missing = sorted(set(BASELINE_NAMES) - names)
    require(not missing, "old baseline declarations missing: " + ", ".join(missing))
    return {"count": BASELINE_COUNT, "covered": BASELINE_COUNT,
            "commit": BASELINE_COMMIT, "expected_sha256": BASELINE_EXPECTED_SHA256,
            "driver_sha256": BASELINE_DRIVER_SHA256,
            "names_sha256": digest(("\n".join(sorted(BASELINE_NAMES)) + "\n").encode()),
            "names": list(BASELINE_NAMES)}


def scan_tree(repo: Path) -> dict:
    source_dir = repo / SOURCE_SUBDIR
    require(source_dir.is_dir(), f"source directory missing: {source_dir}")
    paths = sorted(source_dir.rglob("*.lean"))
    require(bool(paths), "no StructuralThree source modules found")
    entries, skipped, modules = [], [], []
    for path in paths:
        require(not path.is_symlink(), f"source symlink refused: {path}")
        relative = path.relative_to(repo).as_posix()
        data = path.read_bytes()
        source_entries, source_skipped = scan_source(data.decode("utf-8"), relative)
        entries.extend(source_entries)
        skipped.extend(source_skipped)
        modules.append({"module": path.relative_to(repo).with_suffix("").as_posix().replace("/", "."),
                        "file": relative, "sha256": digest(data),
                        "declarations": len(source_entries), "private_declarations": len(source_skipped)})
    duplicates = [name for name, count in Counter(e["name"] for e in entries).items() if count > 1]
    require(not duplicates, "duplicate public names in sources: " + ", ".join(sorted(duplicates)))
    baseline = verify_baseline({e["name"] for e in entries})
    return {"schema_version": 1, "repo": str(repo.resolve()),
            "modules": len(modules), "declarations": len(entries),
            "theorems": sum(e["kind"] in {"theorem", "lemma"} for e in entries),
            "kind_counts": dict(sorted(Counter(e["kind"] for e in entries).items())),
            "entries": entries, "module_entries": modules, "skipped_private": skipped,
            "baseline": baseline, "allowed_axioms": sorted(ALLOWED_AXIOMS)}


def lean_driver(inventory: dict) -> str:
    lines = ["module", ""]
    lines.extend("public import " + m["module"] for m in inventory["module_entries"])
    lines += ["", "/-! Public declaration audit for all V5 StructuralThree source modules.",
              "Generated by prepare-v5-rooted-compiler-audit.py; preserves the 1567-name baseline.",
              "-/", ""]
    previous = None
    for entry in inventory["entries"]:
        if entry["file"] != previous:
            lines += ["", "-- " + entry["file"]]
            previous = entry["file"]
        lines.append("#print axioms " + entry["name"])
    return "\n".join(lines) + "\n"


def atomic_write(path: Path, text: str) -> None:
    require(path.parent.is_dir(), f"output directory missing: {path.parent}")
    temporary = path.with_name(path.name + ".tmp")
    require(not temporary.exists(), f"refusing to replace an existing temporary file: {temporary}")
    try:
        temporary.write_text(text, encoding="utf-8")
        temporary.replace(path)
    finally:
        if temporary.exists():
            temporary.unlink()


def generate(args: argparse.Namespace) -> None:
    inventory = scan_tree(args.repo)
    driver = lean_driver(inventory)
    inventory["driver"] = {"file": str(args.lean.resolve()), "sha256": digest(driver.encode())}
    inventory["generator_sha256"] = digest(Path(__file__).read_bytes())
    # Both outputs are prepared only after all lexical/baseline checks pass.
    atomic_write(args.lean, driver)
    atomic_write(args.expected, json.dumps(inventory, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps({"status": "generated", "modules": inventory["modules"],
                      "declarations": inventory["declarations"], "theorems": inventory["theorems"],
                      "kind_counts": inventory["kind_counts"], "baseline_covered": BASELINE_COUNT,
                      "lean": str(args.lean), "expected": str(args.expected)}, indent=2))


def parse_log(text: str) -> list[dict]:
    clean = ANSI.sub("", text)
    require(re.search(r"(^|\n).*\berror:", clean) is None, "Lean log contains an error")
    records = []
    for match in AXIOM_RECORD.finditer(clean):
        axioms = [] if match.group("none") else [x.strip() for x in match.group("axioms").split(",") if x.strip()]
        require(len(axioms) == len(set(axioms)), f"duplicate axiom in record for {match.group('name')}")
        records.append({"name": match.group("name"), "axioms": sorted(axioms)})
    require(bool(records), "no #print axioms records found in log")
    return records


def verify_records(entries: list[dict], records: list[dict]) -> dict:
    expected_names = {entry["name"] for entry in entries}
    require(len(expected_names) == len(entries), "duplicate names in expected inventory")
    counts = Counter(record["name"] for record in records)
    missing = sorted(expected_names - set(counts))
    unexpected = sorted(set(counts) - expected_names)
    duplicates = sorted(name for name, count in counts.items() if count != 1)
    bad_axioms = [{"name": r["name"], "axioms": sorted(set(r["axioms"]) - ALLOWED_AXIOMS)}
                  for r in records if not set(r["axioms"]) <= ALLOWED_AXIOMS]
    require(not (missing or unexpected or duplicates or bad_axioms),
            json.dumps({"missing": missing, "unexpected": unexpected,
                        "duplicates": duplicates, "nonstandard_axioms": bad_axioms}, ensure_ascii=False))
    return {"expected": len(expected_names), "observed": len(records),
            "all_covered_once": True, "standard_axioms_only": True,
            "axiom_set_counts": dict(sorted(Counter(", ".join(r["axioms"]) or "none" for r in records).items()))}


def check(args: argparse.Namespace) -> None:
    expected_bytes = args.expected.read_bytes()
    inventory = json.loads(expected_bytes)
    require(inventory.get("schema_version") == 1, "unsupported inventory schema")
    require(inventory.get("generator_sha256") == digest(Path(__file__).read_bytes()),
            "audit generator changed since inventory generation")
    current = scan_tree(args.repo)
    for key in ("modules", "declarations", "theorems", "kind_counts", "entries", "module_entries", "skipped_private"):
        require(current[key] == inventory[key], f"sources changed since generation: {key}")
    require(inventory["baseline"] == current["baseline"], "baseline metadata differs from the fixed 1567 names")
    require(inventory["allowed_axioms"] == sorted(ALLOWED_AXIOMS), "allowed-axiom list was changed")
    driver = Path(inventory["driver"]["file"])
    require(digest(driver.read_bytes()) == inventory["driver"]["sha256"], "audit driver changed since generation")
    require(driver.read_text() == lean_driver(inventory), "driver does not match all inventoried declarations")
    log_bytes = args.log.read_bytes()
    records = parse_log(log_bytes.decode("utf-8"))
    result = {"status": "passed", **verify_records(inventory["entries"], records),
              "modules": inventory["modules"], "theorems": inventory["theorems"],
              "baseline_covered": verify_baseline({r["name"] for r in records})["covered"],
              "expected_sha256": digest(expected_bytes), "log_sha256": digest(log_bytes),
              "source_hashes_verified": True, "driver_hash_verified": True,
              "warning_lines": sum("warning:" in line for line in log_bytes.decode("utf-8").splitlines())}
    if args.result is not None:
        atomic_write(args.result, json.dumps(result, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps(result, ensure_ascii=False, indent=2))


def selftest() -> None:
    sample = '''module
/- namespace False /- theorem nested : True := trivial -/ end False -/
@[expose] public section
namespace Outer.Inner
section Parameters
@[simp] theorem alpha' : True := by trivial
private
theorem hidden : True := by trivial
@[simp,
  local_instance]
noncomputable def visible : String := r##"theorem fake : False\nnamespace Bad"##
def ordinary : String := "escaped \\" theorem fake2"
structure Box where
  value : Nat
inductive Choice where
  | left
abbrev «odd name» := Nat
end Parameters
namespace Child
lemma beta : True := by trivial
theorem _root_.Global.explicit : True := by trivial
end Child
end Outer.Inner
def outside := 0
'''
    entries, skipped = scan_source(sample, "selftest.lean")
    actual = {e["name"] for e in entries}
    wanted = {"Outer.Inner.alpha'", "Outer.Inner.visible", "Outer.Inner.ordinary", "Outer.Inner.Box",
              "Outer.Inner.Choice", "Outer.Inner.«odd name»", "Outer.Inner.Child.beta",
              "Global.explicit", "outside"}
    require(actual == wanted, f"lexer/scope self-test failed: {actual ^ wanted}")
    require([e["name"] for e in skipped] == ["Outer.Inner.hidden"], "private-modifier self-test failed")
    require(len(code_only(sample)) == len(sample), "masking changed offsets")
    for broken in ("module\npublic section\nnamespace N\nend Wrong\n",
                   "module\npublic section\nset_option x true in theorem hidden : True := by trivial\n",
                   "/- unterminated"):
        try:
            scan_source(broken, "broken.lean")
        except AuditError:
            pass
        else:
            raise AuditError("malformed/unsupported source was silently accepted")
    records = parse_log("'Outer.alpha\'' depends on axioms: [propext,\n Classical.choice, Quot.sound]\n"
                        "'Empty' does not depend on any axioms\n")
    verify_records([{"name": "Outer.alpha'"}, {"name": "Empty"}], records)
    for bad in (records[:-1], records + records[:1], [{"name": "Outer.alpha'", "axioms": ["sorryAx"]}, records[1]]):
        try:
            verify_records([{"name": "Outer.alpha'"}, {"name": "Empty"}], bad)
        except AuditError:
            pass
        else:
            raise AuditError("invalid log coverage/trust was silently accepted")
    verify_baseline(set(BASELINE_NAMES))
    try:
        verify_baseline(set(BASELINE_NAMES[1:]))
    except AuditError:
        pass
    else:
        raise AuditError("baseline omission was silently accepted")
    print("Self-tests passed: masking, namespaces/sections, visibility, names, log coverage, trust, and 1567-name baseline.")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("selftest", help="run in-memory scanner/checker tests; write no outputs")
    for command in ("generate", "check"):
        sub = commands.add_parser(command)
        sub.add_argument("--repo", type=Path, default=DEFAULT_REPO)
        sub.add_argument("--expected", type=Path, default=RUNTIME / "v5-rooted-compiler-audit-expected.json")
        if command == "generate":
            sub.add_argument("--lean", type=Path, default=DEFAULT_REPO / "V5ThreeAxioms.lean")
        else:
            sub.add_argument("--log", type=Path, required=True)
            sub.add_argument("--result", type=Path)
    args = parser.parse_args()
    try:
        if args.command == "selftest":
            selftest()
        elif args.command == "generate":
            generate(args)
        else:
            check(args)
    except (AuditError, OSError, UnicodeError, json.JSONDecodeError) as error:
        print(f"AUDIT FAILED: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
