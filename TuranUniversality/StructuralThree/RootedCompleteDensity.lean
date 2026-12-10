module

public import TuranUniversality.StructuralThree.RootedCompleteCanonical
public import TuranUniversality.StructuralThree.RootedCanonicalDensity
public import TuranUniversality.StructuralThree.RootedWeightedSupremum

@[expose] public section

/-! # Ordinary density equals the supremum of actual complete legal models

All inputs are finite graphs, a code table and a supplied positive rule list.
The output is the actual computed ordinary canonical forbidden family. Its
ordinary Turan density equals six times the supremum of the edge polynomials
of actual complete semantic models and all real probability weights.

The supremum is defined from those graphs and conditions, not postulated as
the manuscript's numerical formula. Identifying it with that formula and
building the machine-specific input data remain separate obligations.
-/

namespace TuranUniversality.StructuralThree.RootedCompleteDensity

open DecodedGuardedPatterns DecodedIdentificationFamilies RootedGraphSplit

universe u v w t s
variable {Roots : Type u} {Kind : Type v} {Block : Type w} {V : Type t} {Data : Type s}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kind] [DecidableEq Kind] [DecidableEq Block]

/-- Actual complete models, on precisely numbered finite data carriers. -/
def modelWeightedValues {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) : Set ℝ :=
  insert 0 {z | ∃ (m : ℕ) (H : RGraph (Roots ⊕ Fin m) 3)
    (x : Roots ⊕ Fin m → ℝ),
    DecodedModelNormalization.IsModel P E payload block (expand L)
      (outer H) (inner H) (endpointData H) ∧
    ProbabilityWeights x ∧ z = H.edgePolynomial x}

/-- The source graph compiler exactly characterizes the weighted semantic
models, without further inner-freeness or endpoint assumptions. -/
theorem modelWeightedValues_eq {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block))
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q) :
    modelWeightedValues P E payload block L =
      RootedWeightedSupremum.weightedValues (RootedCompleteCompiler.family P E payload block L) := by
  ext z
  constructor
  · rintro (rfl | ⟨m, H, x, hH, hx, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨m, H, x, (RootedCompleteCompiler.model_iff P E payload block L H hpos).mpr hH,
        hx, rfl⟩
  · rintro (rfl | ⟨m, H, x, hH, hx, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨m, H, x, (RootedCompleteCompiler.model_iff P E payload block L H hpos).mp hH,
        hx, rfl⟩

theorem modelWeightedValues_nonempty {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) : (modelWeightedValues P E payload block L).Nonempty :=
  ⟨0, Or.inl rfl⟩

theorem modelWeightedValues_bddAbove {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block))
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q) :
    BddAbove (modelWeightedValues P E payload block L) := by
  rw [modelWeightedValues_eq P E payload block L hpos]
  exact RootedWeightedSupremum.weightedValues_bddAbove _

/-- The actual unnormalized weighted supremum of complete legal models. -/
noncomputable def modelSupremum {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) : ℝ :=
  sSup (modelWeightedValues P E payload block L)

theorem modelSupremum_eq_classLagrangian {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block))
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q) :
    modelSupremum P E payload block L =
      RootedOrdinaryLagrangian.classLagrangian (RootedCompleteCompiler.family P E payload block L) := by
  rw [modelSupremum, modelWeightedValues_eq P E payload block L hpos]
  exact RootedWeightedSupremum.supremum_eq_classLagrangian _

theorem modelSupremum_nonneg {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block))
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q) :
    0 ≤ modelSupremum P E payload block L := by
  rw [modelSupremum_eq_classLagrangian P E payload block L hpos]
  exact RootedOrdinaryLagrangian.classLagrangian_nonneg _

theorem modelSupremum_le_one_sixth {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block))
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q) :
    modelSupremum P E payload block L ≤ 1 / 6 := by
  rw [modelSupremum_eq_classLagrangian P E payload block L hpos]
  exact RootedOrdinaryLagrangian.classLagrangian_le_one_sixth _

/-- The full ordinary density transfer for the supplied complete grammar. -/
theorem density_eq {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block))
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q) :
    familyTuranDensity (RootedCompleteCanonical.family P E payload block L) =
      6 * modelSupremum P E payload block L := by
  rw [modelSupremum_eq_classLagrangian P E payload block L hpos]
  exact RootedCanonicalDensity.density_cutoff_eq _

/-- This bound applies to all ordinary output-free graphs. They do not
need to come with an externally supplied canonical presentation. -/
theorem free_polynomial_le [Fintype V] [DecidableEq V] {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block))
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (G : RGraph V 3) (hG : familyFree (RootedCompleteCanonical.family P E payload block L) G)
    (x : V → ℝ) (hx : ProbabilityWeights x) :
    G.edgePolynomial x ≤ modelSupremum P E payload block L := by
  rw [modelSupremum_eq_classLagrangian P E payload block L hpos]
  exact RootedCanonicalDensity.free_polynomial_le _ _ le_rfl G hG x hx

theorem free_lagrangian_le [Fintype V] [DecidableEq V] {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block))
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (G : RGraph V 3) (hG : familyFree (RootedCompleteCanonical.family P E payload block L) G) :
    G.lagrangian ≤ 6 * modelSupremum P E payload block L := by
  rw [modelSupremum_eq_classLagrangian P E payload block L hpos]
  exact RootedCanonicalDensity.free_lagrangian_le _ _ le_rfl G hG

/-- Every finite data carrier is covered; numbering is an exact relabeling. -/
theorem model_polynomial_le [Fintype Data] [DecidableEq Data] {n : ℕ}
    (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block))
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (H : RGraph (Roots ⊕ Data) 3)
    (hH : DecodedModelNormalization.IsModel P E payload block (expand L)
      (outer H) (inner H) (endpointData H))
    (x : Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) :
    H.edgePolynomial x ≤ modelSupremum P E payload block L := by
  rw [modelSupremum_eq_classLagrangian P E payload block L hpos]
  exact RootedOrdinaryLagrangian.polynomial_le_classLagrangian _ H
    (RootedCanonicalPresentation.rooted_free_admits _ H
      ((RootedCompleteCompiler.model_iff P E payload block L H hpos).mpr hH)) x hx

theorem lt_modelSupremum_iff {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block))
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q) (b : ℝ) (hb : 0 ≤ b) :
    b < modelSupremum P E payload block L ↔
      ∃ (m : ℕ) (H : RGraph (Roots ⊕ Fin m) 3) (x : Roots ⊕ Fin m → ℝ),
        DecodedModelNormalization.IsModel P E payload block (expand L)
          (outer H) (inner H) (endpointData H) ∧
        ProbabilityWeights x ∧ b < H.edgePolynomial x := by
  rw [modelSupremum, lt_csSup_iff (modelWeightedValues_bddAbove P E payload block L hpos)
    (modelWeightedValues_nonempty P E payload block L)]
  constructor
  · rintro ⟨z, hz, hlt⟩
    rcases hz with rfl | ⟨m, H, x, hH, hx, rfl⟩
    · exact ((not_lt_of_ge hb) hlt).elim
    · exact ⟨m, H, x, hH, hx, hlt⟩
  · rintro ⟨m, H, x, hH, hx, hlt⟩
    exact ⟨_, Or.inr ⟨m, H, x, hH, hx, rfl⟩, hlt⟩

/-- Strict ordinary-density excess is witnessed by an actual finite
complete legal model with real probability weights. -/
theorem lt_density_iff_exists_model {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block))
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q) (b : ℝ) (hb : 0 ≤ b) :
    6 * b < familyTuranDensity (RootedCompleteCanonical.family P E payload block L) ↔
      ∃ (m : ℕ) (H : RGraph (Roots ⊕ Fin m) 3) (x : Roots ⊕ Fin m → ℝ),
        DecodedModelNormalization.IsModel P E payload block (expand L)
          (outer H) (inner H) (endpointData H) ∧
        ProbabilityWeights x ∧ b < H.edgePolynomial x := by
  rw [density_eq P E payload block L hpos, ← lt_modelSupremum_iff P E payload block L hpos b hb]
  constructor <;> intro h <;> linarith

end TuranUniversality.StructuralThree.RootedCompleteDensity
