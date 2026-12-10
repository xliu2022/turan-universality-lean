module

public import TuranUniversality.StructuralThree.RootedCanonicalReduction
public import TuranUniversality.StructuralThree.RootedCanonicalDensity
public import TuranUniversality.StructuralThree.RootedCompleteCanonical
public import TuranUniversality.StructuralThree.RootedCanonicalPresentation

@[expose] public section

/-! # Ordinary output-free graphs reach actual normalized reduced models

An arbitrary graph avoiding the computed canonical family need not itself
be canonical. Actual finite weight compression instead gives pair-covered
positive support, which admits a legal partial rooting. The canonical
weighted reducer then yields a full normalized reduced graph of at least
the original score, preserving the inner graph of its legal presentation.

Thus a terminal estimate applies to every ordinary output-free graph and
to its ordinary Turan density. Conversely, any actual normalized reduced
weighted graph gives a density lower bound. Strict density excess has a
genuine normalized reduced witness, without any nonempty-edge premise on
the supplied catalogue or on the computed output family.
-/

namespace TuranUniversality.StructuralThree.RootedFreeReduction

open PartialRootedPresentations RootedCanonicalClass RootedGraphSplit DecodedGuardedPatterns
  RootedCanonicalReduction RootedOrdinaryLagrangian

universe u v w t s
variable {Roots : Type u} {V : Type v} {DType : Type w} {Kind : Type t} {Block : Type s}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kind] [DecidableEq Kind] [DecidableEq Block]
  [Fintype V] [DecidableEq V] [Fintype DType] [DecidableEq DType]

/-- The actual compressed support is legal before the normalized reducer
is applied; the final quotient has at most the original number of vertices. -/
theorem exists_normalized_reduced {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G : RGraph V 3)
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (hfree : familyFree (RootedCompleteCanonical.family P E payload block L) G)
    (x : V → ℝ) (hx : ProbabilityWeights x) :
    ∃ (D : FiniteGraph 3) (μ : Rooting Roots (Fin D.1))
      (K : RGraph (Roots ⊕ Data μ) 3) (z : Roots ⊕ Data μ → ℝ),
      D.1 ≤ Fintype.card V ∧
      RootedGraphPatterns.Free (RootedCompleteCompiler.family P E payload block L) (graph D.2 μ) ∧
      inner K = inner (graph D.2 μ) ∧
      NormalizedReduced (RootedCompleteCompiler.family P E payload block L) E block K z ∧
      (∀ a, μ.val a = none → z (Sum.inl a) = 0) ∧
      G.edgePolynomial x ≤ K.edgePolynomial z := by
  classical
  obtain ⟨y, hy, hxy, _, hlegal⟩ :=
    RootedCanonicalDensity.exists_admissible_compression
      (RootedCompleteCompiler.family P E payload block L) _ le_rfl G hfree x hx
  obtain ⟨D, μ, K, z, hD, hf, hi, hN, hzero, hscore⟩ :=
    RootedCanonicalReduction.exists_normalized_reduced_of_canonical P E payload block L
      (G.supportGraph y) hpos (Canonical.of_admits hlegal)
      (fun v => y v.val) (support_probability y hy)
  have hcard : Fintype.card (WeightVertex y) ≤ Fintype.card V :=
    Fintype.card_subtype_le _
  rw [G.supportGraph_polynomial] at hscore
  exact ⟨D, μ, K, z, hD.trans hcard, hf, hi, hN, hzero, hxy.trans hscore⟩

/-- A terminal bound controls every ordinary free graph, without assuming
the original graph itself belongs to the canonical class. -/
theorem score_le_of_normalized_reduced_bound {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G : RGraph V 3)
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (hfree : familyFree (RootedCompleteCanonical.family P E payload block L) G)
    (x : V → ℝ) (hx : ProbabilityWeights x) (B : ℝ)
    (hB : ∀ (Data : Type) [Fintype Data] [DecidableEq Data]
      (K : RGraph (Roots ⊕ Data) 3) (z : Roots ⊕ Data → ℝ),
      NormalizedReduced (RootedCompleteCompiler.family P E payload block L) E block K z →
        K.edgePolynomial z ≤ B) :
    G.edgePolynomial x ≤ B := by
  obtain ⟨D, μ, K, z, _, _, _, hN, _, hscore⟩ :=
    exists_normalized_reduced P E payload block L G hpos hfree x hx
  exact hscore.trans (hB (Data μ) K z hN)

theorem lagrangian_le_of_normalized_reduced_bound {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G : RGraph V 3)
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (hfree : familyFree (RootedCompleteCanonical.family P E payload block L) G)
    (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ (Data : Type) [Fintype Data] [DecidableEq Data]
      (K : RGraph (Roots ⊕ Data) 3) (z : Roots ⊕ Data → ℝ),
      NormalizedReduced (RootedCompleteCompiler.family P E payload block L) E block K z →
        K.edgePolynomial z ≤ B) :
    G.lagrangian ≤ 6 * B := by
  apply (G.lagrangian_le_iff (mul_nonneg (by norm_num) hB0)).mpr
  intro x hx
  change 6 * G.edgePolynomial x ≤ 6 * B
  exact mul_le_mul_of_nonneg_left
    (score_le_of_normalized_reduced_bound P E payload block L G hpos hfree x hx B hB)
    (by norm_num)

/-- The base-class supremum and the proved direct density transfer give
the ordinary density upper bound even in degenerate output cases. -/
theorem density_le_of_normalized_reduced_bound {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block))
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ (Data : Type) [Fintype Data] [DecidableEq Data]
      (K : RGraph (Roots ⊕ Data) 3) (z : Roots ⊕ Data → ℝ),
      NormalizedReduced (RootedCompleteCompiler.family P E payload block L) E block K z →
        K.edgePolynomial z ≤ B) :
    familyTuranDensity (RootedCompleteCanonical.family P E payload block L) ≤ 6 * B := by
  rw [RootedCompleteCanonical.family, RootedCanonicalDensity.density_cutoff_eq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 6)
  apply classLagrangian_le_of_bound _ B hB0
  intro m G x hG hx
  exact RootedCanonicalReduction.score_le_of_normalized_reduced_bound
    P E payload block L G hpos (Canonical.of_admits hG) x hx B hB

/-- Every actual normalized reduced weighted graph gives the ordinary
density lower bound, via its legal full rooting and ordinary blowups. -/
theorem normalized_reduced_score_le_density {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (K : RGraph (Roots ⊕ DType) 3)
    (z : Roots ⊕ DType → ℝ)
    (hN : NormalizedReduced (RootedCompleteCompiler.family P E payload block L) E block K z) :
    6 * K.edgePolynomial z ≤ familyTuranDensity (RootedCompleteCanonical.family P E payload block L) := by
  obtain ⟨hf, _, _, hz, _⟩ := hN
  have hcan := RootedCanonicalPresentation.canonical_of_rooted_free
    (RootedCompleteCompiler.family P E payload block L) K hf
  have hhom : familyHomFree (RootedCompleteCanonical.family P E payload block L) K :=
    RootedCanonicalFamily.canonical_familyHomFree _ _ K hcan
  exact familyTuranDensity_lower_of_homFree _ K hhom z hz

/-- A proved terminal upper bound and one actual terminal attaining it
identify the ordinary density exactly. The witness implies nonnegativity. -/
theorem density_eq_of_normalized_reduced_maximum {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block))
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q) (B : ℝ)
    (hB : ∀ (Data : Type) [Fintype Data] [DecidableEq Data]
      (K : RGraph (Roots ⊕ Data) 3) (z : Roots ⊕ Data → ℝ),
      NormalizedReduced (RootedCompleteCompiler.family P E payload block L) E block K z →
        K.edgePolynomial z ≤ B)
    (K : RGraph (Roots ⊕ DType) 3) (z : Roots ⊕ DType → ℝ)
    (hN : NormalizedReduced (RootedCompleteCompiler.family P E payload block L) E block K z)
    (hscore : K.edgePolynomial z = B) :
    familyTuranDensity (RootedCompleteCanonical.family P E payload block L) = 6 * B := by
  have hB0 : 0 ≤ B := hscore ▸ K.edgePolynomial_nonneg hN.2.2.2.1.1
  apply le_antisymm (density_le_of_normalized_reduced_bound P E payload block L hpos B hB0 hB)
  rw [← hscore]
  exact normalized_reduced_score_le_density P E payload block L K z hN

/-- Strict ordinary density excess is witnessed by an actual full
normalized reduced model. No nonempty-edge condition is needed. -/
theorem lt_density_iff_normalized_reduced {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block))
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q) (b : ℝ) (hb : 0 ≤ b) :
    6 * b < familyTuranDensity (RootedCompleteCanonical.family P E payload block L) ↔
      ∃ (m : ℕ) (μ : Rooting Roots (Fin m)) (K : RGraph (Roots ⊕ Data μ) 3)
        (z : Roots ⊕ Data μ → ℝ),
        NormalizedReduced (RootedCompleteCompiler.family P E payload block L) E block K z ∧
        b < K.edgePolynomial z := by
  constructor
  · intro h
    obtain ⟨m, G, x, hG, hx, hscore⟩ :=
      (RootedCanonicalDensity.lt_density_iff
        (RootedCompleteCompiler.family P E payload block L) _ le_rfl b hb).mp h
    obtain ⟨D, μ, K, z, _, _, _, hN, _, hfinal⟩ :=
      RootedCanonicalReduction.exists_normalized_reduced_of_canonical P E payload block L
        G hpos (Canonical.of_admits hG) x hx
    exact ⟨D.1, μ, K, z, hN, hscore.trans_le hfinal⟩
  · rintro ⟨m, μ, K, z, hN, hscore⟩
    exact (mul_lt_mul_of_pos_left hscore (by norm_num : (0 : ℝ) < 6)).trans_le
      (normalized_reduced_score_le_density P E payload block L K z hN)

end TuranUniversality.StructuralThree.RootedFreeReduction
