module

public import TuranUniversality.StructuralThree.DecodedModelNormalization
public import TuranUniversality.StructuralThree.DecodedMatchingExtraction
public import TuranUniversality.Density.FamilyLower

@[expose] public section

/-! # Actual guarded graphs admit reduced decorated outer scores

The inner graph remains a separate fixed decoration. The finite randomized
reduction pools its endpoints into at most one active position and covers
only the resulting positive data support. It does not make the original
inner vertices pair-covered in the root shadow.

The coefficient is computed from the original inner graph and its normalized
weights, and its ordinary Turan bound is proved from actual hom-freeness.
Code and block completion preserve the entire supplied decoded rule list.
-/

namespace TuranUniversality.StructuralThree.ProtectedReducedBridge

open scoped BigOperators
open DecodedGuardedPatterns DecodedPatternOperations

universe u v w t
variable {Roots : Type u} {Data : Type v}
  [Fintype Roots] [DecidableEq Roots] [Fintype Data] [DecidableEq Data]

/-- A terminal coarse weighting with the whole inner graph kept separately.
The `none` branch covers zero original inner mass without choosing a data point. -/
structure Terminal (G : RGraph (Roots ⊕ Data) 3) (U : Finset Data)
    (original : Roots ⊕ Data → ℝ) where
  weights : Roots ⊕ Data → ℝ
  active : Option Data
  probability : ProbabilityWeights weights
  reduced : FiniteDecoratedReduction.Reduced G RootedRandomReduction.dataVertices weights
  roots_fixed : ∀ i : Roots, weights (Sum.inl i) = original (Sum.inl i)
  active_mem : ∀ p, active = some p → p ∈ U
  single_endpoint : ∀ p ∈ U, active ≠ some p → weights (Sum.inr p) = 0

/-- The positive support of the coarse data weights, without the roots. -/
noncomputable def dataSupport (y : Roots ⊕ Data → ℝ) : Finset Data := by
  classical
  exact Finset.univ.filter fun a => 0 < y (Sum.inr a)

omit [Fintype Roots] [DecidableEq Roots] [DecidableEq Data] in
@[simp] theorem mem_dataSupport (y : Roots ⊕ Data → ℝ) (a : Data) :
    a ∈ dataSupport y ↔ 0 < y (Sum.inr a) := by
  classical
  simp [dataSupport]

namespace Terminal

variable {G : RGraph (Roots ⊕ Data) 3} {U : Finset Data}
  {original : Roots ⊕ Data → ℝ}

noncomputable def score (κ : ℝ) (T : Terminal G U original) : ℝ :=
  G.edgePolynomial T.weights +
    match T.active with
    | none => 0
    | some p => κ * (T.weights (Sum.inr p)) ^ 3

/-- Coverage is a consequence of the proved finite reduction, not a premise. -/
theorem covered (T : Terminal G U original) (hG : RootShadow.IsOuter G) :
    DecodedMatchingExtraction.Covered G (dataSupport T.weights) := by
  intro a ha b hb hab
  exact ((RootedRandomReduction.reduced_iff_shadow G hG T.weights).mp T.reduced)
    a b ((mem_dataSupport _ a).mp ha) ((mem_dataSupport _ b).mp hb) hab

theorem weights_zero_off_support (T : Terminal G U original) (a : Data)
    (ha : a ∉ dataSupport T.weights) : T.weights (Sum.inr a) = 0 := by
  exact le_antisymm (le_of_not_gt (fun h => ha ((mem_dataSupport _ a).mpr h)))
    (T.probability.1 (Sum.inr a))

end Terminal

variable {Kind : Type w} {Block : Type t}
  [Fintype Kind] [DecidableEq Kind] [DecidableEq Block]

/-- The actual unordered inner coefficient is bounded by the ordinary
singleton density, including zero inner mass. -/
theorem innerCoefficient_le_density {n : ℕ} (P : RGraph (Fin n) 3)
    (J : RGraph (Roots ⊕ Data) 3) (U : Finset Data)
    (hJ : ∀ e ∈ J.edges, e ⊆ U.image Sum.inr) (hfree : P.HomFree J)
    (x : Roots ⊕ Data → ℝ) (hx : ∀ v, 0 ≤ x v) :
    innerCoefficient J (U.image Sum.inr) x ≤ turanDensity P / 6 := by
  by_cases ha : innerMass (U.image Sum.inr) x = 0
  · rw [innerCoefficient_eq_zero_of_innerMass_zero J _ hJ x
      (fun v _ => hx v) (by decide) ha]
    apply div_nonneg _ (by norm_num)
    simpa using (familyTuranDensity_nonneg ({⟨n, P⟩} : Finset (FiniteGraph 3)))
  · have hapos : 0 < innerMass (U.image Sum.inr) x :=
      lt_of_le_of_ne (innerMass_nonneg _ x (fun v _ => hx v)) (Ne.symm ha)
    have h := turanDensity_lower_weighted_of_homFree P J hfree
      (innerWeights (U.image Sum.inr) x)
      (innerWeights_probability _ x (fun v _ => hx v) hapos)
    norm_num [Nat.factorial] at h
    change innerCoefficient J (U.image Sum.inr) x ≤ _
    unfold innerCoefficient
    linarith

/-- For positive original inner mass, this is the actual finite law used
to reduce the normalized outer graph. Its expectation dominates the
original simple graph score; the full inner graph fixes the coefficient. -/
theorem exists_normalized_law {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block))
    (G J : RGraph (Roots ⊕ Data) 3) (U : Finset Data)
    (h : DecodedModelNormalization.IsModel P E payload block L G J U)
    (x : Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)
    (ha : 0 < innerMass (U.image Sum.inr) x) :
    ∃ C : ProtectedRandomReduction.Certificate (normalize E block G)
        RootedRandomReduction.dataVertices (U.image Sum.inr)
        (innerCoefficient J (U.image Sum.inr) x) x,
      (ProtectedPayloadGraph.union G J).edgePolynomial x ≤
        C.law.expect (ProtectedRandomReduction.terminalScore (normalize E block G)
          (innerCoefficient J (U.image Sum.inr) x)) := by
  have hn := h.normalize
  obtain ⟨C, hC⟩ := ProtectedRandomReduction.exists_certificate_with_inner
    (normalize E block G) J RootedRandomReduction.dataVertices (U.image Sum.inr)
    (by intro v hv; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv; simp)
    hn.endpoint.atMostOne hn.endpoint.inner_edges x hx ha
  exact ⟨C, (union_score_normalize E block G J x hx.1).trans hC⟩

omit [DecidableEq Block] in
/-- The all-mass deterministic terminal is selected from a proved finite
law. No declaration, coverage or inner-coefficient estimate is assumed. -/
theorem exists_terminal {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block))
    (G J : RGraph (Roots ⊕ Data) 3) (U : Finset Data)
    (h : DecodedModelNormalization.IsModel P E payload block L G J U)
    (x : Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) :
    ∃ T : Terminal G U x,
      (ProtectedPayloadGraph.union G J).edgePolynomial x ≤
        T.score (innerCoefficient J (U.image Sum.inr) x) := by
  by_cases ha : innerMass (U.image Sum.inr) x = 0
  · obtain ⟨y, hy, hred, hroot, hzero, _, hscore⟩ :=
      EndpointUnmarkedReduction.exists_reduction ∅ ∅ G J U x hx
        h.endpoint.inner_edges h.endpoint.atMostOne ha h.endpoint.mixed_legal
    let T : Terminal G U x := {
      weights := y
      active := none
      probability := hy
      reduced := hred
      roots_fixed := hroot
      active_mem := by intro p hp; cases hp
      single_endpoint := by
        intro p hp _
        exact hzero (Sum.inr p) (Finset.mem_image.mpr ⟨p, hp, rfl⟩) }
    refine ⟨T, ?_⟩
    have hJzero := EndpointUnmarkedReduction.inner_score_zero J (U.image Sum.inr)
      h.endpoint.inner_edges y hzero
    rw [ProtectedPayloadGraph.actual_edgePolynomial G J (U.image Sum.inr)
      h.endpoint.atMostOne h.endpoint.inner_edges y, hJzero, add_zero] at hscore
    simpa only [Terminal.score, T, add_zero] using hscore
  · have hapos : 0 < innerMass (U.image Sum.inr) x :=
      lt_of_le_of_ne (innerMass_nonneg _ x (fun v _ => hx.1 v)) (Ne.symm ha)
    obtain ⟨C, hC⟩ := ProtectedRandomReduction.exists_certificate_with_inner
      G J RootedRandomReduction.dataVertices (U.image Sum.inr)
      (by intro v hv; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv; simp)
      h.endpoint.atMostOne h.endpoint.inner_edges x hx hapos
    obtain ⟨s, hs, hge⟩ := C.law.exists_leaf_ge_expect
      (ProtectedRandomReduction.terminalScore G (innerCoefficient J (U.image Sum.inr) x))
    obtain ⟨p, hp, hpa⟩ := Finset.mem_image.mp (C.origin.of_leaf hs).1
    let T : Terminal G U x := {
      weights := s.2
      active := some p
      probability := C.probability.of_leaf hs
      reduced := C.reduced.of_leaf hs
      roots_fixed := fun i => (C.outside.of_leaf hs) (Sum.inl i)
        (RootedRandomReduction.inl_not_mem_dataVertices i)
      active_mem := by intro a ha; cases ha; exact hp
      single_endpoint := by
        intro a ha hne
        apply (C.single_endpoint.of_leaf hs) (Sum.inr a)
          (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
        intro heq
        have hap : a = p := Sum.inr.inj (heq.trans hpa.symm)
        exact hne (congrArg some hap.symm) }
    refine ⟨T, ?_⟩
    have hscore := hC.trans hge
    simpa only [Terminal.score, T, ProtectedRandomReduction.terminalScore,
      DecoratedMerge.score, ← hpa] using hscore

/-- Code and root-block completion may be performed first. They preserve
every supplied decoded rule, including any compiled finite window table. -/
theorem exists_normalized_terminal {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block))
    (G J : RGraph (Roots ⊕ Data) 3) (U : Finset Data)
    (h : DecodedModelNormalization.IsModel P E payload block L G J U)
    (x : Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) :
    ∃ T : Terminal (normalize E block G) U x,
      (ProtectedPayloadGraph.union G J).edgePolynomial x ≤
        T.score (innerCoefficient J (U.image Sum.inr) x) := by
  obtain ⟨T, hT⟩ := exists_terminal P E payload block L
    (normalize E block G) J U h.normalize x hx
  exact ⟨T, (union_score_normalize E block G J x hx.1).trans hT⟩

end TuranUniversality.StructuralThree.ProtectedReducedBridge
