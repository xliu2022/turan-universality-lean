module

public import TuranUniversality.StructuralThree.RootedCanonicalPresentation
public import TuranUniversality.StructuralThree.RootedOrdinaryLagrangian
public import TuranUniversality.StructuralThree.PartialRootedWeights

@[expose] public section

/-! # The actual rooted weighted problem and the ordinary base supremum

Every finite data carrier can be numbered exactly, fixing all root names
and preserving the actual graph polynomial and probability weights. Conversely,
the weights on a legal partial-root presentation retain all ordinary weights
and give unused root labels weight zero. These two exact transports identify
the rooted and ordinary sets of attainable values, with zero inserted in both
sets to include an empty model class and empty vertex carriers.
-/

namespace TuranUniversality.StructuralThree.RootedWeightedSupremum

universe u v
variable {Roots : Type u} {V : Type v}
  [Fintype Roots] [DecidableEq Roots] [Fintype V] [DecidableEq V]

/-- Scores of actual finite rooted-free graphs with probability weights. -/
def weightedValues (F : Finset (RootedGraphPatterns.Packed Roots)) : Set ℝ :=
  insert 0 {z | ∃ (m : ℕ) (H : RGraph (Roots ⊕ Fin m) 3)
    (x : Roots ⊕ Fin m → ℝ), RootedGraphPatterns.Free F H ∧
      ProbabilityWeights x ∧ z = H.edgePolynomial x}

theorem zero_mem_weightedValues (F : Finset (RootedGraphPatterns.Packed Roots)) :
    0 ∈ weightedValues F := Or.inl rfl

theorem weightedValues_nonempty (F : Finset (RootedGraphPatterns.Packed Roots)) :
    (weightedValues F).Nonempty := ⟨0, zero_mem_weightedValues F⟩

/-- Number the existing data vertices exactly. The root coordinates are
fixed, no extra data point is introduced, and the weighted score is unchanged. -/
theorem exists_numbered_model (F : Finset (RootedGraphPatterns.Packed Roots))
    (H : RGraph (Roots ⊕ V) 3) (hH : RootedGraphPatterns.Free F H)
    (x : Roots ⊕ V → ℝ) (hx : ProbabilityWeights x) :
    ∃ (K : RGraph (Roots ⊕ Fin (Fintype.card V)) 3)
      (y : Roots ⊕ Fin (Fintype.card V) → ℝ),
      RootedGraphPatterns.Free F K ∧ ProbabilityWeights y ∧
        K.edgePolynomial y = H.edgePolynomial x ∧
        ∀ a : Roots, y (Sum.inl a) = x (Sum.inl a) := by
  classical
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let t : (Roots ⊕ Fin (Fintype.card V)) ≃ (Roots ⊕ V) :=
    Equiv.sumCongr (Equiv.refl Roots) e
  let K := H.pullback t.toEmbedding
  have hmap : K.IsHom H (Sum.map id e) := H.pullback_isHom t.toEmbedding
  exact ⟨K, x ∘ t, RootedGraphPatterns.free_of_hom F K H e hmap hH,
    probabilityWeights_equiv t x hx, H.pullback_equiv_polynomial t x, fun _ => rfl⟩

/-- Any finite data carrier contributes its exact score to the numbered
rooted value set; empty data causes no exception. -/
theorem polynomial_mem_weightedValues
    (F : Finset (RootedGraphPatterns.Packed Roots))
    (H : RGraph (Roots ⊕ V) 3) (hH : RootedGraphPatterns.Free F H)
    (x : Roots ⊕ V → ℝ) (hx : ProbabilityWeights x) :
    H.edgePolynomial x ∈ weightedValues F := by
  obtain ⟨K, y, hK, hy, hscore, _⟩ := exists_numbered_model F H hH x hx
  exact Or.inr ⟨Fintype.card V, K, y, hK, hy, hscore.symm⟩

/-- A finite legal ordinary weighting is an actual rooted weighting with
the same score after precise zero extension at unassigned root labels. -/
theorem ordinary_polynomial_mem_weightedValues
    (F : Finset (RootedGraphPatterns.Packed Roots))
    (G : RGraph V 3) (hG : PartialRootedPresentations.Admits F G)
    (x : V → ℝ) (hx : ProbabilityWeights x) :
    G.edgePolynomial x ∈ weightedValues F := by
  obtain ⟨μ, hμ⟩ := (PartialRootedPresentations.admits_iff F G).mp hG
  have h := polynomial_mem_weightedValues F (PartialRootedPresentations.graph G μ) hμ
    (PartialRootedWeights.weights μ x) (PartialRootedWeights.probability μ x hx)
  rwa [PartialRootedWeights.edgePolynomial_weights] at h

/-- Relabel an ordinary legal graph without changing its score. This is
also valid for a carrier containing both root and data summands. -/
theorem ordinary_polynomial_mem_ordinaryValues
    (F : Finset (RootedGraphPatterns.Packed Roots))
    (G : RGraph V 3) (hG : PartialRootedPresentations.Admits F G)
    (x : V → ℝ) (hx : ProbabilityWeights x) :
    G.edgePolynomial x ∈ RootedOrdinaryLagrangian.weightedValues F := by
  classical
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let K := G.pullback e.toEmbedding
  refine Or.inr ⟨Fintype.card V, K, x ∘ e, ?_, probabilityWeights_equiv e x hx, ?_⟩
  · exact PartialRootedMonotonicity.admits_of_embedding F K G e
      (G.pullback_equiv_embedding e) hG
  · exact (G.pullback_equiv_polynomial e x).symm

/-- Forgetting the root names loses no attainable value, and a partial
rooting with zero weights on missing roots recovers every ordinary value. -/
theorem weightedValues_eq (F : Finset (RootedGraphPatterns.Packed Roots)) :
    weightedValues F = RootedOrdinaryLagrangian.weightedValues F := by
  ext z
  constructor
  · rintro (rfl | ⟨m, H, x, hH, hx, rfl⟩)
    · exact Or.inl rfl
    · exact ordinary_polynomial_mem_ordinaryValues F H
        (RootedCanonicalPresentation.rooted_free_admits F H hH) x hx
  · rintro (rfl | ⟨n, G, x, hG, hx, rfl⟩)
    · exact zero_mem_weightedValues F
    · exact ordinary_polynomial_mem_weightedValues F G hG x hx

theorem weightedValues_bddAbove (F : Finset (RootedGraphPatterns.Packed Roots)) :
    BddAbove (weightedValues F) := by
  rw [weightedValues_eq]
  exact RootedOrdinaryLagrangian.weightedValues_bddAbove F

/-- The unnormalized supremum over actual finite rooted graph models. -/
noncomputable def supremum (F : Finset (RootedGraphPatterns.Packed Roots)) : ℝ :=
  sSup (weightedValues F)

theorem supremum_eq_classLagrangian
    (F : Finset (RootedGraphPatterns.Packed Roots)) :
    supremum F = RootedOrdinaryLagrangian.classLagrangian F := by
  rw [supremum, weightedValues_eq]
  rfl

theorem supremum_nonneg (F : Finset (RootedGraphPatterns.Packed Roots)) :
    0 ≤ supremum F :=
  le_csSup (weightedValues_bddAbove F) (zero_mem_weightedValues F)

theorem supremum_le_one_sixth (F : Finset (RootedGraphPatterns.Packed Roots)) :
    supremum F ≤ 1 / 6 := by
  rw [supremum_eq_classLagrangian]
  exact RootedOrdinaryLagrangian.classLagrangian_le_one_sixth F

/-- A weighted model on any finite data carrier is bounded by the actual
rooted supremum, without a separate numerical extremal-bound premise. -/
theorem polynomial_le_supremum
    (F : Finset (RootedGraphPatterns.Packed Roots))
    (H : RGraph (Roots ⊕ V) 3) (hH : RootedGraphPatterns.Free F H)
    (x : Roots ⊕ V → ℝ) (hx : ProbabilityWeights x) :
    H.edgePolynomial x ≤ supremum F :=
  le_csSup (weightedValues_bddAbove F) (polynomial_mem_weightedValues F H hH x hx)

theorem supremum_le_of_bound (F : Finset (RootedGraphPatterns.Packed Roots))
    (b : ℝ) (hb : 0 ≤ b)
    (hbound : ∀ m (H : RGraph (Roots ⊕ Fin m) 3) (x : Roots ⊕ Fin m → ℝ),
      RootedGraphPatterns.Free F H → ProbabilityWeights x → H.edgePolynomial x ≤ b) :
    supremum F ≤ b := by
  apply csSup_le (weightedValues_nonempty F)
  rintro z (rfl | ⟨m, H, x, hH, hx, rfl⟩)
  · exact hb
  · exact hbound m H x hH hx

theorem supremum_le_iff (F : Finset (RootedGraphPatterns.Packed Roots))
    (b : ℝ) (hb : 0 ≤ b) :
    supremum F ≤ b ↔
      ∀ m (H : RGraph (Roots ⊕ Fin m) 3) (x : Roots ⊕ Fin m → ℝ),
        RootedGraphPatterns.Free F H → ProbabilityWeights x → H.edgePolynomial x ≤ b :=
  ⟨fun h _ H x hH hx => (polynomial_le_supremum F H hH x hx).trans h,
    supremum_le_of_bound F b hb⟩

/-- Strict excess over any nonnegative threshold has an actual finite
rooted-free weighted witness, including all degenerate carrier cases. -/
theorem lt_supremum_iff (F : Finset (RootedGraphPatterns.Packed Roots))
    (b : ℝ) (hb : 0 ≤ b) :
    b < supremum F ↔
      ∃ (m : ℕ) (H : RGraph (Roots ⊕ Fin m) 3) (x : Roots ⊕ Fin m → ℝ),
        RootedGraphPatterns.Free F H ∧ ProbabilityWeights x ∧ b < H.edgePolynomial x := by
  rw [supremum, lt_csSup_iff (weightedValues_bddAbove F) (weightedValues_nonempty F)]
  constructor
  · rintro ⟨z, hz, hlt⟩
    rcases hz with rfl | ⟨m, H, x, hH, hx, rfl⟩
    · exact ((not_lt_of_ge hb) hlt).elim
    · exact ⟨m, H, x, hH, hx, hlt⟩
  · rintro ⟨m, H, x, hH, hx, hlt⟩
    exact ⟨_, Or.inr ⟨m, H, x, hH, hx, rfl⟩, hlt⟩

end TuranUniversality.StructuralThree.RootedWeightedSupremum
