module

public import TuranUniversality.StructuralThree.OrdinaryRootElimination
public import TuranUniversality.Uniformity.GeneralTransfer

@[expose] public section

/-! # The actual weighted supremum of the partial-rooted base class

The ordinary basis and the decidable partial-rooting class agree on every
finite carrier. The supremum below ranges over actual legal ordinary graphs
and all real probability weights; it is not a supplied numerical parameter.
It is unnormalized, so ordinary three-graph density has a factor of six.
Zero is inserted to cover a supplied grammar with no weighted legal model.
-/

namespace TuranUniversality.StructuralThree.RootedOrdinaryLagrangian

open PartialRootedPresentations PartialRootedMonotonicity

universe u v
variable {Roots : Type u} {V : Type v}
  [Fintype Roots] [DecidableEq Roots] [Fintype V] [DecidableEq V]

/-- The computed ordinary basis characterizes the actual base class on
any finite carrier, retaining all isolated vertices. -/
theorem admits_iff_familyFree (F : Finset (RootedGraphPatterns.Packed Roots))
    (G : RGraph V 3) :
    Admits F G ↔ familyFree (OrdinaryRootElimination.basis F) G := by
  classical
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let A : FiniteGraph 3 := ⟨Fintype.card V, G.pullback e.toEmbedding⟩
  have hA : Admits F A.2 ↔ familyFree (OrdinaryRootElimination.basis F) A.2 :=
    OrdinaryRootElimination.basis_spec F A
  constructor
  · intro hG
    have hlegal := admits_of_embedding F A.2 G e (G.pullback_equiv_embedding e) hG
    exact familyFree_of_embedding _ G A.2 (G.pullback_equiv_inverse e) (hA.mp hlegal)
  · intro hG
    have hfree := familyFree_of_embedding _ A.2 G (G.pullback_equiv_embedding e) hG
    exact admits_of_embedding F G A.2 e.symm (G.pullback_equiv_inverse e) (hA.mpr hfree)

/-- Real edge-polynomial values of actual partial-rooted legal graphs. -/
def weightedValues (F : Finset (RootedGraphPatterns.Packed Roots)) : Set ℝ :=
  insert 0 {z | ∃ (n : ℕ) (G : RGraph (Fin n) 3) (x : Fin n → ℝ),
    Admits F G ∧ ProbabilityWeights x ∧ z = G.edgePolynomial x}

theorem weightedValues_eq (F : Finset (RootedGraphPatterns.Packed Roots)) :
    weightedValues F = PairTransfer.ordinaryWeightedValues
      (OrdinaryRootElimination.basis F) := by
  ext z
  simp only [weightedValues, PairTransfer.ordinaryWeightedValues, Set.mem_insert_iff,
    Set.mem_ofPred_eq, admits_iff_familyFree]

theorem weightedValues_nonempty (F : Finset (RootedGraphPatterns.Packed Roots)) :
    (weightedValues F).Nonempty := ⟨0, Or.inl rfl⟩

theorem weightedValues_bddAbove (F : Finset (RootedGraphPatterns.Packed Roots)) :
    BddAbove (weightedValues F) := by
  rw [weightedValues_eq]
  exact PairTransfer.ordinaryWeightedValues_bddAbove _

/-- The actual unnormalized supremum of the legal ordinary base class. -/
noncomputable def classLagrangian (F : Finset (RootedGraphPatterns.Packed Roots)) : ℝ :=
  sSup (weightedValues F)

theorem classLagrangian_eq (F : Finset (RootedGraphPatterns.Packed Roots)) :
    classLagrangian F = PairTransfer.classLagrangian
      (OrdinaryRootElimination.basis F) := by
  rw [classLagrangian, weightedValues_eq]
  rfl

theorem classLagrangian_nonneg (F : Finset (RootedGraphPatterns.Packed Roots)) :
    0 ≤ classLagrangian F :=
  le_csSup (weightedValues_bddAbove F) (Or.inl rfl)

theorem polynomial_le_classLagrangian (F : Finset (RootedGraphPatterns.Packed Roots))
    (G : RGraph V 3) (hG : Admits F G) (x : V → ℝ) (hx : ProbabilityWeights x) :
    G.edgePolynomial x ≤ classLagrangian F := by
  rw [classLagrangian_eq]
  exact PairTransfer.polynomial_le_classLagrangian _ G
    ((admits_iff_familyFree F G).mp hG) x hx

theorem classLagrangian_le_of_bound (F : Finset (RootedGraphPatterns.Packed Roots))
    (b : ℝ) (hb : 0 ≤ b)
    (hbound : ∀ n (G : RGraph (Fin n) 3) (x : Fin n → ℝ),
      Admits F G → ProbabilityWeights x → G.edgePolynomial x ≤ b) :
    classLagrangian F ≤ b := by
  apply csSup_le (weightedValues_nonempty F)
  rintro z (rfl | ⟨n, G, x, hG, hx, rfl⟩)
  · exact hb
  · exact hbound n G x hG hx

theorem classLagrangian_le_iff (F : Finset (RootedGraphPatterns.Packed Roots))
    (b : ℝ) (hb : 0 ≤ b) :
    classLagrangian F ≤ b ↔
      ∀ n (G : RGraph (Fin n) 3) (x : Fin n → ℝ),
        Admits F G → ProbabilityWeights x → G.edgePolynomial x ≤ b :=
  ⟨fun h _ G x hG hx => (polynomial_le_classLagrangian F G hG x hx).trans h,
    classLagrangian_le_of_bound F b hb⟩

/-- Strict excess over a nonnegative threshold has an actual finite
legal weighted witness, rather than merely a formal supremum witness. -/
theorem lt_classLagrangian_iff (F : Finset (RootedGraphPatterns.Packed Roots))
    (b : ℝ) (hb : 0 ≤ b) :
    b < classLagrangian F ↔
      ∃ (n : ℕ) (G : RGraph (Fin n) 3) (x : Fin n → ℝ),
        Admits F G ∧ ProbabilityWeights x ∧ b < G.edgePolynomial x := by
  rw [classLagrangian, lt_csSup_iff (weightedValues_bddAbove F) (weightedValues_nonempty F)]
  constructor
  · rintro ⟨z, hz, hlt⟩
    rcases hz with rfl | ⟨n, G, x, hG, hx, rfl⟩
    · exact ((not_lt_of_ge hb) hlt).elim
    · exact ⟨n, G, x, hG, hx, hlt⟩
  · rintro ⟨n, G, x, hG, hx, hlt⟩
    exact ⟨_, Or.inr ⟨n, G, x, hG, hx, rfl⟩, hlt⟩

theorem classLagrangian_le_one_sixth (F : Finset (RootedGraphPatterns.Packed Roots)) :
    classLagrangian F ≤ 1 / 6 := by
  apply classLagrangian_le_of_bound F _ (by norm_num)
  intro n G x _ hx
  have h := (familyTuranDensity_lower_of_homFree ∅ G
    (familyHomFree_empty_family G) x hx).trans (familyTuranDensity_le_one ∅)
  norm_num at h
  linarith

/-- The repository's graph Lagrangian includes the factor `3!`; the
class supremum above does not. -/
theorem lagrangian_le_six_mul_classLagrangian
    (F : Finset (RootedGraphPatterns.Packed Roots)) (G : RGraph V 3)
    (hG : Admits F G) : G.lagrangian ≤ 6 * classLagrangian F := by
  apply (G.lagrangian_le_iff (b := 6 * classLagrangian F)
    (mul_nonneg (by norm_num) (classLagrangian_nonneg F))).mpr
  intro x hx
  change 6 * G.edgePolynomial x ≤ 6 * classLagrangian F
  exact mul_le_mul_of_nonneg_left (polynomial_le_classLagrangian F G hG x hx) (by norm_num)

end TuranUniversality.StructuralThree.RootedOrdinaryLagrangian
