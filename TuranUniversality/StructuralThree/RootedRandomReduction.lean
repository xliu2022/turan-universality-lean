module

public import TuranUniversality.StructuralThree.RootShadow
public import TuranUniversality.StructuralThree.FiniteDecoratedReduction
public import TuranUniversality.StructuralThree.RandomClonePolynomial

@[expose] public section

/-! # Finite reduction in the actual root shadow

For an outer three-graph the pair-cover condition in finite reduction is
exactly pair coverage by the Boolean root shadow. Roots never participate
in a merge and keep their weights in every outcome. Shadow independence
of the original inner endpoint set supplies the actual edge condition for
the cloning polynomial identities.
-/

namespace TuranUniversality.StructuralThree.RootedRandomReduction

universe u v
variable {Roots : Type u} {Data : Type v}
  [DecidableEq Roots] [DecidableEq Data] [Fintype Data]

def dataVertices : Finset (Roots ⊕ Data) := Finset.univ.image Sum.inr

@[simp] theorem inr_mem_dataVertices (a : Data) :
    Sum.inr a ∈ (dataVertices : Finset (Roots ⊕ Data)) := by
  simp [dataVertices]

@[simp] theorem inl_not_mem_dataVertices (i : Roots) :
    Sum.inl i ∉ (dataVertices : Finset (Roots ⊕ Data)) := by
  simp [dataVertices]

def ShadowReduced (G : RGraph (Roots ⊕ Data) 3) (x : (Roots ⊕ Data) → ℝ) : Prop :=
  ∀ a b : Data, 0 < x (Sum.inr a) → 0 < x (Sum.inr b) → a ≠ b →
    RootShadow.Adjacent G a b

theorem reduced_iff_shadow (G : RGraph (Roots ⊕ Data) 3) (hG : RootShadow.IsOuter G)
    (x : (Roots ⊕ Data) → ℝ) :
    FiniteDecoratedReduction.Reduced G dataVertices x ↔ ShadowReduced G x := by
  constructor
  · intro h a b ha hb hab
    apply (RootShadow.adjacent_iff_pair_covered G hG hab).mpr
    exact h (Sum.inr a) (inr_mem_dataVertices a) (Sum.inr b) (inr_mem_dataVertices b)
      ha hb (by simpa using hab)
  · intro h a ha b hb hxa hxb hab
    obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', _, rfl⟩ := Finset.mem_image.mp hb
    have hab' : a' ≠ b' := by simpa using hab
    exact (RootShadow.adjacent_iff_pair_covered G hG hab').mp (h a' b' hxa hxb hab')

omit [Fintype Data] in
/-- Shadow independence of endpoint data means no actual outer edge can
contain two of the endpoints. -/
theorem atMostOne_of_shadow_independent (G : RGraph (Roots ⊕ Data) 3)
    (hG : RootShadow.IsOuter G) (U : Finset Data)
    (hU : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → ¬ RootShadow.Adjacent G a b) :
    RandomClone.AtMostOne G (U.image Sum.inr) := by
  apply RandomClone.atMostOne_of_pairUncovered
  intro a ha b hb hab e he habmem
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
  have hab' : a' ≠ b' := by simpa using hab
  apply hU a' ha' b' hb' hab'
  exact (RootShadow.adjacent_iff_pair_covered G hG hab').mpr ⟨e, he, habmem⟩

omit [Fintype Data] in
theorem atMostOne_iff_shadow_independent (G : RGraph (Roots ⊕ Data) 3)
    (hG : RootShadow.IsOuter G) (U : Finset Data) :
    RandomClone.AtMostOne G (U.image Sum.inr) ↔
      ∀ a ∈ U, ∀ b ∈ U, a ≠ b → ¬ RootShadow.Adjacent G a b := by
  constructor
  · intro h a ha b hb hab hadj
    obtain ⟨e, he, hae, hbe⟩ := (RootShadow.adjacent_iff_pair_covered G hG hab).mp hadj
    have heq := h e he (Sum.inr a) hae (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
      (Sum.inr b) hbe (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
    exact hab (Sum.inr.inj heq)
  · exact atMostOne_of_shadow_independent G hG U

variable [Fintype Roots]

theorem certificate_roots_fixed (G : RGraph (Roots ⊕ Data) 3) (c : Roots ⊕ Data)
    (κ : ℝ) (x : (Roots ⊕ Data) → ℝ)
    (C : FiniteDecoratedReduction.Certificate G dataVertices c κ x) :
    C.law.All (fun y => ∀ i : Roots, y (Sum.inl i) = x (Sum.inl i)) := by
  apply C.outside.imp
  intro y hy i
  exact hy (Sum.inl i) (inl_not_mem_dataVertices i)

theorem certificate_shadow_reduced (G : RGraph (Roots ⊕ Data) 3)
    (hG : RootShadow.IsOuter G) (c : Roots ⊕ Data) (κ : ℝ)
    (x : (Roots ⊕ Data) → ℝ)
    (C : FiniteDecoratedReduction.Certificate G dataVertices c κ x) :
    C.law.All (ShadowReduced G) :=
  C.reduced.imp fun y hy => (reduced_iff_shadow G hG y).mp hy

/-- A terminal shadow-covered weighting achieves at least the original
decorated score, with every root weight fixed. -/
theorem exists_shadow_reduced_ge (G : RGraph (Roots ⊕ Data) 3)
    (hG : RootShadow.IsOuter G) (c : Roots ⊕ Data) {κ : ℝ} (hκ : 0 ≤ κ)
    (x : (Roots ⊕ Data) → ℝ) (hx : ProbabilityWeights x) :
    ∃ y, ProbabilityWeights y ∧ ShadowReduced G y ∧
      (∀ i : Roots, y (Sum.inl i) = x (Sum.inl i)) ∧
      DecoratedMerge.score G c κ x ≤ DecoratedMerge.score G c κ y := by
  obtain ⟨C⟩ := FiniteDecoratedReduction.exists_certificate G dataVertices c hκ x hx
  obtain ⟨y, hy, hred, hroot, hscore⟩ := C.exists_reduced_ge
  exact ⟨y, hy, (reduced_iff_shadow G hG y).mp hred,
    fun i => hroot (Sum.inl i) (inl_not_mem_dataVertices i), hscore⟩

end TuranUniversality.StructuralThree.RootedRandomReduction
