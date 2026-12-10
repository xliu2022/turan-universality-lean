module

public import TuranUniversality.StructuralThree.FiniteLawConstruction

@[expose] public section

/-! # Quantitative finite coupling bounds

Two independent copies of a finite law are used to compare an observable
with itself. If a bounded number of marginally distributed configurations
force agreement whenever their constraints hold, the observable is close
to a constant. The eventual independent-array application supplies those
configurations by exchanging coordinates between the two copies.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.FiniteCoupling

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u v w
variable {Ω : Type u} {A : Type v}

def pairExpect (μ : FiniteLaw Ω) (f : Ω → Ω → ℝ) : ℝ :=
  μ.expect (fun c => μ.expect (f c))

def bad (P : Ω → Prop) (c : Ω) : ℝ := if P c then 0 else 1

def failure (μ : FiniteLaw Ω) (P : Ω → Prop) : ℝ := μ.expect (bad P)

def mismatch (μ : FiniteLaw Ω) (f : Ω → A) (a : A) : ℝ :=
  μ.expect (fun c => if f c = a then 0 else 1)

def pairMismatch (μ : FiniteLaw Ω) (f : Ω → A) : ℝ :=
  pairExpect μ (fun c d => if f c = f d then 0 else 1)

theorem bad_nonneg (P : Ω → Prop) (c : Ω) : 0 ≤ bad P c := by
  unfold bad
  split_ifs <;> norm_num

theorem failure_nonneg (μ : FiniteLaw Ω) (P : Ω → Prop) : 0 ≤ failure μ P :=
  FiniteLaw.expect_nonneg (μ.all_of_forall (bad_nonneg P))

theorem mismatch_nonneg (μ : FiniteLaw Ω) (f : Ω → A) (a : A) : 0 ≤ mismatch μ f a :=
  FiniteLaw.expect_nonneg (μ.all_of_forall fun c => by split_ifs <;> norm_num)

theorem pairExpect_mono (μ : FiniteLaw Ω) {f g : Ω → Ω → ℝ}
    (h : ∀ c d,f c d ≤ g c d) : pairExpect μ f ≤ pairExpect μ g :=
  FiniteLaw.expect_mono (μ.all_of_forall fun c =>
    FiniteLaw.expect_mono (μ.all_of_forall (h c)))

theorem pairExpect_congr (μ : FiniteLaw Ω) {f g : Ω → Ω → ℝ}
    (h : ∀ c d,f c d = g c d) : pairExpect μ f = pairExpect μ g :=
  FiniteLaw.expect_congr (μ.all_of_forall fun c =>
    FiniteLaw.expect_congr (μ.all_of_forall (h c)))

theorem pairExpect_add (μ : FiniteLaw Ω) (f g : Ω → Ω → ℝ) :
    pairExpect μ (fun c d => f c d + g c d) = pairExpect μ f + pairExpect μ g := by
  simp only [pairExpect,FiniteLaw.expect_add]

theorem pairExpect_sum {J : Type w} (μ : FiniteLaw Ω) (s : Finset J) (f : J → Ω → Ω → ℝ) :
    pairExpect μ (fun c d => ∑ j ∈ s,f j c d) = ∑ j ∈ s,pairExpect μ (f j) := by
  simp only [pairExpect,FiniteLaw.expect_sum]

theorem pairExpect_left (μ : FiniteLaw Ω) (f : Ω → ℝ) :
    pairExpect μ (fun c _ => f c) = μ.expect f := by
  simp only [pairExpect,FiniteLaw.expect_const]

theorem pairExpect_right (μ : FiniteLaw Ω) (f : Ω → ℝ) :
    pairExpect μ (fun _ d => f d) = μ.expect f := by
  simp only [pairExpect,FiniteLaw.expect_const]

theorem exists_reference (μ : FiniteLaw Ω) (f : Ω → A) :
    ∃ c,μ.Leaf c ∧ mismatch μ f (f c) ≤ pairMismatch μ f := by
  obtain ⟨c,hc,he⟩ := μ.exists_leaf_le_expect (fun c => mismatch μ f (f c))
  refine ⟨c,hc,he.trans_eq ?_⟩
  unfold mismatch pairMismatch pairExpect
  apply FiniteLaw.expect_congr
  exact μ.all_of_forall fun c => FiniteLaw.expect_congr (μ.all_of_forall fun d => by
    simp only [eq_comm])

theorem disagreement_le_bad_sum {J : Type w} [Fintype J]
    (f : Ω → A) (T : J → Ω → Ω → Ω) (P : J → Ω → Prop)
    (hforce : ∀ c d,(∀ j,P j (T j c d)) → f c = f d) (c d : Ω) :
    (if f c = f d then (0 : ℝ) else 1) ≤ ∑ j,bad (P j) (T j c d) := by
  by_cases he : f c = f d
  · simp only [ite_eq_left he]
    exact Finset.sum_nonneg fun j _ => bad_nonneg _ _
  · have hf : ∃ j,¬ P j (T j c d) := by
      by_contra hn
      push Not at hn
      exact he (hforce c d hn)
    obtain ⟨j,hj⟩ := hf
    simp only [ite_eq_right he]
    have hs := Finset.single_le_sum (f := fun j => bad (P j) (T j c d))
      (fun j _ => bad_nonneg _ _) (Finset.mem_univ j)
    simpa only [bad,ite_eq_right hj] using hs

/-- Every coupling configuration may use a different constraint. The
right side is the actual sum of the failure probabilities in that coupling. -/
theorem pairMismatch_le_of_coupling {J : Type w} [Fintype J]
    (μ : FiniteLaw Ω) (f : Ω → A) (T : J → Ω → Ω → Ω) (P : J → Ω → Prop)
    (hforce : ∀ c d,(∀ j,P j (T j c d)) → f c = f d) :
    pairMismatch μ f ≤ ∑ j,pairExpect μ (fun c d => bad (P j) (T j c d)) := by
  calc
    _ ≤ pairExpect μ (fun c d => ∑ j,bad (P j) (T j c d)) :=
      pairExpect_mono μ (disagreement_le_bad_sum f T P hforce)
    _ = _ := pairExpect_sum μ Finset.univ _

/-- A genuine marginal coupling forces an observable to be close to one
of its actual values, without a lower bound on the masses of sample points. -/
theorem near_constant_of_coupling {J : Type w} [Fintype J]
    (μ : FiniteLaw Ω) (f : Ω → A) (T : J → Ω → Ω → Ω) (P : Ω → Prop)
    (hmarginal : ∀ j,pairExpect μ (fun c d => bad P (T j c d)) = failure μ P)
    (hforce : ∀ c d,(∀ j,P (T j c d)) → f c = f d) :
    ∃ c,μ.Leaf c ∧ mismatch μ f (f c) ≤ (Fintype.card J : ℝ) * failure μ P := by
  obtain ⟨c,hc,he⟩ := exists_reference μ f
  refine ⟨c,hc,he.trans ?_⟩
  have h := pairMismatch_le_of_coupling μ f T (fun _ => P) hforce
  simpa only [hmarginal,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using h

theorem function_disagreement_le {J : Type w} [Fintype J]
    (f : J → Ω → A) (c d : Ω) :
    (if (fun j => f j c) = (fun j => f j d) then (0 : ℝ) else 1) ≤
      ∑ j,if f j c = f j d then 0 else 1 := by
  by_cases he : (fun j => f j c) = (fun j => f j d)
  · simp only [ite_eq_left he]
    exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  · have hj : ∃ j,f j c ≠ f j d := by
      by_contra hn
      push Not at hn
      exact he (funext hn)
    obtain ⟨j,hj⟩ := hj
    simp only [ite_eq_right he]
    have hs := Finset.single_le_sum
      (f := fun j => if f j c = f j d then (0 : ℝ) else 1)
      (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ j)
    simpa only [ite_eq_right hj] using hs

theorem pairMismatch_fun {J : Type w} [Fintype J] (μ : FiniteLaw Ω) (f : J → Ω → A) :
    pairMismatch μ (fun c j => f j c) ≤ ∑ j,pairMismatch μ (f j) := by
  unfold pairMismatch
  rw [← pairExpect_sum μ Finset.univ (fun j c d => if f j c = f j d then (0 : ℝ) else 1)]
  apply pairExpect_mono
  intro c d
  have h := function_disagreement_le f c d
  by_cases he : (fun j => f j c) = (fun j => f j d)
  · simpa only [ite_eq_left he] using h
  · simpa only [ite_eq_right he] using h

theorem pairMismatch_prod {B : Type w} (μ : FiniteLaw Ω) (f : Ω → A) (g : Ω → B) :
    pairMismatch μ (fun c => (f c,g c)) ≤ pairMismatch μ f + pairMismatch μ g := by
  calc
    _ ≤ pairExpect μ (fun c d =>
        (if f c = f d then 0 else 1) + if g c = g d then 0 else 1) := by
      apply pairExpect_mono
      intro c d
      by_cases hf : f c = f d <;> by_cases hg : g c = g d <;>
        simp only [Prod.mk.injEq,hf,hg,and_true,and_false,ite_true,ite_false] <;> norm_num
    _ = _ := pairExpect_add μ _ _

/-- If most samples have value `a` and most satisfy `P`, at least one
actual leaf both satisfies `P` and has exactly that value. -/
theorem exists_good_same_value (μ : FiniteLaw Ω) (f : Ω → A) (P : Ω → Prop) (a : A)
    (h : mismatch μ f a + failure μ P < 1) :
    ∃ c,μ.Leaf c ∧ P c ∧ f c = a := by
  by_contra hn
  push Not at hn
  have hall : μ.All (fun c => (1 : ℝ) ≤ (if f c = a then 0 else 1) + bad P c) := by
    apply (FiniteLaw.all_iff_forall_leaf μ _).mpr
    intro c hc
    by_cases hp : P c
    · have hf := hn c hc hp
      simp only [bad,ite_eq_left hp,ite_eq_right hf]
      norm_num
    · have hi : (0 : ℝ) ≤ if f c = a then 0 else 1 := by split_ifs <;> norm_num
      simp only [bad,ite_eq_right hp]
      linarith
  have hm := FiniteLaw.le_expect hall
  rw [FiniteLaw.expect_add] at hm
  change 1 ≤ mismatch μ f a + failure μ P at hm
  linarith

theorem exists_good_reference (μ : FiniteLaw Ω) (f : Ω → A) (P : Ω → Prop)
    (B : ℝ) (hB : pairMismatch μ f ≤ B) (hgood : B + failure μ P < 1) :
    ∃ c,μ.Leaf c ∧ P c ∧ mismatch μ f (f c) ≤ B := by
  obtain ⟨c₀,hc₀,hc⟩ := exists_reference μ f
  have hsmall : mismatch μ f (f c₀) + failure μ P < 1 := by linarith
  obtain ⟨c,hleaf,hP,hval⟩ := exists_good_same_value μ f P (f c₀) hsmall
  exact ⟨c,hleaf,hP,by rw [hval]; exact hc.trans hB⟩

end TuranUniversality.StructuralThree.FiniteCoupling
