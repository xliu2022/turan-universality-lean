module

public import TuranUniversality.StructuralThree.StructuralZeroDefect
public import TuranUniversality.StructuralThree.ZeroCylinderGeometry

@[expose] public section

/-! # Positive zero-gain components have both finite time boundaries

The carrier is a finite set, not necessarily a finite ambient type.
Minimum and maximum weights on the actual backward/forward reachable
sets force an initial and a terminal boundary. The argument permits
signed weights outside the positive component under consideration.
-/

namespace TuranUniversality.StructuralThree.FiniteZeroGainPaths

open Weighted EffectiveEnergy GainMatchingDefect FiniteCausalCylinder

universe u
variable {Data : Type u} [DecidableEq Data] {U A B : Finset Data}
  (T : PartialMatching A B)

def TimeReachable (a b : Data) : Prop := Relation.ReflTransGen (fun a b => (a,b) ∈ T.pairs) a b

omit [DecidableEq Data] in
theorem positive_iff (x : Data → ℝ)
    (heq : ∀ a b, (a,b) ∈ T.pairs → x b = 2*x a)
    {a b : Data} (h : TimeReachable T a b) : 0 < x a ↔ 0 < x b := by
  induction h with
  | refl => rfl
  | @tail b c _ hbc ih =>
    rw [heq _ _ hbc]
    constructor
    · intro ha
      have hb := ih.mp ha
      linarith
    · intro hc
      apply ih.mpr
      linarith

/-- A positive time orbit in a finite carrier starts outside the
required-target domain and ends outside the required-source domain. -/
theorem boundaries (hA : A ⊆ U) (hB : B ⊆ U) (x : Data → ℝ)
    (hzero : T.gainDefect 2 x x = 0) (a : Data) (ha : a ∈ U) (hxa : 0 < x a) :
    ∃ c ∈ U, ∃ b ∈ U, 0 < x c ∧ 0 < x b ∧
      TimeReachable T c a ∧ TimeReachable T a b ∧ c ∉ B ∧ b ∉ A := by
  classical
  have heq (a b : Data) (hab : (a,b) ∈ T.pairs) : x b = 2*x a :=
    (((T.gainDefect_eq_zero_iff 2 x x).mp hzero).1 _ hab).symm
  let back := U.filter fun z => TimeReachable T z a
  have haBack : a ∈ back := Finset.mem_filter.mpr ⟨ha,.refl⟩
  obtain ⟨c,hc,hmin⟩ := Finset.exists_min_image back x ⟨a,haBack⟩
  have hcU : c ∈ U := (Finset.mem_filter.mp hc).1
  have hca : TimeReachable T c a := (Finset.mem_filter.mp hc).2
  have hxc : 0 < x c := (positive_iff T x heq hca).mpr hxa
  have hnoIn : ¬ ∃ d, (d,c) ∈ T.pairs := by
    rintro ⟨d,hd⟩
    have hdBack : d ∈ back :=
      Finset.mem_filter.mpr ⟨hA (T.left_mem _ hd), hca.head hd⟩
    have hmin' := hmin d hdBack
    have hcd := heq _ _ hd
    linarith
  have hcB : c ∉ B := by
    intro hcB
    have hmiss : c ∈ B \ T.rightMatched := by
      refine Finset.mem_sdiff.mpr ⟨hcB,?_⟩
      intro hm
      obtain ⟨q,hq,hqc⟩ := Finset.mem_image.mp hm
      exact hnoIn ⟨q.1,by simpa only [← hqc] using hq⟩
    have hz := ((T.gainDefect_eq_zero_iff 2 x x).mp hzero).2.2 c hmiss
    linarith
  let front := U.filter fun z => TimeReachable T a z
  have haFront : a ∈ front := Finset.mem_filter.mpr ⟨ha,.refl⟩
  obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image front x ⟨a,haFront⟩
  have hbU : b ∈ U := (Finset.mem_filter.mp hb).1
  have hab : TimeReachable T a b := (Finset.mem_filter.mp hb).2
  have hxb : 0 < x b := (positive_iff T x heq hab).mp hxa
  have hnoOut : ¬ ∃ d, (b,d) ∈ T.pairs := by
    rintro ⟨d,hd⟩
    have hdFront : d ∈ front :=
      Finset.mem_filter.mpr ⟨hB (T.right_mem _ hd), hab.tail hd⟩
    have hmax' := hmax d hdFront
    have hbd := heq _ _ hd
    linarith
  have hbA : b ∉ A := by
    intro hbA
    have hmiss : b ∈ A \ T.leftMatched := by
      refine Finset.mem_sdiff.mpr ⟨hbA,?_⟩
      intro hm
      obtain ⟨q,hq,hqb⟩ := Finset.mem_image.mp hm
      exact hnoOut ⟨q.2,by simpa only [← hqb] using hq⟩
    have hz := ((T.gainDefect_eq_zero_iff 2 x x).mp hzero).2.1 b hmiss
    linarith
  exact ⟨c,hcU,b,hbU,hxc,hxb,hca,hab,hcB,hbA⟩

theorem doubling_step_iff (a b : Data) :
    (doublingNetwork T).Step a b ↔ (a,b) ∈ T.pairs := by
  constructor
  · rintro ⟨e,he,hdir⟩
    rcases hdir with ⟨hs,ht⟩ | ⟨hfalse,_⟩
    · change e.1 = a at hs
      change e.2 = b at ht
      change e ∈ T.pairs at he
      have heq : e = (a,b) := Prod.ext hs ht
      exact heq ▸ he
    · contradiction
  · exact doublingNetwork_step T

/-- Actual finite time reachability has a simple directed path without
requiring that the ambient vertex type be finite. -/
theorem exists_path {a b : Data} (h : TimeReachable T a b) :
    ∃ p : (⊤ : SimpleGraph Data).Walk a b, p.IsPath ∧
      (∀ i : Fin p.length, (p.getVert i,p.getVert (i+1)) ∈ T.pairs) ∧
      ∀ i, TimeReachable T a (p.getVert i) := by
  have hn : (doublingNetwork T).Reachable a b :=
    Relation.ReflTransGen.mono (fun _ _ he => doublingNetwork_step T he) a b h
  obtain ⟨p,hp,hf⟩ := (doublingNetwork T).exists_following_path hn
  refine ⟨p,hp,fun i => (doubling_step_iff T _ _).mp (hf.get_step i),?_⟩
  intro i
  exact Relation.ReflTransGen.mono (fun _ _ he => (doubling_step_iff T _ _).mp he)
    a (p.getVert i) (hf.reachable_getVert i)

variable {T}

omit [DecidableEq Data] in
theorem reachable_increases {H : PartialMatching U U} (x : Data → ℝ)
    (hH : ∀ a b, (a,b) ∈ H.pairs → x a = x b)
    (hT : ∀ a b, (a,b) ∈ T.pairs → x b = 2*x a)
    {a b : Data} (ha : 0 < x a) (h : Reachable H T a b) :
    0 < x b ∧ x a ≤ x b := by
  induction h with
  | refl => exact ⟨ha,le_rfl⟩
  | @tail b c _ hbc ih =>
    rcases hbc with hh | hh | ht
    · rw [← hH _ _ hh]
      exact ih
    · rw [hH _ _ hh]
      exact ih
    · rw [hT _ _ ht]
      constructor <;> linarith [ih.1,ih.2]

omit [DecidableEq Data] in
theorem noTimeReturn {H : PartialMatching U U} (x : Data → ℝ)
    (hH : ∀ a b, (a,b) ∈ H.pairs → x a = x b)
    (hT : ∀ a b, (a,b) ∈ T.pairs → x b = 2*x a) :
    NoTimeReturn H T (fun a => 0 < x a) := by
  intro a b ha hab hback
  have hxb : 0 < x b := by rw [hT _ _ hab]; linarith
  have hb := (reachable_increases x hH hT hxb hback).2
  have heq := hT _ _ hab
  linarith

end TuranUniversality.StructuralThree.FiniteZeroGainPaths
