module

public import TuranUniversality.StructuralThree.FiniteCoupling
public import TuranUniversality.StructuralThree.FiniteLawTransfer

@[expose] public section

/-! # Finite good-event estimates without conditioning the product law -/

noncomputable section

namespace TuranUniversality.StructuralThree.FiniteGoodEvents

open scoped Classical
open FiniteCoupling

variable {Ω : Type*}

theorem failure_mono (μ : FiniteLaw Ω) (P Q : Ω → Prop)
    (h : μ.All (fun c => P c → Q c)) : failure μ Q ≤ failure μ P := by
  apply FiniteLaw.expect_mono
  apply h.imp
  intro c hc
  by_cases hp : P c
  · simp only [bad,ite_eq_left hp,ite_eq_left (hc hp),le_refl]
  · unfold bad
    rw [ite_eq_right hp]
    split_ifs <;> norm_num

theorem failure_eq_zero (μ : FiniteLaw Ω) (P : Ω → Prop) (h : μ.All P) :
    failure μ P = 0 := by
  unfold FiniteCoupling.failure
  have he : μ.expect (bad P) = μ.expect (fun _ => 0) :=
    FiniteLaw.expect_congr (h.imp fun c hc => ite_eq_left hc)
  simpa only [FiniteLaw.expect_const] using he

theorem failure_and_le (μ : FiniteLaw Ω) (P Q : Ω → Prop) :
    failure μ (fun c => P c ∧ Q c) ≤ failure μ P + failure μ Q := by
  unfold FiniteCoupling.failure
  rw [← FiniteLaw.expect_add]
  apply FiniteLaw.expect_mono
  exact μ.all_of_forall fun c => by
    by_cases hp : P c <;> by_cases hq : Q c <;> simp [bad,hp,hq]

theorem failure_ge_eq_badMass (μ : FiniteLaw Ω) (f : Ω → ℝ) (B δ : ℝ) :
    failure μ (fun c => B-δ ≤ f c) = μ.badMass f B δ := by
  apply FiniteLaw.expect_congr
  exact μ.all_of_forall fun c => by
    by_cases h : B-δ ≤ f c
    · simp [bad,h,not_lt.mpr h]
    · simp [bad,h,lt_of_not_ge h]

/-- A globally bounded observable is controlled by its bound on a good
event and the original, unconditional failure probability. -/
theorem expect_le_of_good (μ : FiniteLaw Ω) (P : Ω → Prop) (f : Ω → ℝ)
    (B ε : ℝ) (hε : 0 ≤ ε) (hupper : μ.All (fun c => f c ≤ B))
    (hgood : μ.All (fun c => P c → f c ≤ ε)) :
    μ.expect f ≤ ε + B * failure μ P := by
  have hall : μ.All (fun c => f c ≤ ε + B * bad P c) := by
    apply (FiniteLaw.all_iff_forall_leaf μ _).mpr
    intro c hc
    have hu := (FiniteLaw.all_iff_forall_leaf μ _).mp hupper c hc
    have hg := (FiniteLaw.all_iff_forall_leaf μ _).mp hgood c hc
    by_cases hp : P c
    · simpa only [bad,ite_eq_left hp,mul_zero,add_zero] using hg hp
    · simp only [bad,ite_eq_right hp,mul_one]
      linarith
  have hm := FiniteLaw.expect_mono hall
  simpa only [FiniteLaw.expect_add,FiniteLaw.expect_const,FiniteLaw.expect_smul,FiniteCoupling.failure] using hm

end TuranUniversality.StructuralThree.FiniteGoodEvents
