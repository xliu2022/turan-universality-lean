module

public import TuranUniversality.StructuralThree.CylinderPhysicalModel
public import TuranUniversality.StructuralThree.PhysicalHomogeneity

@[expose] public section

/-! # The exact kernel and uniform oscillation of the actual cylinder

Every module below is the concrete relation of `CylinderPhysicalModel`.
The positive kernel vector and its signed oscillation estimate are proved
from those relations. The estimate is uniform in the height and width,
provided the height is at least the primitive cylinder width.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.CylinderPhysicalModel

open Weighted CompletedPhysicalRelations CylinderNormalizedEnergy
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

variable {H W : ℕ}

def level : Vertex H W → ℕ
  | .inl c => c.1.val
  | .inr (.inl c) => c.1.val
  | .inr (.inr (.inl c)) => c.1.val
  | .inr (.inr (.inr _)) => 0

def profile (v : Vertex H W) : ℝ := 2 ^ level v

theorem profile_ge_one (v : Vertex H W) : 1 ≤ profile v :=
  one_le_pow₀ (by norm_num)

theorem profile_pos (v : Vertex H W) : 0 < profile v := lt_of_lt_of_le (by norm_num) (profile_ge_one v)

@[simp] theorem profile_payload : profile (payload : Vertex H W) = 1 := by
  simp [profile, level, payload]

@[simp] theorem profile_seed [NeZero W] : profile (seed : Vertex H W) = 1 := by
  simp [profile, level, seed, master]

@[simp] theorem profile_phasePort (i : Fin 2) : profile (phasePort i : Vertex H W) = 1 := by
  simp [profile, level, phasePort]

@[simp] theorem profile_master (c : Cell H W) : profile (master c) = 2 ^ c.1.val := rfl
@[simp] theorem profile_horizontal (c : Cell H W) : profile (horizontal c) = 2 ^ c.1.val := rfl
@[simp] theorem profile_output (c : Event H W) : profile (output c) = 2 ^ c.1.val := rfl

theorem Jc_profile_zero : Jc.defect (@profile H W) profile = 0 := by
  rw [Jc, matching_defect]
  simp

theorem Rc_profile_zero [NeZero W] : Rc.defect (@profile H W) profile = 0 := by
  rw [Rc, matching_defect]
  simp [next]

theorem Kc_profile_zero : Kc.defect (@profile H W) profile = 0 := by
  rw [Kc, matching_defect]
  simp [before]

theorem time_profile_zero : time.defect (@profile H W) = 0 := by
  rw [time, timeStars_defect]
  apply Finset.sum_eq_zero
  intro c _
  simp only [profile_master, profile_horizontal, profile_output, after, before,
    Fin.val_succ, Fin.val_castSucc, pow_succ]
  ring

theorem J_profile_zero [NeZero W] : J.defect (@profile H W) profile = 0 := by
  rw [J_defect]
  simp [PhaseTemplates.dJ, phaseWeights]

theorem F_profile_zero [NeZero W] : F.defect (@profile H W) profile = 0 := by
  rw [F_defect]
  simp [PhaseTemplates.dF, phaseWeights]

theorem profile_defect_zero [NeZero W] (phase : Bool) : defect phase (@profile H W) = 0 := by
  cases phase <;> simp [defect, Jc_profile_zero, Rc_profile_zero, Kc_profile_zero,
    time_profile_zero, J_profile_zero, F_profile_zero]

theorem module_bounds [NeZero W] (phase : Bool) (x : Vertex H W → ℝ) :
    Jc.defect x x ≤ defect phase x ∧ Rc.defect x x ≤ defect phase x ∧
      Kc.defect x x ≤ defect phase x ∧ time.defect x ≤ defect phase x ∧
      phaseDefect phase x ≤ defect phase x := by
  have hJ := Jc.defect_nonneg x x
  have hR := Rc.defect_nonneg x x
  have hK := Kc.defect_nonneg x x
  have hT := time.defect_nonneg x
  have hP := phaseDefect_nonneg phase x
  rw [defect, ← phaseDefect_eq]
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem phase_anchor_bound [NeZero W] (phase : Bool) (x : Vertex H W → ℝ) :
    (x seed - x payload) ^ 2 ≤ 2 * phaseDefect phase x := by
  have h := EffectiveEnergy.horizontal_copy_bound (x seed) (x (phasePort 0)) (x payload)
  cases phase <;> simp only [phaseDefect, PhaseRelations.System.defect, PhaseTemplates.system,
    Bool.false_eq_true, ↓reduceIte, PhaseTemplates.J_defect, PhaseTemplates.F_defect,
    PhaseTemplates.dJ, PhaseTemplates.dF, phaseWeights, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;>
    nlinarith [sq_nonneg (x payload-x (phasePort 0)), sq_nonneg (x payload-x (phasePort 1)),
      sq_nonneg (x seed-x (phasePort 0)), sq_nonneg (x seed-x (phasePort 1))]

theorem phase_port_bound [NeZero W] (phase : Bool) (x : Vertex H W → ℝ) (i : Fin 2) :
    (x (phasePort i) - x payload) ^ 2 ≤ phaseDefect phase x := by
  cases phase <;> fin_cases i <;>
    simp [phaseDefect, PhaseRelations.System.defect, PhaseTemplates.system,
      PhaseTemplates.J_defect, PhaseTemplates.F_defect,
      PhaseTemplates.dJ, PhaseTemplates.dF, phaseWeights] <;>
    nlinarith [sq_nonneg (x payload-x (phasePort 0)), sq_nonneg (x payload-x (phasePort 1)),
      sq_nonneg (x seed-x (phasePort 0)), sq_nonneg (x seed-x (phasePort 1))]

theorem horizontal_copy_square [NeZero W] (phase : Bool) (x : Vertex H W → ℝ) (c : Cell H W) :
    (x (horizontal c) - x (master c)) ^ 2 ≤ defect phase x := by
  have h : (x (master c) - x (horizontal c)) ^ 2 ≤ Jc.defect x x := by
    rw [Jc, matching_defect]
    exact Finset.single_le_sum (s := Finset.univ)
      (f := fun d : Cell H W => (x (master d) - x (horizontal d)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
  nlinarith only [h, (module_bounds phase x).1]

theorem output_copy_square [NeZero W] (phase : Bool) (x : Vertex H W → ℝ) (c : Event H W) :
    (x (output c) - x (master (before c))) ^ 2 ≤ defect phase x := by
  have h : (x (master (before c)) - x (output c)) ^ 2 ≤ Kc.defect x x := by
    rw [Kc, matching_defect]
    exact Finset.single_le_sum (s := Finset.univ)
      (f := fun d : Event H W => (x (master (before d)) - x (output d)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
  nlinarith only [h, (module_bounds phase x).2.2.1]

/-- The actual master-coordinate bound is slightly stronger than the
uniform constant needed by the completed-profile optimizer. -/
theorem master_oscillation [NeZero W] (phase : Bool) (hWH : W ≤ H)
    (x : Vertex H W → ℝ) (c : Cell H W) :
    (x (master c) / profile (master c) - x payload) ^ 2 ≤ 10 * defect phase x := by
  have hH : 0 < H := lt_of_lt_of_le (NeZero.pos W) hWH
  let : NeZero H := ⟨Nat.ne_of_gt hH⟩
  have hz : masterArray x 0 0 = x seed := by simp [masterArray, seed, wrap]
  have h := CylinderNormalizedEnergy.master_bound H W (NeZero.pos W) hWH
    (masterArray x) (horizontalArray x) (outputArray x) (x payload) (phaseDefect phase x)
    (phaseDefect_nonneg phase x) (by simpa only [hz] using phase_anchor_bound phase x)
    c.1.val c.2.val (by omega) c.2.isLt
  rw [← defect_formula] at h
  simpa only [masterArray_cell, inverseGain_eq, profile_master, div_eq_mul_inv,
    one_mul, mul_comm] using h

theorem normalized_copy_bound (r a b o D : ℝ) (hr : r ^ 2 ≤ 1)
    (hm : (r * b - o) ^ 2 ≤ 10 * D) (hc : (a - b) ^ 2 ≤ D) :
    (r * a - o) ^ 2 ≤ 22 * D := by
  have hs : (r * a - r * b) ^ 2 ≤ D := by
    calc
      _ = r ^ 2 * (a - b) ^ 2 := by ring
      _ ≤ 1 * (a - b) ^ 2 := mul_le_mul_of_nonneg_right hr (sq_nonneg _)
      _ ≤ D := by simpa using hc
  nlinarith [EffectiveEnergy.horizontal_copy_bound (r * a) (r * b) o]

theorem horizontal_oscillation [NeZero W] (phase : Bool) (hWH : W ≤ H)
    (x : Vertex H W → ℝ) (c : Cell H W) :
    (x (horizontal c) / profile (horizontal c) - x payload) ^ 2 ≤ 22 * defect phase x := by
  have hm := master_oscillation phase hWH x c
  have hc := horizontal_copy_square phase x c
  have hr : inverseGain c.1.val ^ 2 ≤ 1 := by
    rw [inverseGain_sq]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hn := normalized_copy_bound (inverseGain c.1.val) (x (horizontal c))
    (x (master c)) (x payload) (defect phase x) hr
    (by simpa only [profile_master, inverseGain_eq, div_eq_mul_inv, one_mul, mul_comm] using hm) hc
  simpa only [profile_horizontal, inverseGain_eq, div_eq_mul_inv, one_mul, mul_comm] using hn

theorem output_oscillation [NeZero W] (phase : Bool) (hWH : W ≤ H)
    (x : Vertex H W → ℝ) (c : Event H W) :
    (x (output c) / profile (output c) - x payload) ^ 2 ≤ 22 * defect phase x := by
  have hm := master_oscillation phase hWH x (before c)
  have hc := output_copy_square phase x c
  have hr : inverseGain c.1.val ^ 2 ≤ 1 := by
    rw [inverseGain_sq]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hn := normalized_copy_bound (inverseGain c.1.val) (x (output c))
    (x (master (before c))) (x payload) (defect phase x) hr
    (by simpa only [profile_master, before, Fin.val_castSucc, inverseGain_eq,
      div_eq_mul_inv, one_mul, mul_comm] using hm) hc
  simpa only [profile_output, inverseGain_eq, div_eq_mul_inv, one_mul, mul_comm] using hn

/-- Signed oscillation on every actual physical coordinate, with the
fixed constant 32 used in the strengthened theorem. -/
theorem oscillation [NeZero W] (phase : Bool) (hWH : W ≤ H)
    (x : Vertex H W → ℝ) (v : Vertex H W) :
    (x v / profile v - x payload) ^ 2 ≤ 32 * defect phase x := by
  have hn := defect_nonneg phase x
  rcases v with c | c | c | i
  · change (x (master c) / profile (master c) - x payload) ^ 2 ≤ _
    nlinarith [master_oscillation phase hWH x c]
  · change (x (horizontal c) / profile (horizontal c) - x payload) ^ 2 ≤ _
    nlinarith [horizontal_oscillation phase hWH x c]
  · change (x (output c) / profile (output c) - x payload) ^ 2 ≤ _
    nlinarith [output_oscillation phase hWH x c]
  · fin_cases i
    · change (x payload / profile payload - x payload) ^ 2 ≤ _
      simp only [profile_payload, div_one, sub_self, zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (by norm_num) hn
    · have hp := (phase_port_bound phase x 0).trans (module_bounds phase x).2.2.2.2
      change (x (phasePort 0) / profile (phasePort 0) - x payload) ^ 2 ≤ _
      simp only [profile_phasePort, div_one]
      linarith
    · have hp := (phase_port_bound phase x 1).trans (module_bounds phase x).2.2.2.2
      change (x (phasePort 1) / profile (phasePort 1) - x payload) ^ 2 ≤ _
      simp only [profile_phasePort, div_one]
      linarith

theorem defect_scale [NeZero W] (phase : Bool) (x : Vertex H W → ℝ) (a : ℝ) :
    defect phase (fun v => a * x v) = a ^ 2 * defect phase x := by
  cases phase <;> simp only [defect, Bool.false_eq_true, ↓reduceIte,
    PhysicalHomogeneity.matchingDefect_scale, PhysicalHomogeneity.starDefect_scale] <;> ring

/-- The actual seven physical defect forms have exactly the one-dimensional
kernel generated by the positive row-doubling vector. -/
theorem kernel_iff [NeZero W] (phase : Bool) (hWH : W ≤ H) (x : Vertex H W → ℝ) :
    defect phase x = 0 ↔ ∃ a : ℝ, ∀ v, x v = a * profile v := by
  constructor
  · intro hz
    refine ⟨x payload, fun v => ?_⟩
    have h := oscillation phase hWH x v
    rw [hz, mul_zero] at h
    have he : x v / profile v = x payload := by nlinarith [sq_nonneg (x v / profile v-x payload)]
    exact (div_eq_iff (ne_of_gt (profile_pos v))).mp he
  · rintro ⟨a, ha⟩
    have hx : x = fun v => a * profile v := funext ha
    rw [hx, defect_scale, profile_defect_zero, mul_zero]

end TuranUniversality.StructuralThree.CylinderPhysicalModel
