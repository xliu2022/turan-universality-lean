module

public import TuranUniversality.StructuralThree.EffectiveEnergy
public import TuranUniversality.StructuralThree.PhaseTemplates

@[expose] public section

/-! # Uniform signed estimates on a completed doubling cylinder

The estimates use the actual finite sums of copy and time-star errors.
They hold for signed weights. Horizontal coordinates are read periodically
when this arithmetic model is instantiated on the finite physical carrier.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.CylinderNormalizedEnergy

open scoped BigOperators

def inverseGain (t : ℕ) : ℝ := (1 / 2) ^ t

theorem inverseGain_eq (t : ℕ) : inverseGain t = 1 / (2 : ℝ) ^ t := by
  simp [inverseGain]

theorem inverseGain_sq (t : ℕ) : inverseGain t ^ 2 = (1 / 4 : ℝ) ^ t := by
  unfold inverseGain
  rw [← pow_mul, Nat.mul_comm t 2, pow_mul]
  norm_num

theorem geometric_sum (n : ℕ) :
    (∑ s ∈ Finset.range n, (1 / 4 : ℝ) ^ (s + 1)) =
      (1 - (1 / 4 : ℝ) ^ n) / 3 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

theorem geometric_sum_le (n : ℕ) :
    (∑ s ∈ Finset.range n, inverseGain (s + 1) ^ 2) ≤ 1 / 3 := by
  simp_rw [inverseGain_sq]
  rw [geometric_sum]
  have h := pow_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num) n
  linarith

theorem width_at_top (H W : ℕ) (hWH : W ≤ H) :
    (W : ℝ) * inverseGain H ^ 2 ≤ 1 / 4 := by
  have hn : ∀ n : ℕ, (n : ℝ) * (1 / 4 : ℝ) ^ n ≤ 1 / 4 := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      by_cases hz : n = 0
      · subst n; norm_num
      · have hpos : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
        have hp := pow_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num) n
        rw [Nat.cast_add, Nat.cast_one, pow_succ]
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ 3 * n - 1 by linarith) hp]
  rw [inverseGain_sq]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hWH)
    (pow_nonneg (by norm_num) H)).trans (hn H)

def normalize (a : ℕ → ℝ) (t : ℕ) : ℝ := inverseGain t * a t

theorem normalized_step (a : ℕ → ℝ) (s : ℕ) :
    inverseGain (s + 1) * (2 * a s - a (s + 1)) =
      normalize a s - normalize a (s + 1) := by
  simp only [inverseGain, normalize, pow_succ]
  ring

theorem vertical_telescope (a : ℕ → ℝ) (t H : ℕ) (ht : t ≤ H) :
    (∑ s ∈ Finset.Ico t H, inverseGain (s + 1) * (2 * a s - a (s + 1))) =
      normalize a t - normalize a H := by
  simp_rw [normalized_step]
  rw [Finset.sum_Ico_eq_sub _ ht]
  have htelescope (n : ℕ) :
      (∑ s ∈ Finset.range n, (normalize a s - normalize a (s + 1))) =
        normalize a 0 - normalize a n := by
    have h := Finset.sum_range_sub (normalize a) n
    rw [Finset.sum_sub_distrib] at h ⊢
    linarith
  rw [htelescope, htelescope]
  ring

/-- The normalized error along any vertical subinterval has a uniform
coefficient norm, including empty intervals. -/
theorem vertical_bound (a : ℕ → ℝ) (t H : ℕ) (ht : t ≤ H) :
    (normalize a t - normalize a H) ^ 2 ≤
      (∑ s ∈ Finset.range H, (2 * a s - a (s + 1)) ^ 2) / 3 := by
  have hsub : Finset.Ico t H ⊆ Finset.range H := by
    intro s hs
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2
  have hc : (∑ s ∈ Finset.Ico t H, inverseGain (s + 1) ^ 2) ≤ 1 / 3 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
      (geometric_sum_le H)
  have he : (∑ s ∈ Finset.Ico t H, (2 * a s - a (s + 1)) ^ 2) ≤
      ∑ s ∈ Finset.range H, (2 * a s - a (s + 1)) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico t H)
    (fun s => inverseGain (s + 1)) (fun s => 2 * a s - a (s + 1))
  rw [vertical_telescope a t H ht] at hcs
  calc
    _ ≤ _ := hcs
    _ ≤ (1 / 3 : ℝ) * ∑ s ∈ Finset.range H, (2 * a s - a (s + 1)) ^ 2 :=
      mul_le_mul hc he (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
    _ = _ := by ring

theorem horizontal_bound (a : ℕ → ℝ) (H W i : ℕ) (hWH : W ≤ H) (hi : i ≤ W) :
    (inverseGain H * (a i - a 0)) ^ 2 ≤
      (∑ j ∈ Finset.range W, (a j - a (j + 1)) ^ 2) / 4 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range i)
    (fun _ => (1 : ℝ)) (fun j => a j - a (j + 1))
  have htel : (∑ j ∈ Finset.range i, (a j - a (j + 1))) = a 0 - a i := by
    have h := Finset.sum_range_sub a i
    rw [Finset.sum_sub_distrib] at h ⊢
    linarith
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, htel] at hcs
  have he : (∑ j ∈ Finset.range i, (a j - a (j + 1)) ^ 2) ≤
      ∑ j ∈ Finset.range W, (a j - a (j + 1)) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi) (fun _ _ _ => sq_nonneg _)
  have hc := width_at_top H i (hi.trans hWH)
  have hen : 0 ≤ ∑ j ∈ Finset.range W, (a j - a (j + 1)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ = inverseGain H ^ 2 * (a 0 - a i) ^ 2 := by ring
    _ ≤ inverseGain H ^ 2 * ((i : ℝ) * ∑ j ∈ Finset.range i,
        (a j - a (j + 1)) ^ 2) := mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ ≤ (i : ℝ) * inverseGain H ^ 2 *
        ∑ j ∈ Finset.range W, (a j - a (j + 1)) ^ 2 := by
      rw [← mul_assoc, mul_comm (inverseGain H ^ 2)]
      exact mul_le_mul_of_nonneg_left he (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    _ ≤ (1 / 4 : ℝ) * ∑ j ∈ Finset.range W, (a j - a (j + 1)) ^ 2 :=
      mul_le_mul_of_nonneg_right hc hen
    _ = _ := by ring

def rectangle (T W : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ t ∈ Finset.range T, ∑ i ∈ Finset.range W, (f t i) ^ 2

theorem rectangle_nonneg (T W : ℕ) (f : ℕ → ℕ → ℝ) : 0 ≤ rectangle T W f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem rectangle_mono (T U W : ℕ) (hTU : T ≤ U) (f : ℕ → ℕ → ℝ) :
    rectangle T W f ≤ rectangle U W f :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hTU)
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem row_le_rectangle (T W t : ℕ) (ht : t < T) (f : ℕ → ℕ → ℝ) :
    (∑ i ∈ Finset.range W, (f t i) ^ 2) ≤ rectangle T W f :=
  Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.mem_range.mpr ht)

theorem column_le_rectangle (T W i : ℕ) (hi : i < W) (f : ℕ → ℕ → ℝ) :
    (∑ t ∈ Finset.range T, (f t i) ^ 2) ≤ rectangle T W f := by
  apply Finset.sum_le_sum
  intro t _
  exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr hi)

theorem point_le_rectangle (T W t i : ℕ) (ht : t < T) (hi : i < W)
    (f : ℕ → ℕ → ℝ) : (f t i) ^ 2 ≤ rectangle T W f :=
  (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr hi)).trans
    (row_le_rectangle T W t ht f)

def copyHorizontal (H W : ℕ) (m p : ℕ → ℕ → ℝ) : ℝ :=
  rectangle (H + 1) W (fun t i => m t i - p t i)

def nextHorizontal (H W : ℕ) (m p : ℕ → ℕ → ℝ) : ℝ :=
  rectangle (H + 1) W (fun t i => p t i - m t (i + 1))

def copyOutput (H W : ℕ) (m b : ℕ → ℕ → ℝ) : ℝ :=
  rectangle H W (fun t i => m t i - b t i)

def timeError (H W : ℕ) (m p b : ℕ → ℕ → ℝ) : ℝ :=
  rectangle H W (fun t i => p t i + b t i - m (t + 1) i)

def horizontalEnergy (H W : ℕ) (m : ℕ → ℕ → ℝ) : ℝ :=
  rectangle (H + 1) W (fun t i => m t i - m t (i + 1))

def verticalEnergy (H W : ℕ) (m : ℕ → ℕ → ℝ) : ℝ :=
  rectangle H W (fun t i => 2 * m t i - m (t + 1) i)

theorem horizontal_energy_bound (H W : ℕ) (m p : ℕ → ℕ → ℝ) :
    horizontalEnergy H W m ≤ 2 * (copyHorizontal H W m p + nextHorizontal H W m p) := by
  unfold horizontalEnergy copyHorizontal nextHorizontal rectangle
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [EffectiveEnergy.horizontal_copy_bound (m t i) (p t i) (m t (i + 1))]

theorem vertical_energy_bound (H W : ℕ) (m p b : ℕ → ℕ → ℝ) :
    verticalEnergy H W m ≤
      3 * (copyHorizontal H W m p + copyOutput H W m b + timeError H W m p b) := by
  have hm := rectangle_mono H (H + 1) W (by omega) (fun t i => m t i - p t i)
  have hs : verticalEnergy H W m ≤
      3 * (rectangle H W (fun t i => m t i - p t i) +
        copyOutput H W m b + timeError H W m p b) := by
    unfold verticalEnergy copyOutput timeError rectangle
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    nlinarith [EffectiveEnergy.vertical_copy_bound (m t i) (p t i) (b t i) (m (t + 1) i)]
  change _ ≤ copyHorizontal H W m p at hm
  linarith

/-- Four signed path pieces can be combined without any edge-disjointness
assumption between the two vertical paths. -/
theorem four_piece_bound (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-d),
    sq_nonneg (b-c), sq_nonneg (b-d), sq_nonneg (c-d)]

theorem master_bound (H W : ℕ) (hW : 0 < W) (hWH : W ≤ H)
    (m p b : ℕ → ℕ → ℝ) (o phaseD : ℝ)
    (hphase : 0 ≤ phaseD) (hanchor : (m 0 0 - o) ^ 2 ≤ 2 * phaseD)
    (t i : ℕ) (ht : t ≤ H) (hi : i < W) :
    (inverseGain t * m t i - o) ^ 2 ≤
      10 * (copyHorizontal H W m p + nextHorizontal H W m p +
        copyOutput H W m b + timeError H W m p b + phaseD) := by
  have hu := vertical_bound (fun s => m s 0) 0 H (Nat.zero_le _)
  have hd := vertical_bound (fun s => m s i) t H ht
  have huc := column_le_rectangle H W 0 hW (fun s j => 2 * m s j - m (s + 1) j)
  have hdc := column_le_rectangle H W i hi (fun s j => 2 * m s j - m (s + 1) j)
  have hh := horizontal_bound (m H) H W i hWH hi.le
  have hr := row_le_rectangle (H + 1) W H (by omega) (fun s j => m s j - m s (j + 1))
  have hv := vertical_energy_bound H W m p b
  have he := horizontal_energy_bound H W m p
  have h4 := four_piece_bound
    (inverseGain t * m t i - inverseGain H * m H i)
    (inverseGain H * m H i - inverseGain H * m H 0)
    (inverseGain H * m H 0 - m 0 0) (m 0 0 - o)
  have hnJ := rectangle_nonneg (H + 1) W (fun s j => m s j - p s j)
  have hnR := rectangle_nonneg (H + 1) W (fun s j => p s j - m s (j + 1))
  have hnK := rectangle_nonneg H W (fun s j => m s j - b s j)
  have hnT := rectangle_nonneg H W (fun s j => p s j + b s j - m (s + 1) j)
  simp only [normalize, inverseGain, pow_zero, one_mul] at hu hd
  change _ ≤ verticalEnergy H W m at huc hdc
  change _ ≤ horizontalEnergy H W m at hr
  change 0 ≤ copyHorizontal H W m p at hnJ
  change 0 ≤ nextHorizontal H W m p at hnR
  change 0 ≤ copyOutput H W m b at hnK
  change 0 ≤ timeError H W m p b at hnT
  change ((1 / 2 : ℝ) ^ t * m t i - o) ^ 2 ≤ _
  unfold inverseGain at hh h4
  nlinarith

end TuranUniversality.StructuralThree.CylinderNormalizedEnergy
