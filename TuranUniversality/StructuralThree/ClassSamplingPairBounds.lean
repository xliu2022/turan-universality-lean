module

public import TuranUniversality.StructuralThree.ClassSamplingBounds
public import TuranUniversality.StructuralThree.IndependentSampleCoverage

@[expose] public section

/-! # Pair probabilities for selected classes and residual samples

Selected class probabilities are aggregated before they are bounded. This
avoids a factor equal to the number of selected classes. The only extra
residual term is collision inside an unselected class; it is bounded by
the largest unselected class mass times the total residual mass.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClassSamplingPairBounds

open scoped BigOperators Classical
open ClassRepresentativeSampling IndependentVectorSampling

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe u v w
variable {V : Type u} [Fintype V] [DecidableEq V] {J : Type v} [DecidableEq J]

def pair (K : V → V → ℝ) (f g : V → ℝ) : ℝ := ∑ a,∑ b,f a * g b * K a b

def badKernel (A : V → V → Prop) (a b : V) : ℝ := if A a b then 0 else 1

def crossKernel (c : V → J) (A : V → V → Prop) (a b : V) : ℝ :=
  if c a = c b then 0 else badKernel A a b

def crossMass (c : V → J) (A : V → V → Prop) (x : V → ℝ) : ℝ :=
  pair (crossKernel c A) x x

omit [DecidableEq V] in
theorem crossMass_eq (c : V → J) (A : V → V → Prop) (x : V → ℝ) :
    crossMass c A x = ∑ a,∑ b,if c a ≠ c b ∧ ¬ A a b then x a * x b else 0 := by
  unfold crossMass pair
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases hc : c a = c b <;> by_cases hA : A a b <;>
    simp [crossKernel,badKernel,hc,hA]

def heavy (c : V → J) (x : V → ℝ) (S : Finset J) (a₀ : V) (j : ↥S) : V → ℝ :=
  normalize (cell c x j.val) a₀

def light (c : V → J) (x : V → ℝ) (S : Finset J) (a₀ : V) : V → ℝ :=
  normalize (residual c x S) a₀

omit [DecidableEq V] [DecidableEq J] in
theorem pair_nonneg (K : V → V → ℝ) (hK : ∀ a b,0 ≤ K a b)
    (f g : V → ℝ) (hf : ∀ a,0 ≤ f a) (hg : ∀ b,0 ≤ g b) : 0 ≤ pair K f g :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hf a) (hg b)) (hK a b)

omit [DecidableEq V] [DecidableEq J] in
theorem pair_mono (K : V → V → ℝ) (hK : ∀ a b,0 ≤ K a b)
    {f g f' g' : V → ℝ} (hf : ∀ a,0 ≤ f a) (hg : ∀ b,0 ≤ g b)
    (hff : ∀ a,f a ≤ f' a) (hgg : ∀ b,g b ≤ g' b) : pair K f g ≤ pair K f' g' :=
  Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_right (mul_le_mul (hff a) (hgg b) (hg b) ((hf a).trans (hff a))) (hK a b)

omit [DecidableEq V] [DecidableEq J] in
theorem pair_kernel_mono {K L : V → V → ℝ} (hKL : ∀ a b,K a b ≤ L a b)
    (f g : V → ℝ) (hf : ∀ a,0 ≤ f a) (hg : ∀ b,0 ≤ g b) : pair K f g ≤ pair L f g :=
  Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (hKL a b) (mul_nonneg (hf a) (hg b))

omit [DecidableEq V] [DecidableEq J] in
theorem pair_div (K : V → V → ℝ) (f g : V → ℝ) (a b : ℝ) :
    pair K (fun v => f v / a) (fun v => g v / b) = pair K f g / (a*b) := by
  unfold pair
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  ring

omit [DecidableEq V] [DecidableEq J] in
theorem pair_sum_left {I : Type w} [Fintype I] (K : V → V → ℝ)
    (f : I → V → ℝ) (g : V → ℝ) :
    (∑ i,pair K (f i) g) = pair K (fun a => ∑ i,f i a) g := by
  unfold pair
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_mul,Finset.sum_mul]

omit [DecidableEq V] [DecidableEq J] in
theorem pair_sum_right {I : Type w} [Fintype I] (K : V → V → ℝ)
    (f : V → ℝ) (g : I → V → ℝ) :
    (∑ i,pair K f (g i)) = pair K f (fun b => ∑ i,g i b) := by
  unfold pair
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum,Finset.sum_mul]

omit [Fintype V] [DecidableEq V] [DecidableEq J] in
theorem badKernel_nonneg (A : V → V → Prop) (a b : V) : 0 ≤ badKernel A a b := by
  unfold badKernel
  split_ifs <;> norm_num

omit [Fintype V] [DecidableEq V] [DecidableEq J] in
theorem badKernel_le_one (A : V → V → Prop) (a b : V) : badKernel A a b ≤ 1 := by
  unfold badKernel
  split_ifs <;> norm_num

omit [Fintype V] [DecidableEq V] in
theorem crossKernel_nonneg (c : V → J) (A : V → V → Prop) (a b : V) :
    0 ≤ crossKernel c A a b := by
  unfold crossKernel
  split_ifs <;> first | exact badKernel_nonneg A a b | rfl

theorem heavy_nonneg (c : V → J) (x : V → ℝ) (hx : ∀ v,0 ≤ x v)
    (S : Finset J) (a₀ : V) (j : ↥S) (v : V) : 0 ≤ heavy c x S a₀ j v :=
  (normalize_probability _ (cell_nonneg c x hx j.val) a₀).1 v

theorem light_nonneg (c : V → J) (x : V → ℝ) (hx : ∀ v,0 ≤ x v)
    (S : Finset J) (a₀ v : V) : 0 ≤ light c x S a₀ v :=
  (normalize_probability _ (residual_nonneg c x hx S) a₀).1 v

theorem heavy_eq (c : V → J) (x : V → ℝ) (S : Finset J) (a₀ : V)
    (j : ↥S) (hm : mass (cell c x j.val) ≠ 0) (v : V) :
    heavy c x S a₀ j v = cell c x j.val v / mass (cell c x j.val) := by
  simp only [heavy,IndependentVectorSampling.normalize,ite_eq_right hm]

theorem light_eq (c : V → J) (x : V → ℝ) (S : Finset J) (a₀ : V)
    (hb : mass (residual c x S) ≠ 0) (v : V) :
    light c x S a₀ v = residual c x S v / mass (residual c x S) := by
  simp only [light,IndependentVectorSampling.normalize,ite_eq_right hb]

theorem heavy_zero (c : V → J) (x : V → ℝ) (S : Finset J) (a₀ : V)
    (j : ↥S) (hm : mass (cell c x j.val) ≠ 0) (v : V) (hv : c v ≠ j.val) :
    heavy c x S a₀ j v = 0 := by
  simp only [heavy_eq c x S a₀ j hm v,cell,ite_eq_right hv,zero_div]

theorem light_zero (c : V → J) (x : V → ℝ) (S : Finset J) (a₀ : V)
    (hb : mass (residual c x S) ≠ 0) (v : V) (hv : c v ∈ S) :
    light c x S a₀ v = 0 := by
  simp only [light_eq c x S a₀ hb v,ClassRepresentativeSampling.residual,ite_eq_left hv,zero_div]

theorem sum_heavy_le (c : V → J) (x : V → ℝ) (hx : ∀ v,0 ≤ x v)
    (S : Finset J) (a₀ : V) (τ : ℝ) (hτ : 0 < τ)
    (hheavy : ∀ j ∈ S,τ ≤ mass (cell c x j)) (v : V) :
    (∑ j : ↥S,heavy c x S a₀ j v) ≤ x v / τ := by
  calc
    _ ≤ ∑ j : ↥S,cell c x j.val v / τ := by
      apply Finset.sum_le_sum
      intro j _
      rw [heavy_eq c x S a₀ j (ne_of_gt (hτ.trans_le (hheavy j.val j.property))) v]
      exact div_le_div_of_nonneg_left (cell_nonneg c x hx j.val v) hτ (hheavy j.val j.property)
    _ = (∑ j : ↥S,cell c x j.val v) / τ := (Finset.sum_div _ _ _).symm
    _ ≤ x v / τ := by
      rw [sum_cell]
      apply div_le_div_of_nonneg_right _ hτ.le
      split_ifs <;> first | exact le_rfl | exact hx v

theorem light_le (c : V → J) (x : V → ℝ) (hx : ∀ v,0 ≤ x v)
    (S : Finset J) (a₀ : V) (hb : 0 < mass (residual c x S)) (v : V) :
    light c x S a₀ v ≤ x v / mass (residual c x S) := by
  rw [light_eq c x S a₀ (ne_of_gt hb) v]
  apply div_le_div_of_nonneg_right _ hb.le
  unfold ClassRepresentativeSampling.residual
  split_ifs <;> first | exact le_rfl | exact hx v

omit [DecidableEq V] in
theorem pair_cross_of_separated (c : V → J) (A : V → V → Prop) (f g : V → ℝ)
    (hsep : ∀ a b,c a = c b → f a = 0 ∨ g b = 0) :
    pair (badKernel A) f g = pair (crossKernel c A) f g := by
  unfold pair
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases hab : c a = c b
  · rcases hsep a b hab with hf | hg
    · simp only [crossKernel,ite_eq_left hab,hf,mul_zero,zero_mul]
    · simp only [crossKernel,ite_eq_left hab,hg,mul_zero,zero_mul]
  · simp only [crossKernel,ite_eq_right hab]

theorem heavy_pair_cross (c : V → J) (A : V → V → Prop) (x : V → ℝ)
    (S : Finset J) (a₀ : V) (hpos : ∀ j ∈ S,0 < mass (cell c x j))
    (j k : ↥S) (hjk : j ≠ k) :
    pair (badKernel A) (heavy c x S a₀ j) (heavy c x S a₀ k) =
      pair (crossKernel c A) (heavy c x S a₀ j) (heavy c x S a₀ k) := by
  apply pair_cross_of_separated
  intro a b hab
  by_cases ha : c a = j.val
  · have hb : c b ≠ k.val := fun hb => hjk (Subtype.ext (ha.symm.trans (hab.trans hb)))
    exact Or.inr (heavy_zero c x S a₀ k (ne_of_gt (hpos k.val k.property)) b hb)
  · exact Or.inl (heavy_zero c x S a₀ j (ne_of_gt (hpos j.val j.property)) a ha)

theorem heavy_light_cross (c : V → J) (A : V → V → Prop) (x : V → ℝ)
    (S : Finset J) (a₀ : V) (j : ↥S) (hj : 0 < mass (cell c x j.val))
    (hb : 0 < mass (residual c x S)) :
    pair (badKernel A) (heavy c x S a₀ j) (light c x S a₀) =
      pair (crossKernel c A) (heavy c x S a₀ j) (light c x S a₀) := by
  apply pair_cross_of_separated
  intro a b hab
  by_cases ha : c a = j.val
  · exact Or.inr (light_zero c x S a₀ (ne_of_gt hb) b (hab ▸ ha ▸ j.property))
  · exact Or.inl (heavy_zero c x S a₀ j (ne_of_gt hj) a ha)

theorem light_heavy_cross (c : V → J) (A : V → V → Prop) (x : V → ℝ)
    (S : Finset J) (a₀ : V) (j : ↥S) (hj : 0 < mass (cell c x j.val))
    (hb : 0 < mass (residual c x S)) :
    pair (badKernel A) (light c x S a₀) (heavy c x S a₀ j) =
      pair (crossKernel c A) (light c x S a₀) (heavy c x S a₀ j) := by
  apply pair_cross_of_separated
  intro a b hab
  by_cases hb' : c b = j.val
  · exact Or.inl (light_zero c x S a₀ (ne_of_gt hb) a (hab.symm ▸ hb' ▸ j.property))
  · exact Or.inr (heavy_zero c x S a₀ j (ne_of_gt hj) b hb')

theorem heavy_pairs_le (c : V → J) (A : V → V → Prop) (x : V → ℝ) (hx : ∀ v,0 ≤ x v)
    (S : Finset J) (a₀ : V) (τ : ℝ) (hτ : 0 < τ)
    (hheavy : ∀ j ∈ S,τ ≤ mass (cell c x j)) :
    (∑ j : ↥S,∑ k : ↥S,if j = k then 0 else
      pair (badKernel A) (heavy c x S a₀ j) (heavy c x S a₀ k)) ≤ crossMass c A x / τ ^ 2 := by
  have hpos j hj := hτ.trans_le (hheavy j hj)
  have hn v : 0 ≤ ∑ j : ↥S,heavy c x S a₀ j v :=
    Finset.sum_nonneg fun j _ => heavy_nonneg c x hx S a₀ j v
  calc
    _ ≤ ∑ j : ↥S,∑ k : ↥S,pair (crossKernel c A) (heavy c x S a₀ j) (heavy c x S a₀ k) := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      by_cases hjk : j = k
      · rw [ite_eq_left hjk]
        exact pair_nonneg _ (crossKernel_nonneg c A) _ _
          (heavy_nonneg c x hx S a₀ j) (heavy_nonneg c x hx S a₀ k)
      · rw [ite_eq_right hjk,heavy_pair_cross c A x S a₀ hpos j k hjk]
    _ = pair (crossKernel c A) (fun v => ∑ j : ↥S,heavy c x S a₀ j v)
        (fun v => ∑ j : ↥S,heavy c x S a₀ j v) := by
      simp_rw [pair_sum_right]
      rw [pair_sum_left]
    _ ≤ pair (crossKernel c A) (fun v => x v / τ) (fun v => x v / τ) :=
      pair_mono _ (crossKernel_nonneg c A) hn hn
        (sum_heavy_le c x hx S a₀ τ hτ hheavy) (sum_heavy_le c x hx S a₀ τ hτ hheavy)
    _ = _ := by rw [pair_div,pow_two]; rfl

theorem heavy_light_le (c : V → J) (A : V → V → Prop) (x : V → ℝ) (hx : ∀ v,0 ≤ x v)
    (S : Finset J) (a₀ : V) (τ : ℝ) (hτ : 0 < τ)
    (hheavy : ∀ j ∈ S,τ ≤ mass (cell c x j)) (hb : 0 < mass (residual c x S)) :
    (∑ j : ↥S,pair (badKernel A) (heavy c x S a₀ j) (light c x S a₀)) ≤
      crossMass c A x / (τ * mass (residual c x S)) := by
  calc
    _ = ∑ j : ↥S,pair (crossKernel c A) (heavy c x S a₀ j) (light c x S a₀) :=
      Finset.sum_congr rfl fun j _ => heavy_light_cross c A x S a₀ j
        (hτ.trans_le (hheavy j.val j.property)) hb
    _ = pair (crossKernel c A) (fun v => ∑ j : ↥S,heavy c x S a₀ j v) (light c x S a₀) :=
      pair_sum_left _ _ _
    _ ≤ pair (crossKernel c A) (fun v => x v / τ) (fun v => x v / mass (residual c x S)) :=
      pair_mono _ (crossKernel_nonneg c A)
        (fun v => Finset.sum_nonneg fun j _ => heavy_nonneg c x hx S a₀ j v)
        (light_nonneg c x hx S a₀) (sum_heavy_le c x hx S a₀ τ hτ hheavy)
        (light_le c x hx S a₀ hb)
    _ = _ := pair_div _ _ _ _ _

theorem light_heavy_le (c : V → J) (A : V → V → Prop) (x : V → ℝ) (hx : ∀ v,0 ≤ x v)
    (S : Finset J) (a₀ : V) (τ : ℝ) (hτ : 0 < τ)
    (hheavy : ∀ j ∈ S,τ ≤ mass (cell c x j)) (hb : 0 < mass (residual c x S)) :
    (∑ j : ↥S,pair (badKernel A) (light c x S a₀) (heavy c x S a₀ j)) ≤
      crossMass c A x / (τ * mass (residual c x S)) := by
  calc
    _ = ∑ j : ↥S,pair (crossKernel c A) (light c x S a₀) (heavy c x S a₀ j) :=
      Finset.sum_congr rfl fun j _ => light_heavy_cross c A x S a₀ j
        (hτ.trans_le (hheavy j.val j.property)) hb
    _ = pair (crossKernel c A) (light c x S a₀) (fun v => ∑ j : ↥S,heavy c x S a₀ j v) :=
      pair_sum_right _ _ _
    _ ≤ pair (crossKernel c A) (fun v => x v / mass (residual c x S)) (fun v => x v / τ) :=
      pair_mono _ (crossKernel_nonneg c A) (light_nonneg c x hx S a₀)
        (fun v => Finset.sum_nonneg fun j _ => heavy_nonneg c x hx S a₀ j v)
        (light_le c x hx S a₀ hb) (sum_heavy_le c x hx S a₀ τ hτ hheavy)
    _ = _ := by rw [pair_div,mul_comm τ]; rfl

omit [Fintype V] [DecidableEq V] in
theorem residual_le (c : V → J) (x : V → ℝ) (hx : ∀ v,0 ≤ x v) (S : Finset J) (v : V) :
    residual c x S v ≤ x v := by
  unfold ClassRepresentativeSampling.residual
  split_ifs <;> first | exact hx v | exact le_rfl

omit [DecidableEq V] [DecidableEq J] in
theorem pair_kernel_add (K L : V → V → ℝ) (f g : V → ℝ) :
    pair (fun a b => K a b + L a b) f g = pair K f g + pair L f g := by
  simp only [pair,mul_add,Finset.sum_add_distrib]

omit [DecidableEq V] in
theorem residual_within_le (c : V → J) (x : V → ℝ) (hx : ∀ v,0 ≤ x v)
    (S : Finset J) (τ : ℝ) (hlight : ∀ j,j ∉ S → mass (cell c x j) ≤ τ) :
    pair (fun a b => if c a = c b then 1 else 0) (residual c x S) (residual c x S) ≤
      τ * mass (residual c x S) := by
  have hr (a : V) (ha : c a ∉ S) :
      (∑ b,residual c x S b * if c a = c b then (1 : ℝ) else 0) ≤ τ := by
    calc
      _ ≤ ∑ b,x b * if c a = c b then (1 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro b _
        apply mul_le_mul_of_nonneg_right (residual_le c x hx S b)
        split_ifs <;> norm_num
      _ = mass (cell c x (c a)) := by
        unfold mass cell
        apply Finset.sum_congr rfl
        intro b _
        by_cases hab : c a = c b
        · simp only [hab,ite_true,mul_one]
        · simp only [hab,Ne.symm hab,ite_false,mul_zero]
      _ ≤ τ := hlight (c a) ha
  calc
    _ = ∑ a,residual c x S a * ∑ b,residual c x S b * if c a = c b then (1 : ℝ) else 0 := by
      simp only [pair,Finset.mul_sum,mul_assoc]
    _ ≤ ∑ a,residual c x S a * τ := by
      apply Finset.sum_le_sum
      intro a _
      by_cases ha : c a ∈ S
      · simp only [ClassRepresentativeSampling.residual,ite_eq_left ha,zero_mul,le_refl]
      · exact mul_le_mul_of_nonneg_left (hr a ha) (residual_nonneg c x hx S a)
    _ = _ := by rw [← Finset.sum_mul]; unfold mass; ring

omit [DecidableEq V] in
theorem residual_bad_le (c : V → J) (A : V → V → Prop) (x : V → ℝ) (hx : ∀ v,0 ≤ x v)
    (S : Finset J) (τ : ℝ) (hlight : ∀ j,j ∉ S → mass (cell c x j) ≤ τ) :
    pair (badKernel A) (residual c x S) (residual c x S) ≤
      crossMass c A x + τ * mass (residual c x S) := by
  have hsplit a b : badKernel A a b ≤ crossKernel c A a b + (if c a = c b then 1 else 0) := by
    by_cases hab : c a = c b
    · simpa only [crossKernel,ite_eq_left hab,zero_add] using badKernel_le_one A a b
    · simp only [crossKernel,ite_eq_right hab,add_zero,le_refl]
  have hcross : pair (crossKernel c A) (residual c x S) (residual c x S) ≤ crossMass c A x :=
    pair_mono _ (crossKernel_nonneg c A) (residual_nonneg c x hx S) (residual_nonneg c x hx S)
      (residual_le c x hx S) (residual_le c x hx S)
  have hwithin := residual_within_le c x hx S τ hlight
  calc
    _ ≤ pair (fun a b => crossKernel c A a b + if c a = c b then 1 else 0)
        (residual c x S) (residual c x S) :=
      pair_kernel_mono hsplit _ _ (residual_nonneg c x hx S) (residual_nonneg c x hx S)
    _ = pair (crossKernel c A) (residual c x S) (residual c x S) +
        pair (fun a b => if c a = c b then 1 else 0) (residual c x S) (residual c x S) :=
      pair_kernel_add _ _ _ _
    _ ≤ _ := add_le_add hcross hwithin

theorem light_pair_le (c : V → J) (A : V → V → Prop) (x : V → ℝ) (hx : ∀ v,0 ≤ x v)
    (S : Finset J) (a₀ : V) (τ : ℝ) (hlight : ∀ j,j ∉ S → mass (cell c x j) ≤ τ)
    (hb : 0 < mass (residual c x S)) :
    pair (badKernel A) (light c x S a₀) (light c x S a₀) ≤
      (crossMass c A x + τ * mass (residual c x S)) / mass (residual c x S) ^ 2 := by
  have he : light c x S a₀ = fun v => residual c x S v / mass (residual c x S) :=
    funext (light_eq c x S a₀ (ne_of_gt hb))
  rw [he,pair_div,← pow_two]
  exact div_le_div_of_nonneg_right (residual_bad_le c A x hx S τ hlight) (sq_nonneg _)

end TuranUniversality.StructuralThree.ClassSamplingPairBounds
