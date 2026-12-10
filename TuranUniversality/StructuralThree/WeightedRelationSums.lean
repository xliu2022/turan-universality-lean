module

public import TuranUniversality.StructuralThree.FiniteProductArrayLaw

@[expose] public section

/-! # Weighted pair errors and nontransitive triples

These finite sums use ordered pairs and ordered triples. A bad triple has
its center first: the center is related to both endpoints, which are not
related to one another. The diagonal is retained by the eventual cluster
relation, so the construction applies directly to zero-kernel relations.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.WeightedRelationSums

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {V : Type u}

def mass (S : Finset V) (x : V → ℝ) : ℝ := ∑ a ∈ S,x a

def pairSum (S : Finset V) (x : V → ℝ) (f : V → V → ℝ) : ℝ :=
  ∑ a ∈ S,∑ b ∈ S,x a * x b * f a b

def tripleSum (S : Finset V) (x : V → ℝ) (f : V → V → V → ℝ) : ℝ :=
  ∑ p ∈ S,∑ a ∈ S,∑ b ∈ S,x p * x a * x b * f p a b

def bad (R : V → V → Prop) (p a b : V) : ℝ :=
  if R p a ∧ R p b ∧ ¬ R a b then 1 else 0

def defect (S : Finset V) (x : V → ℝ) (R : V → V → Prop) : ℝ :=
  tripleSum S x (bad R)

def disagreement (R : V → V → Prop) (c : V → V) (a b : V) : ℝ :=
  if (R a b ↔ c a = c b) then 0 else 1

def edit (S : Finset V) (x : V → ℝ) (R : V → V → Prop) (c : V → V) : ℝ :=
  pairSum S x (disagreement R c)

def neighbors (S : Finset V) (R : V → V → Prop) (p : V) : Finset V :=
  S.filter (R p)

def degree (S : Finset V) (x : V → ℝ) (R : V → V → Prop) (p : V) : ℝ :=
  mass (neighbors S R p) x

def pivotError (S : Finset V) (x : V → ℝ) (R : V → V → Prop) (p : V) : ℝ :=
  pairSum S x (fun a b => bad R p a b + bad R a p b + bad R b p a)

theorem mass_nonneg (S : Finset V) (x : V → ℝ) (hx : ∀ a,0 ≤ x a) :
    0 ≤ mass S x := Finset.sum_nonneg fun a _ => hx a

theorem mass_mono {S T : Finset V} (hST : S ⊆ T) (x : V → ℝ) (hx : ∀ a,0 ≤ x a) :
    mass S x ≤ mass T x :=
  Finset.sum_le_sum_of_subset_of_nonneg hST (fun a _ _ => hx a)

theorem bad_nonneg (R : V → V → Prop) (p a b : V) : 0 ≤ bad R p a b := by
  unfold bad
  split_ifs <;> norm_num

theorem disagreement_nonneg (R : V → V → Prop) (c : V → V) (a b : V) :
    0 ≤ disagreement R c a b := by
  unfold disagreement
  split_ifs <;> norm_num

theorem disagreement_le_one (R : V → V → Prop) (c : V → V) (a b : V) :
    disagreement R c a b ≤ 1 := by
  unfold disagreement
  split_ifs <;> norm_num

theorem pairSum_nonneg (S : Finset V) (x : V → ℝ) (hx : ∀ a,0 ≤ x a)
    (f : V → V → ℝ) (hf : ∀ a b,0 ≤ f a b) : 0 ≤ pairSum S x f :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hx a) (hx b)) (hf a b)

theorem pairSum_mono (S : Finset V) (x : V → ℝ) (hx : ∀ a,0 ≤ x a)
    {f g : V → V → ℝ} (hfg : ∀ a ∈ S,∀ b ∈ S,f a b ≤ g a b) :
    pairSum S x f ≤ pairSum S x g :=
  Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
    mul_le_mul_of_nonneg_left (hfg a ha b hb) (mul_nonneg (hx a) (hx b))

theorem pairSum_add (S : Finset V) (x : V → ℝ) (f g : V → V → ℝ) :
    pairSum S x (fun a b => f a b + g a b) = pairSum S x f + pairSum S x g := by
  simp only [pairSum,mul_add,Finset.sum_add_distrib]

theorem pairSum_one (S : Finset V) (x : V → ℝ) :
    pairSum S x (fun _ _ => 1) = mass S x ^ 2 := by
  simp only [pairSum,mul_one,← Finset.mul_sum,← Finset.sum_mul,mass,pow_two]

theorem edit_nonneg (S : Finset V) (x : V → ℝ) (hx : ∀ a,0 ≤ x a)
    (R : V → V → Prop) (c : V → V) : 0 ≤ edit S x R c :=
  pairSum_nonneg S x hx _ (disagreement_nonneg R c)

theorem edit_le_mass_sq (S : Finset V) (x : V → ℝ) (hx : ∀ a,0 ≤ x a)
    (R : V → V → Prop) (c : V → V) : edit S x R c ≤ mass S x ^ 2 := by
  calc
    _ ≤ pairSum S x (fun _ _ => 1) := pairSum_mono S x hx (fun a _ b _ => disagreement_le_one R c a b)
    _ = _ := pairSum_one S x

theorem sum_mask {S T : Finset V} (hTS : T ⊆ S) (f : V → ℝ) :
    (∑ a ∈ S,if a ∈ T then f a else 0) = ∑ a ∈ T,f a := by
  calc
    _ = ∑ a ∈ T,if a ∈ T then f a else 0 :=
      (Finset.sum_subset hTS (fun a _ ha => by simp only [ite_eq_right ha])).symm
    _ = _ := Finset.sum_congr rfl (fun a ha => by simp only [ite_eq_left ha])

theorem pairSum_mask {S T : Finset V} (hTS : T ⊆ S) (x : V → ℝ) (f : V → V → ℝ) :
    pairSum S x (fun a b => if a ∈ T ∧ b ∈ T then f a b else 0) = pairSum T x f := by
  unfold pairSum
  calc
    _ = ∑ a ∈ S,if a ∈ T then ∑ b ∈ T,x a * x b * f a b else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a ∈ T
      · simp only [ha,true_and,ite_true,mul_ite,mul_zero]
        exact sum_mask hTS _
      · simp only [ha,false_and,ite_false,mul_zero,Finset.sum_const_zero]
    _ = _ := sum_mask hTS _

theorem tripleSum_nonneg (S : Finset V) (x : V → ℝ) (hx : ∀ a,0 ≤ x a)
    (f : V → V → V → ℝ) (hf : ∀ p a b,0 ≤ f p a b) : 0 ≤ tripleSum S x f :=
  Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (hx p) (hx a)) (hx b)) (hf p a b)

theorem tripleSum_mono_set {S T : Finset V} (hST : S ⊆ T)
    (x : V → ℝ) (hx : ∀ a,0 ≤ x a) (f : V → V → V → ℝ)
    (hf : ∀ p a b,0 ≤ f p a b) : tripleSum S x f ≤ tripleSum T x f := by
  have hn p a b : 0 ≤ x p * x a * x b * f p a b :=
    mul_nonneg (mul_nonneg (mul_nonneg (hx p) (hx a)) (hx b)) (hf p a b)
  calc
    _ ≤ ∑ p ∈ S,∑ a ∈ S,∑ b ∈ T,x p * x a * x b * f p a b :=
      Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun a _ =>
        Finset.sum_le_sum_of_subset_of_nonneg hST (fun b _ _ => hn p a b)
    _ ≤ ∑ p ∈ S,∑ a ∈ T,∑ b ∈ T,x p * x a * x b * f p a b :=
      Finset.sum_le_sum fun p _ => Finset.sum_le_sum_of_subset_of_nonneg hST
        (fun a _ _ => Finset.sum_nonneg fun b _ => hn p a b)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hST
      (fun p _ _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hn p a b)

theorem defect_nonneg (S : Finset V) (x : V → ℝ) (hx : ∀ a,0 ≤ x a)
    (R : V → V → Prop) : 0 ≤ defect S x R :=
  tripleSum_nonneg S x hx _ (bad_nonneg R)

theorem defect_mono {S T : Finset V} (hST : S ⊆ T)
    (x : V → ℝ) (hx : ∀ a,0 ≤ x a) (R : V → V → Prop) :
    defect S x R ≤ defect T x R :=
  tripleSum_mono_set hST x hx _ (bad_nonneg R)

theorem tripleSum_swap (S : Finset V) (x : V → ℝ) (f : V → V → V → ℝ) :
    tripleSum S x (fun p a b => f a p b) = tripleSum S x f := by
  unfold tripleSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem tripleSum_cycle (S : Finset V) (x : V → ℝ) (f : V → V → V → ℝ) :
    tripleSum S x (fun p a b => f b p a) = tripleSum S x f := by
  unfold tripleSum
  calc
    _ = ∑ p ∈ S,∑ b ∈ S,∑ a ∈ S,x p * x a * x b * f b p a :=
      Finset.sum_congr rfl (fun p _ => Finset.sum_comm)
    _ = ∑ b ∈ S,∑ p ∈ S,∑ a ∈ S,x p * x a * x b * f b p a := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring

theorem pivot_average (S : Finset V) (x : V → ℝ) (R : V → V → Prop) :
    (∑ p ∈ S,x p * pivotError S x R p) = 3 * defect S x R := by
  have he : (∑ p ∈ S,x p * pivotError S x R p) =
      tripleSum S x (bad R) + tripleSum S x (fun p a b => bad R a p b) +
        tripleSum S x (fun p a b => bad R b p a) := by
    simp only [pivotError,pairSum,tripleSum,Finset.mul_sum,mul_add,Finset.sum_add_distrib,mul_assoc]
  rw [he,tripleSum_swap S x (bad R),tripleSum_cycle S x (bad R)]
  unfold defect
  ring

theorem exists_weighted_le (S : Finset V) (x f : V → ℝ) (hx : ∀ a,0 ≤ x a)
    (hm : 0 < mass S x) (c : ℝ)
    (hs : ∑ a ∈ S,x a * f a ≤ c * mass S x) :
    ∃ a ∈ S,0 < x a ∧ f a ≤ c := by
  have hp : ∃ a ∈ S,0 < x a := by
    by_contra hn
    push Not at hn
    have hz : mass S x ≤ 0 := Finset.sum_nonpos fun a ha => hn a ha
    linarith
  by_contra hn
  push Not at hn
  have hle : ∀ a ∈ S,x a * c ≤ x a * f a := by
    intro a ha
    by_cases hz : x a = 0
    · simp only [hz,zero_mul,le_refl]
    · exact mul_le_mul_of_nonneg_left (hn a ha (lt_of_le_of_ne (hx a) (Ne.symm hz))).le (hx a)
  obtain ⟨a,ha,hpa⟩ := hp
  have hlt : (∑ b ∈ S,x b * c) < ∑ b ∈ S,x b * f b :=
    Finset.sum_lt_sum hle ⟨a,ha,mul_lt_mul_of_pos_left (hn a ha hpa) hpa⟩
  rw [← Finset.sum_mul] at hlt
  change mass S x * c < _ at hlt
  nlinarith

end TuranUniversality.StructuralThree.WeightedRelationSums
