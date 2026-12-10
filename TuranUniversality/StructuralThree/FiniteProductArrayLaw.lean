module

public import TuranUniversality.StructuralThree.FiniteArrayRigidity

@[expose] public section

/-! # Independent finite array laws

The law below is the actual product of the supplied vertex and shared-pair
probability vectors. Its positive support is Cartesian. Consequently the
finite-array rigidity theorem applies to hypotheses that hold almost surely
for this independent sampling law. This is distinct from the correlated
law produced by successive nonadjacent vertex merges.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.FiniteProductArrayLaw

open scoped BigOperators Classical
open FiniteArrayRigidity

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe i x u k e
variable {I : Type i} [Fintype I] [DecidableEq I]
  {X : Type x} [Fintype X]
  {U : Type u} [Fintype U]

abbrev Configuration (I : Type i) (X : Type x) (U : Type u) :=
  (I → X) × (Finset I → U)

def weight (μ : I → X → ℝ) (ν : Finset I → U → ℝ)
    (c : Configuration I X U) : ℝ :=
  (∏ i,μ i (c.1 i)) * ∏ s,ν s (c.2 s)

omit [DecidableEq I] [Fintype X] [Fintype U] in
theorem weight_nonneg (μ : I → X → ℝ) (ν : Finset I → U → ℝ)
    (hμ : ∀ i v,0 ≤ μ i v) (hν : ∀ s v,0 ≤ ν s v)
    (c : Configuration I X U) : 0 ≤ weight μ ν c :=
  mul_nonneg (Finset.prod_nonneg fun i _ => hμ i _)
    (Finset.prod_nonneg fun s _ => hν s _)

theorem sum_weight (μ : I → X → ℝ) (ν : Finset I → U → ℝ)
    (hμ : ∀ i,∑ v,μ i v = 1) (hν : ∀ s,∑ v,ν s v = 1) :
    ∑ c : Configuration I X U,weight μ ν c = 1 := by
  have hm : (∑ x : I → X,∏ i,μ i (x i)) = 1 := by
    rw [← Fintype.prod_sum]
    simp only [hμ,Finset.prod_const_one]
  have hn : (∑ u : Finset I → U,∏ s,ν s (u s)) = 1 := by
    rw [← Fintype.prod_sum]
    simp only [hν,Finset.prod_const_one]
  simp only [weight,Fintype.sum_prod_type,← Finset.mul_sum,hn,mul_one,hm]

theorem probabilityWeights (μ : I → X → ℝ) (ν : Finset I → U → ℝ)
    (hμ : ∀ i,ProbabilityWeights (μ i)) (hν : ∀ s,ProbabilityWeights (ν s)) :
    ProbabilityWeights (weight μ ν) :=
  ⟨weight_nonneg μ ν (fun i => (hμ i).1) (fun s => (hν s).1),
    sum_weight μ ν (fun i => (hμ i).2) (fun s => (hν s).2)⟩

omit [DecidableEq I] [Fintype X] [Fintype U] in
theorem weight_pos_iff (μ : I → X → ℝ) (ν : Finset I → U → ℝ)
    (hμ : ∀ i v,0 ≤ μ i v) (hν : ∀ s v,0 ≤ ν s v)
    (c : Configuration I X U) :
    0 < weight μ ν c ↔
      SupportedVertices (fun i v => 0 < μ i v) c.1 ∧
      SupportedPairs (fun s v => 0 < ν s v) c.2 := by
  constructor
  · intro hp
    constructor
    · intro i
      by_contra hn
      have hz : μ i (c.1 i) = 0 := le_antisymm (le_of_not_gt hn) (hμ i _)
      have ht : (∏ j,μ j (c.1 j)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
      simp only [weight,ht,zero_mul] at hp
      exact (lt_irrefl 0) hp
    · intro s
      by_contra hn
      have hz : ν s (c.2 s) = 0 := le_antisymm (le_of_not_gt hn) (hν s _)
      have ht : (∏ t,ν t (c.2 t)) = 0 := Finset.prod_eq_zero (Finset.mem_univ s) hz
      simp only [weight,ht,mul_zero] at hp
      exact (lt_irrefl 0) hp
  · rintro ⟨hx,hu⟩
    exact mul_pos (Finset.prod_pos fun i _ => hx i) (Finset.prod_pos fun s _ => hu s)

/-- The independent product law, realized as a finite binary probability tree. -/
def law (μ : I → X → ℝ) (ν : Finset I → U → ℝ)
    (hμ : ∀ i,ProbabilityWeights (μ i)) (hν : ∀ s,ProbabilityWeights (ν s)) :
    FiniteLaw (Configuration I X U) :=
  FiniteLaw.ofWeights (weight μ ν) (probabilityWeights μ ν hμ hν).1
    (probabilityWeights μ ν hμ hν).2

theorem expect_eq (μ : I → X → ℝ) (ν : Finset I → U → ℝ)
    (hμ : ∀ i,ProbabilityWeights (μ i)) (hν : ∀ s,ProbabilityWeights (ν s))
    (f : Configuration I X U → ℝ) :
    (law μ ν hμ hν).expect f = ∑ c,weight μ ν c * f c :=
  FiniteLaw.ofWeights_expect _ _ _ f

theorem all_pos (μ : I → X → ℝ) (ν : Finset I → U → ℝ)
    (hμ : ∀ i,ProbabilityWeights (μ i)) (hν : ∀ s,ProbabilityWeights (ν s)) :
    (law μ ν hμ hν).All (fun c => 0 < weight μ ν c) :=
  FiniteLaw.ofWeights_all_pos _ _ _

/-- For this realization, every positive product-weight configuration is
represented; its `All` predicate is exactly finite almost-sure validity. -/
theorem all_iff (μ : I → X → ℝ) (ν : Finset I → U → ℝ)
    (hμ : ∀ i,ProbabilityWeights (μ i)) (hν : ∀ s,ProbabilityWeights (ν s))
    (P : Configuration I X U → Prop) :
    (law μ ν hμ hν).All P ↔ ∀ c,0 < weight μ ν c → P c := by
  constructor
  · intro h c hc
    by_contra hn
    have he : (law μ ν hμ hν).expect (fun c => if P c then (0 : ℝ) else 1) = 0 := by
      calc
        _ = (law μ ν hμ hν).expect (fun _ => 0) :=
          FiniteLaw.expect_congr (h.imp fun c hc => by simp only [ite_eq_left hc])
        _ = 0 := FiniteLaw.expect_const _ _
    rw [expect_eq] at he
    have hs := Finset.single_le_sum
      (f := fun d => weight μ ν d * if P d then (0 : ℝ) else 1)
      (fun d (_ : d ∈ Finset.univ) => mul_nonneg
        ((probabilityWeights μ ν hμ hν).1 d) (by split_ifs <;> norm_num))
      (Finset.mem_univ c)
    simp only [ite_eq_right hn,mul_one,he] at hs
    exact (not_le_of_gt hc) hs
  · intro h
    exact (all_pos μ ν hμ hν).imp h

theorem all_iff_supported (μ : I → X → ℝ) (ν : Finset I → U → ℝ)
    (hμ : ∀ i,ProbabilityWeights (μ i)) (hν : ∀ s,ProbabilityWeights (ν s))
    (P : Configuration I X U → Prop) :
    (law μ ν hμ hν).All P ↔ ∀ x u,
      SupportedVertices (fun i v => 0 < μ i v) x →
      SupportedPairs (fun s v => 0 < ν s v) u → P (x,u) := by
  rw [all_iff]
  constructor
  · intro h x u hx hu
    exact h (x,u) ((weight_pos_iff μ ν (fun i => (hμ i).1) (fun s => (hν s).1) _).mpr ⟨hx,hu⟩)
  · rintro h ⟨x,u⟩ hc
    obtain ⟨hx,hu⟩ := (weight_pos_iff μ ν (fun i => (hμ i).1) (fun s => (hν s).1) _).mp hc
    exact h x u hx hu

/-- Independent finite sampling with deterministic positive type totals
and prescribed row degrees has deterministic types and symmetric entries. -/
theorem rigidity
    {Kind : Type k} [DecidableEq Kind] {Relation : Type e}
    (μ : I → X → ℝ) (ν : Finset I → U → ℝ)
    (hμ : ∀ i,ProbabilityWeights (μ i)) (hν : ∀ s,ProbabilityWeights (ν s))
    (a : I → ℝ) (ha : ∀ i,0 < a i) (type : I → X → Kind) (y : Kind → ℝ)
    (R : Relation → I → I → X → X → U → ℝ) (degree : Relation → Kind → ℝ)
    (hsymm : ∀ e i j b c v,R e i j b c v = R e j i c b v)
    (htotal : (law μ ν hμ hν).All (fun c => ∀ A,typeTotal a type c.1 A = y A))
    (hdegree : (law μ ν hμ hν).All
      (fun c => ∀ e i,rowSum R c.1 c.2 e i = degree e (type i (c.1 i)))) :
    ∃ τ : I → Kind,∃ b : Relation → I → I → ℝ,
      (law μ ν hμ hν).All (fun c =>
        (∀ i,type i (c.1 i) = τ i) ∧
        (∀ e i j,i ≠ j → R e i j (c.1 i) (c.1 j) (c.2 {i,j}) = b e i j)) := by
  obtain ⟨c₀,hc₀⟩ := (law μ ν hμ hν).exists_leaf
  have hp := (all_pos μ ν hμ hν).of_leaf hc₀
  obtain ⟨hx₀,hu₀⟩ := (weight_pos_iff μ ν (fun i => (hμ i).1) (fun s => (hν s).1) c₀).mp hp
  have ht := (all_iff_supported μ ν hμ hν _).mp htotal
  have hd := (all_iff_supported μ ν hμ hν _).mp hdegree
  refine ⟨fun i => type i (c₀.1 i),
    fun e i j => R e i j (c₀.1 i) (c₀.1 j) (c₀.2 {i,j}),?_⟩
  apply (all_iff_supported μ ν hμ hν _).mpr
  exact FiniteArrayRigidity.rigidity _ _ c₀.1 hx₀ c₀.2 hu₀ a ha type y R degree hsymm
    (fun x hx => ht x c₀.2 hx hu₀) hd

end TuranUniversality.StructuralThree.FiniteProductArrayLaw
