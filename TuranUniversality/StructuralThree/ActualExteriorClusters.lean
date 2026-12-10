module

public import TuranUniversality.StructuralThree.WeightedClusterRemoval
public import TuranUniversality.StructuralThree.ActualZeroPooling

@[expose] public section

/-! # Clusters in the unchanged exterior of an actual rooted graph

The class labels and class members are original exterior vertices. The
weights are the original coordinates, and the discrepancy counts literal
one-root-shadow edges and nonedges in the original graph.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ActualExteriorClusters

open scoped BigOperators Classical Topology
open Filter WeightedRelationSums ActualZeroPooling ActualShadowTriples

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {Roots : Type u} {Data : Type v}
  [Fintype Roots] [DecidableEq Roots] [Fintype Data] [DecidableEq Data]

def zeroRelation (H : RGraph (Roots ⊕ Data) 3) (a b : ↥(exterior H)) : Prop :=
  ¬ RootShadow.Adjacent H a.val b.val

def classOf (H : RGraph (Roots ⊕ Data) 3) (x : Roots ⊕ Data → ℝ) :
    ↥(exterior H) → ↥(exterior H) :=
  WeightedClusterRemoval.cluster (fun a : ↥(exterior H) => x (.inr a.val)) (zeroRelation H)

/-- Extend the exterior class map to the unchanged full data carrier. -/
def fullClass (H : RGraph (Roots ⊕ Data) 3) (x : Roots ⊕ Data → ℝ) (a : Data) : Data :=
  if h : a ∈ exterior H then (classOf H x ⟨a,h⟩).val else a

def error (H : RGraph (Roots ⊕ Data) 3) (x : Roots ⊕ Data → ℝ) : ℝ :=
  edit Finset.univ (fun a : ↥(exterior H) => x (.inr a.val)) (zeroRelation H) (classOf H x)

/-- The mass of each class is computed from original vertex coordinates. -/
def classMass (H : RGraph (Roots ⊕ Data) 3) (x : Roots ⊕ Data → ℝ)
    (b : ↥(exterior H)) : ℝ :=
  ∑ a : ↥(exterior H),if classOf H x a = b then x (.inr a.val) else 0

omit [Fintype Roots] in
theorem fullClass_of_mem (H : RGraph (Roots ⊕ Data) 3) (x : Roots ⊕ Data → ℝ)
    (a : Data) (ha : a ∈ exterior H) : fullClass H x a = (classOf H x ⟨a,ha⟩).val := by
  simp only [fullClass,dite_eq_left ha]

omit [Fintype Roots] in
theorem fullClass_exterior (H : RGraph (Roots ⊕ Data) 3) (x : Roots ⊕ Data → ℝ)
    (a : Data) (ha : a ∈ exterior H) : fullClass H x a ∈ exterior H := by
  rw [fullClass_of_mem H x a ha]
  exact (classOf H x ⟨a,ha⟩).property

omit [Fintype Roots] in
theorem error_eq_original (H : RGraph (Roots ⊕ Data) 3) (x : Roots ⊕ Data → ℝ) :
    error H x = edit (exterior H) (fun a => x (.inr a))
      (fun a b => ¬ RootShadow.Adjacent H a b) (fullClass H x) := by
  unfold error edit pairSum
  calc
    _ = ∑ a : ↥(exterior H),∑ b : ↥(exterior H),x (.inr a.val) * x (.inr b.val) *
        disagreement (fun a b => ¬ RootShadow.Adjacent H a b) (fullClass H x) a.val b.val := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      simp only [disagreement,zeroRelation,fullClass_of_mem H x a.val a.property,
        fullClass_of_mem H x b.val b.property,Subtype.ext_iff]
    _ = ∑ a : ↥(exterior H),∑ b ∈ exterior H,x (.inr a.val) * x (.inr b) *
        disagreement (fun a b => ¬ RootShadow.Adjacent H a b) (fullClass H x) a.val b :=
      Finset.sum_congr rfl (fun a _ => Finset.sum_coe_sort (exterior H)
        (fun b => x (.inr a.val) * x (.inr b) *
          disagreement (fun a b => ¬ RootShadow.Adjacent H a b) (fullClass H x) a.val b))
    _ = _ := Finset.sum_coe_sort (exterior H) (fun a =>
      ∑ b ∈ exterior H,x (.inr a) * x (.inr b) *
        disagreement (fun a b => ¬ RootShadow.Adjacent H a b) (fullClass H x) a b)

omit [Fintype Roots] in
theorem zeroRelation_refl (H : RGraph (Roots ⊕ Data) 3) (a : ↥(exterior H)) :
    zeroRelation H a a := RootShadow.adjacent_irrefl H a.val

omit [Fintype Roots] in
theorem zeroRelation_symm (H : RGraph (Roots ⊕ Data) 3) (a b : ↥(exterior H))
    (hab : zeroRelation H a b) : zeroRelation H b a :=
  fun h => hab (RootShadow.adjacent_symm H h)

omit [Fintype Roots] in
theorem defect_eq (H : RGraph (Roots ⊕ Data) 3) (x : Roots ⊕ Data → ℝ) :
    defect Finset.univ (fun a : ↥(exterior H) => x (.inr a.val)) (zeroRelation H) =
      nontransitiveMass H (exterior H) (fun a => x (.inr a)) := by
  simp only [defect,tripleSum,bad,zeroRelation,nontransitiveMass,not_not,mul_ite,mul_one,mul_zero]

theorem mass_le_one (H : RGraph (Roots ⊕ Data) 3) (x : Roots ⊕ Data → ℝ)
    (hx : ProbabilityWeights x) :
    mass Finset.univ (fun a : ↥(exterior H) => x (.inr a.val)) ≤ 1 := by
  have he : Sum.elim (fun r => x (.inl r)) (fun a => x (.inr a)) = x := by
    funext a
    cases a <;> rfl
  exact ActualZeroPooling.mass_le_one (exterior H) (fun r => x (.inl r)) (fun a => x (.inr a))
    (by rw [he]; exact hx)

theorem error_nonneg (H : RGraph (Roots ⊕ Data) 3) (x : Roots ⊕ Data → ℝ)
    (hx : ProbabilityWeights x) : 0 ≤ error H x := by
  unfold error
  exact edit_nonneg Finset.univ (fun a : ↥(exterior H) => x (.inr a.val))
    (fun a => hx.1 (.inr a.val)) (zeroRelation H) (classOf H x)

theorem error_le (H : RGraph (Roots ⊕ Data) 3) (x : Roots ⊕ Data → ℝ)
    (hx : ProbabilityWeights x) (ε : ℝ) (hε : 0 < ε) :
    error H x ≤ 2 * ε + 3 * nontransitiveMass H (exterior H) (fun a => x (.inr a)) / ε ^ 2 := by
  have h := WeightedClusterRemoval.edit_le (fun a : ↥(exterior H) => x (.inr a.val))
    (fun a => hx.1 (.inr a.val)) (mass_le_one H x hx) (zeroRelation H)
    (zeroRelation_refl H) (zeroRelation_symm H) ε hε
  simpa only [error,classOf,defect_eq] using h

theorem classMass_nonneg (H : RGraph (Roots ⊕ Data) 3) (x : Roots ⊕ Data → ℝ)
    (hx : ProbabilityWeights x) (b : ↥(exterior H)) : 0 ≤ classMass H x b := by
  apply Finset.sum_nonneg
  intro a _
  split_ifs <;> first | exact hx.1 (.inr a.val) | rfl

omit [Fintype Roots] in
theorem sum_classMass (H : RGraph (Roots ⊕ Data) 3) (x : Roots ⊕ Data → ℝ) :
    (∑ b : ↥(exterior H),classMass H x b) = ∑ a : ↥(exterior H),x (.inr a.val) := by
  unfold classMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp

theorem error_tendsto_zero {I : Type w} {Data : I → Type v}
    [∀ i,Fintype (Data i)] [∀ i,DecidableEq (Data i)]
    (H : ∀ i,RGraph (Roots ⊕ Data i) 3)
    (x : ∀ i,Roots ⊕ Data i → ℝ) (hx : ∀ i,ProbabilityWeights (x i))
    (l : Filter I)
    (hD : Tendsto (fun i => nontransitiveMass (H i) (exterior (H i))
      (fun a => x i (.inr a))) l (𝓝 0)) :
    Tendsto (fun i => error (H i) (x i)) l (𝓝 0) := by
  have h := WeightedClusterRemoval.edit_tendsto_zero
    (fun i (a : ↥(exterior (H i))) => x i (.inr a.val))
    (fun i a => (hx i).1 (.inr a.val)) (fun i => mass_le_one (H i) (x i) (hx i))
    (fun i => zeroRelation (H i)) (fun i => zeroRelation_refl (H i))
    (fun i => zeroRelation_symm (H i)) l (by simpa only [defect_eq] using hD)
  exact h

end TuranUniversality.StructuralThree.ActualExteriorClusters
