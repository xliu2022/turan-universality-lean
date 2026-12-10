module

public import TuranUniversality.StructuralThree.ActualShadowKernel
public import TuranUniversality.StructuralThree.QuadraticKernelTwins

@[expose] public section

/-! # Varying only the actual exterior is an exact quadratic problem

The variable carrier is any chosen set disjoint from the actual inner
endpoints.  Roots and every complementary data coordinate, including the
whole inner hypergraph weighting, remain fixed.  Thus positive support
may be used without imposing positivity on zero-weight vertices.
-/

namespace TuranUniversality.StructuralThree.ActualExteriorQuadratic

open scoped BigOperators
open Weighted ActualShadowKernel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {Data : Type v} [Fintype Data] [DecidableEq Data]

abbrev Outside (E : Finset Data) := {a : Data // a ∉ E}

def assemble (E : Finset Data) (fixed : Data → ℝ) (y : ↥E → ℝ) (a : Data) : ℝ :=
  if ha : a ∈ E then y ⟨a,ha⟩ else fixed a

omit [Fintype Data] in
@[simp] theorem assemble_mem (E : Finset Data) (fixed : Data → ℝ) (y : ↥E → ℝ)
    (a : ↥E) : assemble E fixed y a.val = y a := by
  simp [assemble,a.property]

omit [Fintype Data] in
@[simp] theorem assemble_not_mem (E : Finset Data) (fixed : Data → ℝ) (y : ↥E → ℝ)
    (a : Outside E) : assemble E fixed y a.val = fixed a.val := by
  simp [assemble,a.property]

omit [Fintype Data] in
@[simp] theorem assemble_original (E : Finset Data) (fixed : Data → ℝ) :
    assemble E fixed (fun a => fixed a.val) = fixed := by
  funext a
  simp [assemble]

theorem sum_split (E : Finset Data) (f : Data → ℝ) :
    (∑ a, f a) = (∑ a : ↥E, f a.val) + ∑ a : Outside E, f a.val := by
  convert (Fintype.sum_subtype_add_sum_subtype (fun a => a ∈ E) f).symm using 1
  congr 2
  ext a
  simp only [Finset.mem_univ]

theorem sum_assemble (E : Finset Data) (fixed : Data → ℝ) (y : ↥E → ℝ) :
    (∑ a, assemble E fixed y a) = (∑ a, y a) + ∑ a : Outside E, fixed a.val := by
  rw [sum_split E]
  simp only [assemble_mem,assemble_not_mem]

theorem linear_split (E : Finset Data) (l fixed : Data → ℝ) (y : ↥E → ℝ) :
    (∑ a, l a * assemble E fixed y a) =
      (∑ a : ↥E, l a.val * y a) + ∑ a : Outside E, l a.val * fixed a.val := by
  rw [sum_split E]
  simp only [assemble_mem,assemble_not_mem]

theorem quadratic_split (E : Finset Data) (K : Data → Data → ℝ)
    (hK : ∀ a b, K a b = K b a) (fixed : Data → ℝ) (y : ↥E → ℝ) :
    quadratic K (assemble E fixed y) =
      quadratic (fun a b : ↥E => K a.val b.val) y +
      (∑ a : ↥E, (∑ b : Outside E, K a.val b.val * fixed b.val) * y a) +
      quadratic (fun a b : Outside E => K a.val b.val) (fun a => fixed a.val) := by
  have hsplit :
      (∑ a, ∑ b, K a b * assemble E fixed y a * assemble E fixed y b) =
        (∑ a : ↥E, ∑ b : ↥E, K a.val b.val * y a * y b) +
        (∑ a : ↥E, ∑ b : Outside E, K a.val b.val * y a * fixed b.val) +
        ((∑ a : Outside E, ∑ b : ↥E, K a.val b.val * fixed a.val * y b) +
        (∑ a : Outside E, ∑ b : Outside E, K a.val b.val * fixed a.val * fixed b.val)) := by
    rw [sum_split E]
    simp_rw [sum_split E]
    simp only [assemble_mem,assemble_not_mem,Finset.sum_add_distrib]
  have hcross :
      (∑ a : ↥E, ∑ b : Outside E, K a.val b.val * y a * fixed b.val) =
        ∑ a : ↥E, (∑ b : Outside E, K a.val b.val * fixed b.val) * y a := by
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hreverse :
      (∑ a : Outside E, ∑ b : ↥E, K a.val b.val * fixed a.val * y b) =
        ∑ a : ↥E, (∑ b : Outside E, K a.val b.val * fixed b.val) * y a := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    rw [hK b.val a.val]
  unfold quadratic
  rw [hsplit,hcross,hreverse]
  ring

variable {Roots : Type u} [Fintype Roots] [DecidableEq Roots]

omit [Fintype Data] [Fintype Roots] in
theorem inner_vertex_endpoint (H : RGraph (Roots ⊕ Data) 3)
    (s : Finset Data) (hs : s ∈ (RootedModel.ofRGraph H).dataTriples)
    (a : Data) (ha : a ∈ s) : a ∈ RootedGraphSplit.endpointData H := by
  have he : (∅ : Finset Roots).disjSum s ∈ H.edges :=
    (ActualRootedLinks.mem_ofRGraph H ∅ s).mp ((RootedModel.ofRGraph H).mem_dataTriples s |>.mp hs)
  apply (RootedGraphSplit.mem_endpointData H a).mpr
  refine ⟨(∅ : Finset Roots).disjSum s, ?_, ?_⟩
  · exact (GuardedEndpointModel.mem_innerPart H _).mpr ⟨he,Finset.toLeft_disjSum⟩
  · simpa using ha

omit [Fintype Data] [Fintype Roots] in
theorem inner_unchanged (H : RGraph (Roots ⊕ Data) 3) (E : Finset Data)
    (hE : Disjoint E (RootedGraphSplit.endpointData H)) (fixed : Data → ℝ) (y : ↥E → ℝ) :
    innerPolynomial H (assemble E fixed y) = innerPolynomial H fixed := by
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.prod_congr rfl
  intro a ha
  have hn : a ∉ E := fun h => Finset.disjoint_left.mp hE h (inner_vertex_endpoint H s hs a ha)
  simp [assemble,hn]

noncomputable def variableKernel (H : RGraph (Roots ⊕ Data) 3) (z : Roots → ℝ)
    (E : Finset Data) (a b : ↥E) : ℝ := kernel H z a.val b.val

noncomputable def variableLinear (H : RGraph (Roots ⊕ Data) 3) (z : Roots → ℝ)
    (E : Finset Data) (fixed : Data → ℝ) (a : ↥E) : ℝ :=
  linear H z a.val + ∑ b : Outside E, kernel H z a.val b.val * fixed b.val

noncomputable def fixedConstant (H : RGraph (Roots ⊕ Data) 3) (z : Roots → ℝ)
    (E : Finset Data) (fixed : Data → ℝ) : ℝ :=
  constant H z + (∑ a : Outside E, linear H z a.val * fixed a.val) +
    quadratic (fun a b : Outside E => kernel H z a.val b.val) (fun a => fixed a.val) +
    innerPolynomial H fixed

/-- Exact quadratic dependence of the original graph on its chosen
exterior coordinates; its entire inner polynomial remains fixed. -/
theorem edgePolynomial_eq (H : RGraph (Roots ⊕ Data) 3) (z : Roots → ℝ)
    (E : Finset Data) (hE : Disjoint E (RootedGraphSplit.endpointData H))
    (fixed : Data → ℝ) (y : ↥E → ℝ) :
    H.edgePolynomial (Sum.elim z (assemble E fixed y)) =
      fixedConstant H z E fixed + (∑ a, variableLinear H z E fixed a * y a) +
      quadratic (variableKernel H z E) y := by
  rw [ActualShadowKernel.edgePolynomial_eq,linear_split E,
    quadratic_split E _ (kernel_symm H z),inner_unchanged H E hE]
  change _ = _ + _ + quadratic (fun a b : ↥E => kernel H z a.val b.val) y
  simp only [fixedConstant,variableLinear,add_mul,Finset.sum_add_distrib]
  ring

theorem objective_eq (H : RGraph (Roots ⊕ Data) 3) (z : Roots → ℝ)
    (E : Finset Data) (hE : Disjoint E (RootedGraphSplit.endpointData H))
    (fixed : Data → ℝ) (y : ↥E → ℝ) :
    H.edgePolynomial (Sum.elim z (assemble E fixed y)) =
      QuadraticKernelTwins.objective (fixedConstant H z E fixed)
        (variableLinear H z E fixed) (variableKernel H z E) y := by
  rw [edgePolynomial_eq H z E hE,QuadraticKernelTwins.objective_formula]
  unfold quadratic
  congr 1
  simp only [mul_comm (y _)]
  ring

omit [DecidableEq Roots] in
theorem probability (E : Finset Data) (z : Roots → ℝ) (fixed : Data → ℝ)
    (hfixed : ProbabilityWeights (Sum.elim z fixed)) (y : ↥E → ℝ)
    (hy : ∀ a, 0 ≤ y a) (hsum : (∑ a, y a) = ∑ a : ↥E, fixed a.val) :
    ProbabilityWeights (Sum.elim z (assemble E fixed y)) := by
  refine ⟨?_,?_⟩
  · intro a
    cases a with
    | inl r => exact hfixed.1 (Sum.inl r)
    | inr a =>
        dsimp
        unfold assemble
        split_ifs with ha
        · exact hy ⟨a,ha⟩
        · exact hfixed.1 (Sum.inr a)
  · simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_assemble,hsum,
      ← sum_split E fixed] using hfixed.2

/-- A genuine graph-polynomial maximum supplies the exact zero-pair
twin conclusion on any positive exterior support. -/
theorem twins_of_maximum (H : RGraph (Roots ⊕ Data) 3) (z : Roots → ℝ)
    (E : Finset Data) (hE : Disjoint E (RootedGraphSplit.endpointData H))
    (fixed : Data → ℝ) (hp : ProbabilityWeights (Sum.elim z fixed))
    (hz : ∀ r, 0 < z r) (hx : ∀ a : ↥E, 0 < fixed a.val)
    (hmax : ∀ w, ProbabilityWeights w →
      H.edgePolynomial w ≤ H.edgePolynomial (Sum.elim z fixed))
    (a b : ↥E) (hab : ¬ RootShadow.Adjacent H a.val b.val) :
    (∀ c : ↥E, kernel H z a.val c.val = kernel H z b.val c.val) ∧
      variableLinear H z E fixed a = variableLinear H z E fixed b := by
  apply QuadraticKernelTwins.zero_pair_twins (fixedConstant H z E fixed)
    (variableLinear H z E fixed) (variableKernel H z E)
    (fun a b => kernel_symm H z a.val b.val) (fun a => fixed a.val) hx
  · intro y hy hsum
    rw [← objective_eq H z E hE,← objective_eq H z E hE,assemble_original]
    exact hmax _ (probability E z fixed hp y hy hsum)
  · exact kernel_diag H z a.val
  · exact kernel_diag H z b.val
  · exact (kernel_zero_iff H z hz a.val b.val).mpr hab

end TuranUniversality.StructuralThree.ActualExteriorQuadratic
