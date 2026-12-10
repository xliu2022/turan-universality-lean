module

public import TuranUniversality.StructuralThree.ActualRootedLinks
public import TuranUniversality.Density.EditDistance

@[expose] public section

/-! # Exact weighted extra edges on the original rooted carrier -/

namespace TuranUniversality.StructuralThree.RootedExtraIdentity

open Weighted
open scoped BigOperators symmDiff

variable {Roots Data : Type*} [Fintype Roots] [DecidableEq Roots]
  [Fintype Data] [DecidableEq Data]

omit [Fintype Roots] [Fintype Data] in
theorem rootTriples (G H : RGraph (Roots ⊕ Data) 3) :
    (RootedModel.ofRGraph (G.edgeDifference H)).rootTriples =
      (RootedModel.ofRGraph G).rootTriples \ (RootedModel.ofRGraph H).rootTriples := by
  ext p
  simp only [RootedModel.mem_rootTriples,ActualRootedLinks.mem_ofRGraph,
    RGraph.edgeDifference,Finset.mem_sdiff]

omit [Fintype Roots] [Fintype Data] in
theorem rootLink (G H : RGraph (Roots ⊕ Data) 3) (a : Data) :
    (RootedModel.ofRGraph (G.edgeDifference H)).rootLink a =
      (RootedModel.ofRGraph G).rootLink a \ (RootedModel.ofRGraph H).rootLink a := by
  ext p
  simp only [RootedModel.mem_rootLink,ActualRootedLinks.mem_ofRGraph,
    RGraph.edgeDifference,Finset.mem_sdiff]

omit [Fintype Roots] [Fintype Data] in
theorem dataLink (G H : RGraph (Roots ⊕ Data) 3) (r : Roots) :
    (RootedModel.ofRGraph (G.edgeDifference H)).dataLink r =
      (RootedModel.ofRGraph G).dataLink r \ (RootedModel.ofRGraph H).dataLink r := by
  ext p
  simp only [RootedModel.mem_dataLink,ActualRootedLinks.mem_ofRGraph,
    RGraph.edgeDifference,Finset.mem_sdiff]

omit [Fintype Roots] [Fintype Data] in
theorem dataTriples (G H : RGraph (Roots ⊕ Data) 3) :
    (RootedModel.ofRGraph (G.edgeDifference H)).dataTriples =
      (RootedModel.ofRGraph G).dataTriples \ (RootedModel.ofRGraph H).dataTriples := by
  ext p
  simp only [RootedModel.mem_dataTriples,ActualRootedLinks.mem_ofRGraph,
    RGraph.edgeDifference,Finset.mem_sdiff]

theorem polynomial (G H : RGraph (Roots ⊕ Data) 3) (z : Roots → ℝ) (x : Data → ℝ) :
    (G.edgeDifference H).edgePolynomial (Sum.elim z x) =
      (∑ e ∈ (RootedModel.ofRGraph G).rootTriples \ (RootedModel.ofRGraph H).rootTriples,
        ∏ r ∈ e, z r) +
      (∑ a, x a * ∑ e ∈ (RootedModel.ofRGraph G).rootLink a \ (RootedModel.ofRGraph H).rootLink a,
        ∏ r ∈ e, z r) +
      (∑ r, z r * ∑ e ∈ (RootedModel.ofRGraph G).dataLink r \ (RootedModel.ofRGraph H).dataLink r,
        ∏ a ∈ e, x a) +
      ∑ e ∈ (RootedModel.ofRGraph G).dataTriples \ (RootedModel.ofRGraph H).dataTriples,
        ∏ a ∈ e, x a := by
  have h := (RootedModel.ofRGraph (G.edgeDifference H)).edgePolynomial_links z x
  simpa only [RootedModel.toRGraph_ofRGraph,rootTriples,rootLink,dataLink,dataTriples] using h

theorem polynomial_of_same_codes (G H : RGraph (Roots ⊕ Data) 3)
    (h3 : (RootedModel.ofRGraph G).rootTriples = (RootedModel.ofRGraph H).rootTriples)
    (h2 : ∀ a, (RootedModel.ofRGraph G).rootLink a = (RootedModel.ofRGraph H).rootLink a)
    (z : Roots → ℝ) (x : Data → ℝ) :
    (G.edgeDifference H).edgePolynomial (Sum.elim z x) =
      (∑ r, z r * ∑ e ∈ (RootedModel.ofRGraph G).dataLink r \ (RootedModel.ofRGraph H).dataLink r,
        ∏ a ∈ e, x a) +
      ∑ e ∈ (RootedModel.ofRGraph G).dataTriples \ (RootedModel.ofRGraph H).dataTriples,
        ∏ a ∈ e, x a := by
  rw [polynomial]
  simp [h3,h2]

end TuranUniversality.StructuralThree.RootedExtraIdentity
