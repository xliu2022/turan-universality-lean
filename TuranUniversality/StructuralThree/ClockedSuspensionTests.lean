module

public import TuranUniversality.StructuralThree.ClockedPhaseTests
public import TuranUniversality.Structural.ProfileSupport
public import TuranUniversality.StructuralSuspension.ExactTransversalTransport

@[expose] public section

/-! # The actual fixed clocked tests satisfy all suspension hypotheses

Their root clique excludes exact transversals, pair coverage excludes
isolated vertices, and their common finite carrier gives equal orders.
These statements concern the literal ordinary tests, without replacing
them by auxiliary separators.
-/

namespace TuranUniversality.StructuralThree.ClockedFixedParameters

open Weighted TuranUniversality.Computation

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8000

theorem Parameters.test_noIsolates (p : Parameters) (b : Bool) :
    Uniformity.NoIsolates (p.test b) := by
  intro v
  have ha : ∃ w : p.Roots ⊕ Fin 3, v ≠ w := by
    by_cases hv : v = Sum.inr 0
    · exact ⟨Sum.inr 1,by simpa only [hv,ne_eq,Sum.inr.injEq] using (by decide : (0:Fin 3) ≠ 1)⟩
    · exact ⟨Sum.inr 0,hv⟩
  obtain ⟨w,hw⟩ := ha
  obtain ⟨e,he,hv,_⟩ := p.test_coversPairs b v w hw
  exact ⟨e,he,hv⟩

theorem Parameters.test_noExactTransversal (p : Parameters) (b : Bool) :
    (p.test b).NoExactTransversal := by
  have hq : 4 ≤ Fintype.card p.Roots := by
    have hlarge := p.root_frame_large
    have hfour := ConcreteInnerGap.cliqueOrder_ge_four universalInterpreter
    omega
  let f : Fin 4 ↪ p.Roots := (Fin.castLEEmb hq).trans (Fintype.equivFin p.Roots).symm.toEmbedding
  have hf : (RGraph.clique (Fin 4) 3).IsHom (RGraph.clique p.Roots 3) f := by
    intro e he
    rw [RGraph.mem_clique,Finset.card_image_of_injective _ f.injective]
    exact (RGraph.mem_clique e).mp he
  have hr : (RGraph.clique p.Roots 3).IsHom (p.test b) Sum.inl := by
    intro e he
    exact OrdinaryPhaseTests.frame_edges_subset p.scalar.codes _ _ _ _
      (OrdinaryCodeFrame.root_hom p.scalar.codes _ e he)
  exact RGraph.clique_four_noExactTransversal.of_hom (hr.comp hf)

theorem Parameters.finiteTest_noIsolates (p : Parameters) (b : Bool) :
    Uniformity.NoIsolates (p.finiteTest b).2 :=
  (p.test b).noIsolates_ofRGraph (p.test_noIsolates b)

theorem Parameters.finiteTest_noExactTransversal (p : Parameters) (b : Bool) :
    (p.finiteTest b).2.NoExactTransversal :=
  (p.test_noExactTransversal b).pullback_equiv (Fintype.equivFin (p.Roots ⊕ Fin 3)).symm

theorem Parameters.finiteTest_order (p : Parameters) (b : Bool) :
    (p.finiteTest b).1 = Fintype.card p.Roots + 3 := by
  simp only [Parameters.finiteTest,FiniteGraph.ofRGraph,Fintype.card_sum,Fintype.card_fin]

theorem Parameters.finiteTest_equal_order (p : Parameters) :
    (p.finiteTest false).1 = (p.finiteTest true).1 := by
  rw [p.finiteTest_order false,p.finiteTest_order true]

end TuranUniversality.StructuralThree.ClockedFixedParameters
