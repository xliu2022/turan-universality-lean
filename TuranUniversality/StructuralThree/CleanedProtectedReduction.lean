module

public import TuranUniversality.StructuralThree.CleanGuardedCloning
public import TuranUniversality.StructuralThree.ProtectedRandomReduction

@[expose] public section

/-!
# A certified random reduction after removing zero-monomial inner edges

This upgrades the endpoint sampler: its carrier is now guaranteed to have a
positive private inner-edge certificate, not merely to belong to an edge
whose other endpoints might have zero mass.  Cleaning does not alter the
original `G ∪ J` polynomial, while the existing finite random-reduction
construction applies to the cleaned support without any extra global
Lagrangian hypothesis.

The positive mixed grammar is separately preserved by literal row-copying.
Preservation of *all* concrete phase/STAR/causal guarded rules remains to
be established by finite grammar compilation.
-/

namespace TuranUniversality.StructuralThree.CleanedProtectedReduction

universe u
variable {V : Type u} [DecidableEq V] [Fintype V]

/-- Using only genuinely positive inner edges, the finite random reduction
retains the EXACT old actual graph score as its initial score, and every
selected carrier has a positive inner edge with positive private partners.
This closes the zero-weight certificate issue in the endpoint sampler. -/
theorem exists_positive_endpoint_certificate
    (G J : RGraph V 3) (D U : Finset V)
    (hJU : InnerEndpoints.endpoints J ⊆ U) (hUD : U ⊆ D)
    (hG : RandomClone.AtMostOne G U)
    (x : V → ℝ) (hx : ProbabilityWeights x)
    (hP : 0 < J.edgePolynomial x) :
    ∃ C : ProtectedRandomReduction.Certificate G D
      (InnerEndpoints.endpoints (PositiveInnerCleaning.graph J x))
      (innerCoefficient (PositiveInnerCleaning.graph J x)
        (InnerEndpoints.endpoints (PositiveInnerCleaning.graph J x)) x) x,
      (ProtectedPayloadGraph.union G J).edgePolynomial x ≤
        C.law.expect (ProtectedRandomReduction.terminalScore G
          (innerCoefficient (PositiveInnerCleaning.graph J x)
            (InnerEndpoints.endpoints (PositiveInnerCleaning.graph J x)) x)) ∧
      C.law.All (fun s => HasPositiveInnerEdge J x s.1) := by
  let K := PositiveInnerCleaning.graph J x
  let W := InnerEndpoints.endpoints K
  have hWU : W ⊆ U :=
    (PositiveInnerCleaning.endpoints_subset J x).trans hJU
  have hWD : W ⊆ D := hWU.trans hUD
  have hGW : RandomClone.AtMostOne G W := by
    intro e he a hae haW b hbe hbW
    exact hG e he a hae (hWU haW) b hbe (hWU hbW)
  have hKW : ∀ e ∈ K.edges, e ⊆ W :=
    InnerEndpoints.edge_subset_endpoints K
  have hKP : 0 < K.edgePolynomial x := by
    rw [show K.edgePolynomial x = J.edgePolynomial x from
      PositiveInnerCleaning.edgePolynomial_eq J x hx.1]
    exact hP
  have hmass : 0 < RandomClone.mass x W :=
    InnerEndpoints.mass_pos_of_polynomial_pos K x
      (fun v _ => hx.1 v) (by decide) hKP
  obtain ⟨C, hscore⟩ :=
    ProtectedRandomReduction.exists_certificate_with_inner
      G K D W hWD hGW hKW x hx hmass
  refine ⟨C, ?_, ?_⟩
  · calc
      (ProtectedPayloadGraph.union G J).edgePolynomial x =
          G.edgePolynomial x + J.edgePolynomial x :=
        ProtectedPayloadGraph.actual_edgePolynomial G J U hG
          (fun e he => (InnerEndpoints.edge_subset_endpoints J e he).trans hJU) x
      _ = G.edgePolynomial x + K.edgePolynomial x := by
        rw [show K.edgePolynomial x = J.edgePolynomial x from
          PositiveInnerCleaning.edgePolynomial_eq J x hx.1]
      _ = (ProtectedPayloadGraph.union G K).edgePolynomial x :=
        (ProtectedPayloadGraph.actual_edgePolynomial G K W hGW hKW x).symm
      _ ≤ C.law.expect (ProtectedRandomReduction.terminalScore G
          (innerCoefficient K W x)) := hscore
  · apply C.origin.imp
    intro s hs
    exact PositiveInnerCleaning.endpoint_has_positive_edge J x hs.1

end TuranUniversality.StructuralThree.CleanedProtectedReduction
