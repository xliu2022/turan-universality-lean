module

public import TuranUniversality.StructuralThree.ClockedFiniteExtension
public import TuranUniversality.Hypergraph.InducedDegree

@[expose] public section

/-! # The actual ordinary cutoff contains all role witnesses

The already compiled root-search cutoff is larger than the simultaneous
one-vertex role obstruction and its synchronizing three-code frame. The
finite extension argument therefore uses the original forbidden catalogue.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.RootedRoleWitness

open scoped BigOperators

universe u
variable {Roots : Type u} [Fintype Roots] [DecidableEq Roots]

theorem vertexBound_le_sourceBound (F : Finset (RootedGraphPatterns.Packed Roots)) :
    vertexBound F ≤ 3 + OrdinaryRootElimination.sourceBound F +
      3*(OrdinaryRootElimination.sourceBound F)^3 := by
  have hs : F.sup (fun A => A.1 + 3*A.2.edges.card) ≤
      OrdinaryRootElimination.sourceBound F +
        3*(OrdinaryRootElimination.sourceBound F)^3 := by
    apply Finset.sup_le
    intro A hA
    have ho := OrdinaryRootElimination.order_le_sourceBound F A hA
    have hn : A.1 ≤ OrdinaryRootElimination.sourceBound F := by
      unfold RootedGraphPatterns.order at ho
      omega
    have he : A.2.edges.card ≤ (OrdinaryRootElimination.sourceBound F)^3 := by
      have hc := A.2.edge_card_le_pow
      simp only [Fintype.card_sum,Fintype.card_fin] at hc
      exact hc.trans (pow_le_pow_left' ho 3)
    omega
  unfold vertexBound
  omega

theorem extension_order_le_cutoff (F : Finset (RootedGraphPatterns.Packed Roots))
    (hF : F.Nonempty) (hq : 5 ≤ Fintype.card Roots) :
    (Fintype.card Roots+1)*vertexBound F + Fintype.card Roots + 4 ≤
      RootedCanonicalFamily.cutoff F := by
  let q := Fintype.card Roots
  let w := OrdinaryRootElimination.sourceBound F
  have hwq : q ≤ w := by
    obtain ⟨A,hA⟩ := hF
    have h := OrdinaryRootElimination.order_le_sourceBound F A hA
    unfold RootedGraphPatterns.order at h
    exact (Nat.le_add_right q A.1).trans h
  have hw : 2 ≤ w := by omega
  have hqq : 4*(q+1) ≤ q^2 := by
    have h := Nat.mul_le_mul_left q hq
    nlinarith
  have hpow : w+5 ≤ w^3 := by
    have h1 := Nat.mul_le_mul_left w hw
    have h2 := Nat.mul_le_mul_left (w*w) hw
    nlinarith
  have hrest : (q+1)*(3+w)+q+4 ≤ (q+1)*w^3 := by
    calc
      _ ≤ (q+1)*(w+5) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_left _ hpow
  have hbound := vertexBound_le_sourceBound F
  have hsmall : (q+1)*vertexBound F+q+4 ≤ q^2*w^3 := by
    calc
      _ ≤ (q+1)*(3+w+3*w^3)+q+4 := Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ hbound) _) _
      _ ≤ 4*(q+1)*w^3 := by nlinarith
      _ ≤ q^2*w^3 := Nat.mul_le_mul_right _ hqq
  have hterm : (q*w)^2 ≤ ∑ j ∈ Finset.range (q+1), (q*w)^j := by
    apply Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    exact Finset.mem_range.mpr (by omega)
  have hwit : q^2*w^3 ≤ OrdinaryRootElimination.witnessBound q w := by
    calc
      _ = w*(q*w)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left w hterm
  exact (hsmall.trans hwit).trans (Nat.le_add_right _ _)

end TuranUniversality.StructuralThree.RootedRoleWitness

namespace TuranUniversality.StructuralThree.ClockedFixedParameters

open Effective TuranUniversality.Computation RootedCanonicalClass

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

set_option maxRecDepth 65536 in
theorem Parameters.rootedFamily_nonempty (p : Parameters) (β : BinaryWord) :
    (p.rootedFamily β).Nonempty := by
  refine ⟨RootedInnerObstructions.compile (decodeGraph (forbiddenCompiler β)),?_⟩
  apply Finset.mem_union_left
  exact Finset.mem_singleton_self _

theorem Parameters.roots_ge_sixteen (p : Parameters) : 16 ≤ Fintype.card p.Roots := by
  have hm := p.thresholds.ambiguity.kinds_pos
  have hq := p.thresholds.ambiguity.reference_size
  change 0 < Fintype.card p.PhysicalKinds at hm
  change 16 * referenceErrorConstant (Fintype.card p.PhysicalKinds)
    (Fintype.card StructuralPhysicalTypes.Module) (2*p.moduleHalf) ≤ Fintype.card p.Roots at hq
  have hc : Fintype.card p.PhysicalKinds ≤
      referenceErrorConstant (Fintype.card p.PhysicalKinds)
        (Fintype.card StructuralPhysicalTypes.Module) (2*p.moduleHalf) := by
    unfold referenceErrorConstant
    omega
  omega

/-- The original compiler's cutoff already suffices; no larger forbidden
family and no cutoff assumption is needed for the role-frame extension. -/
theorem Parameters.extensionFrameOrder_le_cutoff (p : Parameters) (β : BinaryWord) :
    p.extensionFrameOrder β ≤ RootedCanonicalFamily.cutoff (p.rootedFamily β) :=
  RootedRoleWitness.extension_order_le_cutoff (p.rootedFamily β)
    (p.rootedFamily_nonempty β) (by have h := p.roots_ge_sixteen; omega)

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem Parameters.canonical_of_actual_roleFrames (p : Parameters) (β : BinaryWord)
    (G : RGraph V 3) (v : V) (θ : V → Option p.Roots)
    (hfree : familyFree (RootedCanonicalFamily.family (p.rootedFamily β)
      (RootedCanonicalFamily.cutoff (p.rootedFamily β))) G)
    (hframes : ∀ S : Finset V, v ∉ S → S.card ≤ p.roleWitnessSize β →
      p.HasRoleFrame G θ S) :
    Canonical (p.rootedFamily β) G :=
  p.canonical_of_roleFrames β G v θ _ hfree (p.extensionFrameOrder_le_cutoff β) hframes

end TuranUniversality.StructuralThree.ClockedFixedParameters
