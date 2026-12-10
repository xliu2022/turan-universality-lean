module

public import TuranUniversality.StructuralThree.PhysicalFramePinning
public import TuranUniversality.StructuralThree.ClockedFrameBounds

@[expose] public section

/-! # Root and type pinning from the actual fixed forbidden family

The inner clique bound and all root-size and rigidity conditions below
are proved properties of the fixed construction, independent of the input.
-/

namespace TuranUniversality.StructuralThree.RootedGraphSplit

universe u v w t
variable {Roots : Type u} {Kinds : Type v} {Data : Type w} {Block : Type t}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [DecidableEq Data] [DecidableEq Block]

omit [Fintype Roots] [DecidableEq Block] in
theorem model_code_compatible {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kinds → Finset (Finset Roots)) (payload : Kinds) (block : Roots → Block)
    (L : Finset (DecodedGuardedPatterns.Pattern Kinds Block))
    (H : RGraph (Roots ⊕ Data) 3)
    (hm : DecodedModelNormalization.IsModel P E payload block L
      (outer H) (inner H) (endpointData H)) (d : Data) :
    ∃ B : Kinds, GuardedRootCode.CodeCompatible E H d B := by
  obtain ⟨B, hB⟩ := hm.code_legal d
  have hb : GuardedRootCode.CodeCompatible E (outer H) d B := by
    simpa only [GuardedRootCode.candidates, Finset.mem_filter, Finset.mem_univ, true_and] using hB
  refine ⟨B, ?_⟩
  intro r s hrs he
  apply hb r s hrs
  apply (mem_outer H _).mpr
  refine ⟨he, r, ?_⟩
  exact Finset.mem_toLeft.mpr (Finset.mem_insert_self _ _)

end TuranUniversality.StructuralThree.RootedGraphSplit

namespace TuranUniversality.StructuralThree.ClockedFixedParameters

open Weighted StructuralPhysicalTypes TuranUniversality.Computation Effective RootedGraphSplit

set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8000

noncomputable def Parameters.rootedFamily (p : Parameters) (β : BinaryWord) :
    Finset (RootedGraphPatterns.Packed p.Roots) :=
  StructuralWindowCompiler.rootedFamily (StructuralClockedMachine.terminal p.padding)
    (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
    (decodeGraph (forbiddenCompiler β)) (codePairs p.scalar.codes) p.scalar.rootBlock
    (StructuralClockedMachine.rules p.padding β)

noncomputable def Parameters.frame (p : Parameters) : RGraph (p.Roots ⊕ Fin 3) 3 :=
  PhysicalFramePinning.frame (StructuralClockedMachine.terminal p.padding) p.code

universe u
variable {Data : Type u} [Fintype Data] [DecidableEq Data]

/-- Ordinary frame homomorphisms into a real legal rooted graph fix each
root and force the exact payload, phase and neutral physical types. -/
theorem Parameters.frame_hom_pins (p : Parameters) (β : BinaryWord)
    (H : RGraph (p.Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
    (f : p.Roots ⊕ Fin 3 → p.Roots ⊕ Data) (hf : p.frame.IsHom H f) :
    (∀ r, f (Sum.inl r) = Sum.inl r) ∧
    ∀ i : Fin 3, ∃ d : Data, f (Sum.inr i) = Sum.inr d ∧
      GuardedRootCode.candidates (codePairs p.scalar.codes) H d =
        {PhysicalFramePinning.frameKind (StructuralClockedMachine.terminal p.padding) i} := by
  have hmodel := (StructuralWindowCompiler.model_iff
    (StructuralClockedMachine.terminal p.padding) (StructuralClockedMachine.initial p.padding)
    (StructuralClockedMachine.seed p.padding) (decodeGraph (forbiddenCompiler β))
    (codePairs p.scalar.codes) p.scalar.rootBlock
    (StructuralClockedMachine.rules p.padding β) H).mp hH
  obtain ⟨j, hj⟩ := ConcreteInnerGap.compiler_hom_clique universalInterpreter β
  have hinner : (RGraph.clique (Fin (ConcreteInnerGap.cliqueOrder universalInterpreter)) 3).HomFree
      (inner H) := hmodel.endpoint.inner_free.of_hom hj
  have hcodes := model_code_compatible (decodeGraph (forbiddenCompiler β))
    (codePairs p.scalar.codes) (payload (StructuralClockedMachine.terminal p.padding))
    p.scalar.rootBlock _ H hmodel
  exact PhysicalFramePinning.hom_pins_frame
    (StructuralClockedMachine.terminal p.padding) p.code p.rigid H
    (by have h := ConcreteInnerGap.cliqueOrder_ge_four universalInterpreter; omega)
    p.root_frame_large hinner hcodes f hf

end TuranUniversality.StructuralThree.ClockedFixedParameters
