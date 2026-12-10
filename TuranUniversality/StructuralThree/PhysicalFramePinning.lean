module

public import TuranUniversality.StructuralThree.OrdinaryCodeFrame

@[expose] public section

/-! # The ordinary frame pins every root and all three physical types -/

namespace TuranUniversality.StructuralThree.PhysicalFramePinning

open Weighted StructuralPhysicalTypes OrdinaryCodeFrame


universe u v
variable {State : Type u} [Fintype State] [DecidableEq State] (terminal : State → Bool)
  {n N : ℕ} (C : RigidScalarConstruction.IndexedCodes terminal n N)
  (hr : RigidBlockCodes.ThreeCodeRigid (kind_card_ge_three terminal) C)

abbrev frameKind (i : Fin 3) : Kind State terminal := .inr (.inr (.inr i))

noncomputable abbrev frame : RGraph (OrdinaryCodeFrame.Vertex (RigidScalarConstruction.Roots n N)) 3 :=
  graph (RigidScalarConstruction.codes terminal C) (frameKind terminal)

variable {Data : Type v} [Fintype Data] [DecidableEq Data]

include hr in
theorem hom_pins_frame (G : RGraph (RigidScalarConstruction.Roots n N ⊕ Data) 3)
    {h : ℕ} (hh : 3 ≤ h) (hq : 2*(h-1) < Fintype.card (RigidScalarConstruction.Roots n N))
    (hinner : (RGraph.clique (Fin h) 3).HomFree (RootedGraphSplit.inner G))
    (hcodes : ∀ d : Data, ∃ B : Kind State terminal,
      GuardedRootCode.CodeCompatible (codePairs (RigidScalarConstruction.codes terminal C)) G d B)
    (f : OrdinaryCodeFrame.Vertex (RigidScalarConstruction.Roots n N) →
      RigidScalarConstruction.Roots n N ⊕ Data)
    (hf : (frame terminal C).IsHom G f) :
    (∀ r, f (Sum.inl r) = Sum.inl r) ∧
    ∀ i : Fin 3, ∃ d : Data, f (Sum.inr i) = Sum.inr d ∧
      GuardedRootCode.candidates (codePairs (RigidScalarConstruction.codes terminal C)) G d =
        {frameKind terminal i} := by
  let codes := RigidScalarConstruction.codes terminal C
  obtain ⟨ρ, hρ⟩ := hom_root_images codes (frameKind terminal) G hh hq hinner hcodes f hf
  have hq4 : 4 ≤ Fintype.card (RigidScalarConstruction.Roots n N) := by omega
  choose d hd using hom_data_images codes (frameKind terminal) G hq4 f hf ρ hρ
  have himages (i : Fin 3) : ∃ B : Kind State terminal,
      (codePairs codes (frameKind terminal i)).image (fun p => p.image ρ) = codePairs codes B := by
    obtain ⟨B, hB⟩ := hcodes (d i)
    exact ⟨B, hom_code_eq codes (frameKind terminal) G f hf ρ hρ i (d i) (hd i) B hB⟩
  have hrho : ρ = Equiv.refl _ := RigidScalarConstruction.three_physical_codes_rigid terminal C hr ρ
    (himages 0) (himages 1) (himages 2)
  have hroots (r) : f (Sum.inl r) = Sum.inl r := by simpa only [hrho, Equiv.refl_apply] using hρ r
  refine ⟨hroots, ?_⟩
  intro i
  refine ⟨d i, hd i, ?_⟩
  have hunique (B : Kind State terminal)
      (hB : GuardedRootCode.CodeCompatible (codePairs codes) G (d i) B) : B = frameKind terminal i := by
    have heq := hom_code_eq codes (frameKind terminal) G f hf ρ hρ i (d i) (hd i) B hB
    have heq' : codePairs codes (frameKind terminal i) = codePairs codes B := by
      simpa only [hrho, Equiv.coe_refl, Finset.image_id, Finset.image_id'] using heq
    exact ((codePairs_injective codes (by omega)) heq').symm
  obtain ⟨B, hB⟩ := hcodes (d i)
  have hi : GuardedRootCode.CodeCompatible (codePairs codes) G (d i) (frameKind terminal i) :=
    hunique B hB ▸ hB
  ext B
  simp only [GuardedRootCode.candidates, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_singleton]
  exact ⟨hunique B, fun hB => hB ▸ hi⟩

end TuranUniversality.StructuralThree.PhysicalFramePinning
