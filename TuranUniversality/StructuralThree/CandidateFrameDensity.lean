module

public import TuranUniversality.StructuralThree.OrdinaryFrameDensity
public import TuranUniversality.StructuralThree.ActualCandidateMass

@[expose] public section

/-! # Frame density on arbitrary candidate-class presentations

No global type assignment is made. The three data slots are counted by
their actual singleton candidate classes; all other data vertices may be
ambiguous. Root and code completion make every correct slot choice an
actual ordinary frame homomorphism.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.OrdinaryCodeFrame

open Weighted Density
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

universe u v w
variable {Roots : Type u} {Kinds : Type v} {Data : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Data] [DecidableEq Data]

def DeclaredSlot (E : Kinds → Finset (Finset Roots)) (H : RGraph (Roots ⊕ Data) 3)
    (A : Fin 3 → Kinds) : Vertex Roots → Roots ⊕ Data → Prop
  | .inl r, .inl s => s = r
  | .inr i, .inr d => GuardedRootCode.candidates E H d = {A i}
  | _, _ => False

theorem declared_slot_mean (E : Kinds → Finset (Finset Roots))
    (H : RGraph (Roots ⊕ Data) 3) (A : Fin 3 → Kinds)
    (z : Roots → ℝ) (x : Data → ℝ) :
    weightedMean (Sum.elim z x)
      (fun f : Vertex Roots → Roots ⊕ Data => if ∀ i, DeclaredSlot E H A i (f i) then 1 else 0) =
      (∏ r, z r) * ∏ i : Fin 3, ActualCandidateMass.mass E H (fun C => C = {A i}) x := by
  rw [weightedMean_pointwise,Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro r _
    simp [Fintype.sum_sum_type,DeclaredSlot]
  · apply Finset.prod_congr rfl
    intro i _
    simp [Fintype.sum_sum_type,DeclaredSlot,ActualCandidateMass.mass_eq_sum]

theorem fullCode_of_fixed (C : CodeSystem Roots Kinds)
    (H : RGraph (Roots ⊕ Data) 3)
    (hfixed : ActualCodeCompletion.graph (codePairs C) H = H)
    (d : Data) (k : Kinds) (hd : GuardedRootCode.candidates (codePairs C) H d = {k}) :
    (RootedModel.ofRGraph H).rootLink d = codePairs C k := by
  have hc := ActualCodeCompletion.graph_rootLink (codePairs C) H d
  rw [hfixed] at hc
  rw [hc]
  apply CodeCandidates.completion_of_singleton
  · rwa [ActualCodeCompletion.candidates_bridge]
  · exact Finset.sdiff_subset

theorem hom_of_declared_slots (C : CodeSystem Roots Kinds) (A : Fin 3 → Kinds)
    (H : RGraph (Roots ⊕ Data) 3)
    (hroot : (RootedModel.ofRGraph H).rootTriples = Finset.univ.powersetCard 3)
    (hfixed : ActualCodeCompletion.graph (codePairs C) H = H)
    (f : Vertex Roots → Roots ⊕ Data)
    (hf : ∀ i, DeclaredSlot (codePairs C) H A i (f i)) :
    (graph C A).IsHom H f := by
  have hroots (r : Roots) : f (.inl r) = .inl r := by
    have h := hf (.inl r)
    cases he : f (.inl r) with
    | inl s => exact congrArg Sum.inl (by simpa [he,DeclaredSlot] using h)
    | inr d => simp [he,DeclaredSlot] at h
  have hdata (i : Fin 3) : ∃ d : Data, f (.inr i) = .inr d ∧
      GuardedRootCode.candidates (codePairs C) H d = {A i} := by
    have h := hf (.inr i)
    cases he : f (.inr i) with
    | inl r => simp [he,DeclaredSlot] at h
    | inr d => exact ⟨d,rfl,by simpa [he,DeclaredSlot] using h⟩
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
    have heq : (p.image Sum.inl).image f = p.disjSum (∅ : Finset Data) := by
      rw [Finset.disjSum_empty,Finset.map_eq_image,Finset.image_image]
      exact Finset.image_congr (fun r _ => hroots r)
    rw [heq]
    apply (ActualRootedLinks.mem_ofRGraph H p ∅).mp
    apply (RootedModel.mem_rootTriples _ _).mp
    rwa [hroot]
  · obtain ⟨i,_,he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨d,hd,hdecl⟩ := hdata i
    have heq : (p.disjSum {i}).image f = p.disjSum {d} := by
      ext a
      constructor
      · intro ha
        obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
        cases b with
        | inl r => rw [hroots]; simpa using hb
        | inr j =>
          have hji : j = i := by simpa using hb
          subst j
          rw [hd]
          simp
      · intro ha
        cases a with
        | inl r => exact Finset.mem_image.mpr ⟨.inl r,by simpa using ha,hroots r⟩
        | inr b =>
          have hbd : b = d := by simpa using ha
          subst b
          exact Finset.mem_image.mpr ⟨.inr i,by simp,hd⟩
    rw [heq]
    apply (ActualRootedLinks.mem_ofRGraph H p {d}).mp
    apply (RootedModel.mem_rootLink _ _ _).mp
    rwa [fullCode_of_fixed C H hfixed d (A i) hdecl]

theorem candidate_density_eq_of_pinned (C : CodeSystem Roots Kinds) (A : Fin 3 → Kinds)
    (H : RGraph (Roots ⊕ Data) 3)
    (hroot : (RootedModel.ofRGraph H).rootTriples = Finset.univ.powersetCard 3)
    (hfixed : ActualCodeCompletion.graph (codePairs C) H = H)
    (hpin : ∀ f, (graph C A).IsHom H f → ∀ i, DeclaredSlot (codePairs C) H A i (f i))
    (z : Roots → ℝ) (x : Data → ℝ) :
    (graph C A).weightedHomDensity H (Sum.elim z x) =
      (∏ r, z r) * ∏ i : Fin 3, ActualCandidateMass.mass (codePairs C) H (fun B => B = {A i}) x := by
  rw [← declared_slot_mean (codePairs C) H A z x]
  apply weightedMean_congr
  intro f
  have hiff : (graph C A).IsHom H f ↔ ∀ i, DeclaredSlot (codePairs C) H A i (f i) :=
    ⟨hpin f,hom_of_declared_slots C A H hroot hfixed f⟩
  simp [RGraph.homIndicator,hiff]

end TuranUniversality.StructuralThree.OrdinaryCodeFrame

namespace TuranUniversality.StructuralThree.ClockedFixedParameters

open Weighted OrdinaryCodeFrame TuranUniversality.Computation

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

universe u
variable {Data : Type u} [Fintype Data] [DecidableEq Data]

/-- Exact counting uses the original actual singleton-candidate classes;
there is no global declaration or saturation premise. -/
theorem Parameters.candidate_frame_density_eq (p : Parameters) (β : BinaryWord)
    (H : RGraph (p.Roots ⊕ Data) 3) (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
    (hroot : (RootedModel.ofRGraph H).rootTriples = Finset.univ.powersetCard 3)
    (hfixed : ActualCodeCompletion.graph (codePairs p.scalar.codes) H = H)
    (z : p.Roots → ℝ) (x : Data → ℝ) :
    p.frame.weightedHomDensity H (Sum.elim z x) =
      (∏ r, z r) * ∏ i : Fin 3, ActualCandidateMass.mass (codePairs p.scalar.codes) H
        (fun B => B = {PhysicalFramePinning.frameKind (StructuralClockedMachine.terminal p.padding) i}) x := by
  apply candidate_density_eq_of_pinned p.scalar.codes
    (PhysicalFramePinning.frameKind (StructuralClockedMachine.terminal p.padding)) H hroot hfixed
  intro f hf a
  have hp := p.frame_hom_pins β H hH f hf
  cases a with
  | inl r => rw [hp.1 r]; rfl
  | inr i =>
    obtain ⟨d,hd,hdecl⟩ := hp.2 i
    rw [hd]
    exact hdecl

end TuranUniversality.StructuralThree.ClockedFixedParameters
