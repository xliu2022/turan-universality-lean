module

public import TuranUniversality.StructuralThree.ClockedFramePinning
public import TuranUniversality.StructuralThree.SaturatedIncidenceSemantics
public import TuranUniversality.Density.WeightedHom

@[expose] public section

/-! # Positive density and exact counting of the actual three-code frame

The unrestricted source homomorphism sum is computed by independent choices
of its vertices.  Complete root codes give the product lower bound; actual
root and type pinning makes it an equality.
-/

noncomputable section

open scoped BigOperators Classical

namespace TuranUniversality.Density

theorem weightedMean_pointwise {I V : Type*} [Fintype I] [DecidableEq I]
    [Fintype V] (x : V → ℝ) (Q : I → V → Prop) :
    weightedMean x (fun f : I → V => if ∀ i, Q i (f i) then 1 else 0) =
      ∏ i, ∑ v, if Q i v then x v else 0 := by
  classical
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro f _
  by_cases h : ∀ i, Q i (f i)
  · simp [h, productWeight]
  · simp only [h, ite_false, mul_zero]
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm

end TuranUniversality.Density

namespace TuranUniversality.StructuralThree.OrdinaryCodeFrame

open Weighted Density

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

universe u v w t c
variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  {Data : Type t} {Components : Type c}
  [Fintype Data] [DecidableEq Data] [Fintype Components]
  {S : ScalarData Roots Kinds Modules}

def CorrectSlot (kind : Data → Kinds) (A : Fin 3 → Kinds) :
    Vertex Roots → Roots ⊕ Data → Prop
  | .inl r, .inl s => s = r
  | .inr i, .inr d => kind d = A i
  | _, _ => False

theorem slot_mean (kind : Data → Kinds) (A : Fin 3 → Kinds)
    (z : Roots → ℝ) (x : Data → ℝ) :
    weightedMean (Sum.elim z x)
      (fun f : Vertex Roots → Roots ⊕ Data => if ∀ i, CorrectSlot kind A i (f i) then 1 else 0) =
      (∏ r, z r) * ∏ i : Fin 3, (typePartition kind).mass x (A i) := by
  rw [weightedMean_pointwise, Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro r _
    simp [Fintype.sum_sum_type, CorrectSlot]
  · apply Finset.prod_congr rfl
    intro i _
    simp [Fintype.sum_sum_type, CorrectSlot, TypePartition.mass, typePartition, Finset.sum_filter]

theorem saturated_hom_of_correct_slots (P : SaturatedPresentation S Data Components)
    (A : Fin 3 → Kinds) (f : Vertex Roots → Roots ⊕ Data)
    (hf : ∀ i, CorrectSlot P.kind A i (f i)) : (graph S.codes A).IsHom P.graph f := by
  have hroot (r : Roots) : f (.inl r) = .inl r := by
    have h := hf (.inl r)
    cases he : f (.inl r) with
    | inl s => exact congrArg Sum.inl (by simpa [he, CorrectSlot] using h)
    | inr d => simp [he, CorrectSlot] at h
  have hdata (i : Fin 3) : ∃ d : Data, f (.inr i) = .inr d ∧ P.kind d = A i := by
    have h := hf (.inr i)
    cases he : f (.inr i) with
    | inl r => simp [he, CorrectSlot] at h
    | inr d => exact ⟨d,rfl,by simpa [he, CorrectSlot] using h⟩
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
    have heq : (p.image Sum.inl).image f = p.disjSum (∅ : Finset Data) := by
      rw [Finset.disjSum_empty, Finset.map_eq_image, Finset.image_image]
      exact Finset.image_congr (fun r _ => hroot r)
    rw [heq]
    apply Finset.mem_image.mpr
    refine ⟨(p,∅), ?_, rfl⟩
    apply (P.model.mem_rootTriples p).mp
    simpa [SaturatedPresentation.model, TypedModel.model, LinkData.model_rootTriples, TypedModel.links] using hp
  · obtain ⟨i,_,he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨d,hd,hkind⟩ := hdata i
    have heq : (p.disjSum {i}).image f = p.disjSum {d} := by
      ext a
      constructor
      · rintro ha
        obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
        cases b with
        | inl r => rw [hroot]; simpa using hb
        | inr j =>
          have hji : j = i := by simpa using hb
          subst j
          rw [hd]
          simp
      · intro ha
        cases a with
        | inl r => exact Finset.mem_image.mpr ⟨.inl r, by simpa using ha, hroot r⟩
        | inr b =>
          have hbd : b = d := by simpa using ha
          subst b
          exact Finset.mem_image.mpr ⟨.inr i, by simp, hd⟩
    rw [heq]
    apply Finset.mem_image.mpr
    refine ⟨(p,{d}), ?_, rfl⟩
    apply (P.model.mem_rootLink d p).mp
    simpa [SaturatedPresentation.model, TypedModel.model, LinkData.model_rootLink, TypedModel.links,
      hkind] using hp

theorem density_lower (P : SaturatedPresentation S Data Components) (A : Fin 3 → Kinds)
    (z : Roots → ℝ) (x : Data → ℝ) (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) :
    (∏ r, z r) * (∏ i : Fin 3, (typePartition P.kind).mass x (A i)) ≤
      (graph S.codes A).weightedHomDensity P.graph (Sum.elim z x) := by
  rw [← slot_mean P.kind A z x]
  apply weightedMean_mono (Sum.elim z x) (by intro a; cases a <;> simp [hz, hx])
  intro f
  by_cases hf : ∀ i, CorrectSlot P.kind A i (f i)
  · rw [ite_eq_left hf, RGraph.homIndicator_of_hom _ _ (saturated_hom_of_correct_slots P A f hf)]
  · rw [ite_eq_right hf]
    exact RGraph.homIndicator_nonneg _ _ _

/-- Pinning determines every source slot, so no permutation factor or
unaccounted homomorphism multiplicity remains. -/
theorem density_eq_of_pinned (P : SaturatedPresentation S Data Components) (A : Fin 3 → Kinds)
    (hpin : ∀ f, (graph S.codes A).IsHom P.graph f → ∀ i, CorrectSlot P.kind A i (f i))
    (z : Roots → ℝ) (x : Data → ℝ) :
    (graph S.codes A).weightedHomDensity P.graph (Sum.elim z x) =
      (∏ r, z r) * ∏ i : Fin 3, (typePartition P.kind).mass x (A i) := by
  rw [← slot_mean P.kind A z x]
  apply weightedMean_congr
  intro f
  have hiff : (graph S.codes A).IsHom P.graph f ↔ ∀ i, CorrectSlot P.kind A i (f i) :=
    ⟨hpin f, saturated_hom_of_correct_slots P A f⟩
  simp [RGraph.homIndicator, hiff]

end TuranUniversality.StructuralThree.OrdinaryCodeFrame

namespace TuranUniversality.StructuralThree.ClockedFixedParameters

open Weighted OrdinaryCodeFrame TuranUniversality.Computation

set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

universe u v
variable {Data : Type u} {Components : Type v}
  [Fintype Data] [DecidableEq Data] [Fintype Components]

/-- For the actual fixed finite forbidden family, the complete-code frame
has exactly the product density, with all pinning premises discharged. -/
theorem Parameters.frame_density_eq (p : Parameters) (β : BinaryWord)
    (P : SaturatedPresentation p.scalar Data Components)
    (hP : RootedGraphPatterns.Free (p.rootedFamily β) P.graph)
    (z : p.Roots → ℝ) (x : Data → ℝ) :
    p.frame.weightedHomDensity P.graph (Sum.elim z x) =
      (∏ r, z r) * ∏ i : Fin 3, (typePartition P.kind).mass x
        (PhysicalFramePinning.frameKind (StructuralClockedMachine.terminal p.padding) i) := by
  refine density_eq_of_pinned P
    (PhysicalFramePinning.frameKind (StructuralClockedMachine.terminal p.padding)) ?_ z x
  intro f hf a
  have hpin := p.frame_hom_pins β P.graph hP f hf
  cases a with
  | inl r => rw [hpin.1 r]; rfl
  | inr i =>
    obtain ⟨d,hd,hdecl⟩ := hpin.2 i
    rw [hd]
    change P.kind d = _
    have hq : 0 < Fintype.card p.Roots := by
      have hh := p.root_frame_large
      omega
    rw [P.graph_declared hq] at hdecl
    exact Finset.singleton_inj.mp hdecl

end TuranUniversality.StructuralThree.ClockedFixedParameters
