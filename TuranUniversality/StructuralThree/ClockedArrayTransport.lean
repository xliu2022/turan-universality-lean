module

public import TuranUniversality.StructuralThree.SaturatedIncidenceTransport
public import TuranUniversality.StructuralThree.ClockedFiniteArray

@[expose] public section

/-! # Equal actual arrays give equal canonical core-and-neutral palettes

The two phases and the two core enumerations may differ.  No uniqueness
of a canonical labeling is needed: the entire rooted graph is determined
by the common type and seven-incidence arrays on the named slots.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedArrayTransport

open Weighted TuranUniversality.Computation ClockedFixedParameters ClockedCompletedUpper

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

universe u
variable (p : Parameters) {β β' : BinaryWord} (A : History p β) (B : History p β')
  (phase phase' : Bool)

theorem palette_transport (f : ClockedFiniteArray.Slot p A ≃ ClockedFiniteArray.Slot p B)
    (hk : ∀ a,ClockedFiniteArray.kind p B (f a) = ClockedFiniteArray.kind p A a)
    (hbit : ∀ e a b,ClockedFiniteArray.entry p B phase' e (f a) (f b) =
      ClockedFiniteArray.entry p A phase e a b) :
    (ClockedFiniteArray.presentation p B phase').graph.pullback
      (RootedDataEmbedding.embedding f.toEmbedding) =
        (ClockedFiniteArray.presentation p A phase).graph := by
  exact SaturatedIncidenceTransport.graph_pullback_eq_of_bits
    (ClockedFiniteArray.presentation p A phase) (ClockedFiniteArray.presentation p B phase')
    f hk hbit rfl rfl

variable {I : Type u} [Fintype I] [DecidableEq I]

/-- Both complete rooted palettes agree on the original macro-class
carrier whenever its actual type and sparse arrays agree. -/
theorem same_carrier_palette_eq
    (f : I ≃ ClockedFiniteArray.Slot p A) (g : I ≃ ClockedFiniteArray.Slot p B)
    (hk : ∀ i,ClockedFiniteArray.kind p B (g i) = ClockedFiniteArray.kind p A (f i))
    (hbit : ∀ e i j,ClockedFiniteArray.entry p B phase' e (g i) (g j) =
      ClockedFiniteArray.entry p A phase e (f i) (f j)) :
    RootedDataEmbedding.graph (ClockedFiniteArray.presentation p A phase).graph f.toEmbedding =
      RootedDataEmbedding.graph (ClockedFiniteArray.presentation p B phase').graph g.toEmbedding := by
  let h : ClockedFiniteArray.Slot p A ≃ ClockedFiniteArray.Slot p B := f.symm.trans g
  have hk' (a) : ClockedFiniteArray.kind p B (h a) = ClockedFiniteArray.kind p A a := by
    simpa only [h,Equiv.trans_apply,Equiv.apply_symm_apply] using hk (f.symm a)
  have hbit' (e a b) : ClockedFiniteArray.entry p B phase' e (h a) (h b) =
      ClockedFiniteArray.entry p A phase e a b := by
    simpa only [h,Equiv.trans_apply,Equiv.apply_symm_apply] using hbit e (f.symm a) (f.symm b)
  have hG := palette_transport p A B phase phase' h hk' hbit'
  rw [← RootedDataEmbedding.graph_eq_pullback] at hG
  ext E
  rw [RootedDataEmbedding.mem_graph,RootedDataEmbedding.mem_graph,← hG,
    RootedDataEmbedding.mem_graph,Finset.image_image]
  have hf : (Sum.map (id : p.Roots → p.Roots) h.toEmbedding) ∘
      (Sum.map id f.toEmbedding) = Sum.map id g.toEmbedding := by
    funext v
    cases v <;> simp [h]
  rw [hf]

end TuranUniversality.StructuralThree.ClockedArrayTransport
