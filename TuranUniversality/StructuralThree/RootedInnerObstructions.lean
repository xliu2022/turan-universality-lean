module

public import TuranUniversality.StructuralThree.RootedGraphPatterns
public import TuranUniversality.StructuralThree.RootedPositivePatterns

@[expose] public section

/-! # Actual rooted graph obstructions for the inner forbidden graph

The direct construction places every vertex of the source graph in the data
sort and leaves the named roots isolated. A data-preserving homomorphism
into an outer/inner union is exactly a data-sorted homomorphism into its inner
graph. If the source has an edge, any old unsorted inner homomorphism can be
made data-sorted: its edge supplies a data vertex for any isolated positions.

For an edgeless source and a nonempty root carrier, the old `HomFree` test
also sees maps sending isolated source vertices to roots. The total compiler
handles this case explicitly by a zero-data edgeless obstruction, which is
realized in every rooted target. Thus its final singleton family agrees with
the old `HomFree` condition for arbitrary source graphs, including empty
source or data carriers, without a hidden inhabitedness assumption.
-/

namespace TuranUniversality.StructuralThree.RootedInnerObstructions

open RootedGraphPatterns

universe u v w t
variable {Roots : Type u} {Data : Type v} {C : Type w} {W : Type t}
  [DecidableEq Roots] [DecidableEq Data] [DecidableEq C] [DecidableEq W]

/-- A homomorphism whose source vertices all map to actual data. -/
def DataHom (P : RGraph C 3) (J : RGraph (Roots ⊕ Data) 3) : Prop :=
  ∃ f : C → Data, P.IsHom J (Sum.inr ∘ f)

/-- Every source vertex becomes data; the named roots have no incidences. -/
def graph (P : RGraph C 3) : RGraph (Roots ⊕ C) 3 where
  edges := P.edges.image (fun e => e.image Sum.inr)
  uniform e he := by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.card_image_of_injective _ Sum.inr_injective]
    exact P.uniform d hd

theorem graph_dataOnly (P : RGraph C 3) :
    RootedPositivePatterns.DataOnly (graph (Roots := Roots) P) := by
  intro e he
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp he
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have hm := Finset.mem_toLeft.mp hi
  simp at hm

theorem graph_hom_iff (P : RGraph C 3) (H : RGraph (Roots ⊕ Data) 3)
    (f : C → Data) :
    (graph P).IsHom H (Sum.map id f) ↔ P.IsHom H (Sum.inr ∘ f) := by
  constructor
  · intro h e he
    have hh := h (e.image Sum.inr) (Finset.mem_image.mpr ⟨e, he, rfl⟩)
    simpa [Finset.image_image, Function.comp_def] using hh
  · intro h e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    simpa [Finset.image_image, Function.comp_def] using h d hd

/-- A data-sorted source edge cannot be supplied by the outer graph. -/
theorem data_hom_union_iff (P : RGraph C 3) (G J : RGraph (Roots ⊕ Data) 3)
    (hG : RootShadow.IsOuter G) (f : C → Data) :
    P.IsHom (ProtectedPayloadGraph.union G J) (Sum.inr ∘ f) ↔
      P.IsHom J (Sum.inr ∘ f) := by
  constructor
  · intro h e he
    rcases (ProtectedPayloadGraph.mem_union_edges G J _).mp (h e he) with ho | hi
    · obtain ⟨i, hi⟩ := hG _ ho
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hi
      exact False.elim (by cases ha)
    · exact hi
  · intro h e he
    exact (ProtectedPayloadGraph.mem_union_edges G J _).mpr (Or.inr (h e he))

theorem dataHom_to_hom (P : RGraph C 3) (J : RGraph (Roots ⊕ Data) 3)
    (h : DataHom P J) : ∃ f : C → Roots ⊕ Data, P.IsHom J f := by
  obtain ⟨f, hf⟩ := h
  exact ⟨Sum.inr ∘ f, hf⟩

/-- A supplied data vertex replaces any root images of isolated positions.
Vertices on an edge were already forced into the data sort. -/
theorem dataHom_of_hom_of_nonempty_data (P : RGraph C 3)
    (J : RGraph (Roots ⊕ Data) 3) (hJ : RootedPositivePatterns.DataOnly J)
    (hdata : Nonempty Data) (f : C → Roots ⊕ Data) (hf : P.IsHom J f) :
    DataHom P J := by
  obtain ⟨d⟩ := hdata
  let g : C → Data := fun c => Sum.elim (fun _ => d) id (f c)
  refine ⟨g, ?_⟩
  intro e he
  have him : e.image (Sum.inr ∘ g) = e.image f := by
    apply Finset.image_congr
    intro c hc
    obtain ⟨a, ha⟩ := hJ.mem_inr (hf e he) (Finset.mem_image.mpr ⟨c, hc, rfl⟩)
    simp [g, ha]
  rw [him]
  exact hf e he

theorem hom_iff_dataHom_of_nonempty_data (P : RGraph C 3)
    (J : RGraph (Roots ⊕ Data) 3) (hJ : RootedPositivePatterns.DataOnly J)
    (hdata : Nonempty Data) :
    (∃ f : C → Roots ⊕ Data, P.IsHom J f) ↔ DataHom P J := by
  constructor
  · rintro ⟨f, hf⟩
    exact dataHom_of_hom_of_nonempty_data P J hJ hdata f hf
  · exact dataHom_to_hom P J

/-- One actual source edge supplies the data value needed for all isolated
positions. No nonempty data carrier is assumed in this theorem. -/
theorem hom_iff_dataHom_of_edges_nonempty (P : RGraph C 3)
    (hP : P.edges.Nonempty) (J : RGraph (Roots ⊕ Data) 3)
    (hJ : RootedPositivePatterns.DataOnly J) :
    (∃ f : C → Roots ⊕ Data, P.IsHom J f) ↔ DataHom P J := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨e, he⟩ := hP
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [P.uniform e he]; decide : 0 < e.card)
    obtain ⟨d, _⟩ := hJ.mem_inr (hf e he) (Finset.mem_image.mpr ⟨c, hc, rfl⟩)
    exact dataHom_of_hom_of_nonempty_data P J hJ ⟨d⟩ f hf
  · exact dataHom_to_hom P J

/-- With no isolated source vertices every image is already data. This
also covers the empty source, without selecting any replacement vertex. -/
theorem hom_iff_dataHom_of_no_isolated (P : RGraph C 3)
    (hP : ∀ c : C, c ∈ InnerEndpoints.endpoints P)
    (J : RGraph (Roots ⊕ Data) 3) (hJ : RootedPositivePatterns.DataOnly J) :
    (∃ f : C → Roots ⊕ Data, P.IsHom J f) ↔ DataHom P J := by
  constructor
  · rintro ⟨f, hf⟩
    have hdata : ∀ c : C, ∃ a : Data, f c = Sum.inr a := by
      intro c
      obtain ⟨e, he, hc⟩ := (InnerEndpoints.mem_endpoints P c).mp (hP c)
      exact hJ.mem_inr (hf e he) (Finset.mem_image.mpr ⟨c, hc, rfl⟩)
    choose g hg using hdata
    refine ⟨g, ?_⟩
    have heq : Sum.inr ∘ g = f := funext (fun c => (hg c).symm)
    simpa only [heq] using hf
  · exact dataHom_to_hom P J

/-- If there are no roots, the ordinary target carrier is already data. -/
theorem hom_iff_dataHom_of_isEmpty_roots [IsEmpty Roots] (P : RGraph C 3)
    (J : RGraph (Roots ⊕ Data) 3) :
    (∃ f : C → Roots ⊕ Data, P.IsHom J f) ↔ DataHom P J := by
  constructor
  · rintro ⟨f, hf⟩
    let g : C → Data := fun c => Sum.elim isEmptyElim id (f c)
    refine ⟨g, ?_⟩
    have heq : Sum.inr ∘ g = f := by
      funext c
      cases h : f c with
      | inl i => exact isEmptyElim i
      | inr a => simp [g, h]
    simpa only [heq] using hf
  · exact dataHom_to_hom P J

/-- Exact edgeless boundary for the old, unsorted homomorphism relation. -/
theorem exists_hom_edgeless_iff {n : ℕ} (P : RGraph (Fin n) 3)
    (hP : P.edges = ∅) (H : RGraph W 3) :
    (∃ f : Fin n → W, P.IsHom H f) ↔ n = 0 ∨ Nonempty W := by
  constructor
  · rintro ⟨f, _⟩
    by_cases hn : n = 0
    · exact Or.inl hn
    · exact Or.inr ⟨f ⟨0, Nat.pos_of_ne_zero hn⟩⟩
  · intro h
    rcases h with hn | hw
    · subst n
      refine ⟨Fin.elim0, ?_⟩
      intro e he
      exact False.elim (Finset.notMem_empty e (hP ▸ he))
    · obtain ⟨w⟩ := hw
      refine ⟨fun _ => w, ?_⟩
      intro e he
      exact False.elim (Finset.notMem_empty e (hP ▸ he))

/-- The data-sorted edgeless test needs data unless its source is empty. -/
theorem dataHom_edgeless_iff {n : ℕ} (P : RGraph (Fin n) 3)
    (hP : P.edges = ∅) (J : RGraph (Roots ⊕ Data) 3) :
    DataHom P J ↔ n = 0 ∨ Nonempty Data := by
  constructor
  · rintro ⟨f, _⟩
    by_cases hn : n = 0
    · exact Or.inl hn
    · exact Or.inr ⟨f ⟨0, Nat.pos_of_ne_zero hn⟩⟩
  · intro h
    rcases h with hn | ha
    · subst n
      refine ⟨Fin.elim0, ?_⟩
      intro e he
      exact False.elim (Finset.notMem_empty e (hP ▸ he))
    · obtain ⟨a⟩ := ha
      refine ⟨fun _ => a, ?_⟩
      intro e he
      exact False.elim (Finset.notMem_empty e (hP ▸ he))

/-- The direct all-data graph, retaining every source vertex. -/
def direct {n : ℕ} (P : RGraph (Fin n) 3) : Packed Roots := pack (graph P)

theorem realizes_direct_iff {n : ℕ} (P : RGraph (Fin n) 3)
    (G J : RGraph (Roots ⊕ Data) 3) (hG : RootShadow.IsOuter G) :
    Realizes (direct P) (ProtectedPayloadGraph.union G J) ↔ DataHom P J := by
  change (∃ f : Fin n → Data,
    (graph P).IsHom (ProtectedPayloadGraph.union G J) (Sum.map id f)) ↔ _
  simp only [graph_hom_iff, data_hom_union_iff P G J hG, DataHom]

theorem not_realizes_direct_iff_homFree_of_edges_nonempty {n : ℕ}
    (P : RGraph (Fin n) 3) (hP : P.edges.Nonempty)
    (G J : RGraph (Roots ⊕ Data) 3) (hG : RootShadow.IsOuter G)
    (hJ : RootedPositivePatterns.DataOnly J) :
    ¬ Realizes (direct P) (ProtectedPayloadGraph.union G J) ↔ P.HomFree J := by
  rw [realizes_direct_iff P G J hG, RGraph.HomFree,
    hom_iff_dataHom_of_edges_nonempty P hP J hJ]

/-- No data positions and no edges: every rooted target realizes this graph. -/
def universal : Packed Roots := pack (RGraph.empty (Roots ⊕ Fin 0) 3)

theorem realizes_universal (H : RGraph (Roots ⊕ Data) 3) :
    Realizes universal H := by
  change ∃ f : Fin 0 → Data,
    (RGraph.empty (Roots ⊕ Fin 0) 3).IsHom H (Sum.map id f)
  refine ⟨Fin.elim0, ?_⟩
  intro e he
  exact False.elim (Finset.notMem_empty e he)

variable [Fintype Roots]

/-- The total effective compiler. Its exceptional branch is necessary only
because the old inner HomFree test permits isolated vertices to map to roots. -/
def compile {n : ℕ} (P : RGraph (Fin n) 3) : Packed Roots :=
  if P.edges = ∅ ∧ 0 < Fintype.card Roots then universal else direct P

/-- One actual rooted graph suffices for the complete old inner test. -/
def family {n : ℕ} (P : RGraph (Fin n) 3) : Finset (Packed Roots) := {compile P}

theorem realizes_compile_iff {n : ℕ} (P : RGraph (Fin n) 3)
    (G J : RGraph (Roots ⊕ Data) 3) (hG : RootShadow.IsOuter G)
    (hJ : RootedPositivePatterns.DataOnly J) :
    Realizes (compile P) (ProtectedPayloadGraph.union G J) ↔
      ∃ f : Fin n → Roots ⊕ Data, P.IsHom J f := by
  unfold compile
  split_ifs with h
  · have hr : Nonempty Roots := Fintype.card_pos_iff.mp h.2
    obtain ⟨i⟩ := hr
    constructor
    · intro _
      exact (exists_hom_edgeless_iff P h.1 J).mpr (Or.inr ⟨Sum.inl i⟩)
    · intro _
      exact realizes_universal _
  · rw [realizes_direct_iff P G J hG]
    by_cases he : P.edges = ∅
    · have hr : Fintype.card Roots = 0 := Nat.eq_zero_of_not_pos (fun hp => h ⟨he, hp⟩)
      let : IsEmpty Roots := Fintype.card_eq_zero_iff.mp hr
      exact (hom_iff_dataHom_of_isEmpty_roots P J).symm
    · exact (hom_iff_dataHom_of_edges_nonempty P (Finset.nonempty_iff_ne_empty.mpr he) J hJ).symm

/-- The final equivalence needs neither an edge in P, nor an inhabited data
carrier, nor a condition excluding isolated source vertices. -/
theorem free_family_iff {n : ℕ} (P : RGraph (Fin n) 3)
    (G J : RGraph (Roots ⊕ Data) 3) (hG : RootShadow.IsOuter G)
    (hJ : RootedPositivePatterns.DataOnly J) :
    Free (family P) (ProtectedPayloadGraph.union G J) ↔ P.HomFree J := by
  rw [family, free_singleton, realizes_compile_iff P G J hG hJ, RGraph.HomFree]

@[simp] theorem family_card {n : ℕ} (P : RGraph (Fin n) 3) :
    (family (Roots := Roots) P).card = 1 := by simp [family]

@[simp] theorem direct_order {n : ℕ} (P : RGraph (Fin n) 3) :
    order (direct (Roots := Roots) P) = Fintype.card Roots + n := rfl

theorem compile_order_le {n : ℕ} (P : RGraph (Fin n) 3) :
    order (compile (Roots := Roots) P) ≤ Fintype.card Roots + n := by
  unfold compile
  split_ifs
  · simp [order, universal, pack]
  · exact le_refl _

theorem family_order_le {n : ℕ} (P : RGraph (Fin n) 3)
    (A : Packed Roots) (hA : A ∈ family P) :
    order A ≤ Fintype.card Roots + n := by
  have h : A = compile P := Finset.mem_singleton.mp hA
  rw [h]
  exact compile_order_le P

theorem compile_dataOnly {n : ℕ} (P : RGraph (Fin n) 3) :
    RootedPositivePatterns.DataOnly (compile (Roots := Roots) P).2 := by
  change (fun A : Packed Roots => RootedPositivePatterns.DataOnly A.2) (compile P)
  by_cases h : P.edges = ∅ ∧ 0 < Fintype.card Roots
  · rw [compile, ite_eq_left h]
    intro e he
    exact False.elim (Finset.notMem_empty e he)
  · rw [compile, ite_eq_right h]
    exact graph_dataOnly P

end TuranUniversality.StructuralThree.RootedInnerObstructions
