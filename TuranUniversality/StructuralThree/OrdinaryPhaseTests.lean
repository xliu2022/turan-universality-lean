module

public import TuranUniversality.StructuralThree.ClockedFramePinning

@[expose] public section

/-! # The two ordinary phase tests

The tests consist of the three-code frame, the three baseline data pairs,
and the two named incidences that distinguish the physical phases.
-/

namespace TuranUniversality.StructuralThree.OrdinaryPhaseTests

open Weighted OrdinaryCodeFrame

universe u v w
variable {Roots : Type u} {Kinds : Type v}
  [Fintype Roots] [DecidableEq Roots]

/-- Insert one actual root into an unordered pair of the three data positions. -/
def pairTriple (r : Roots) (p : Finset (Fin 3)) : Finset (Roots ⊕ Fin 3) :=
  insert (Sum.inl r) (p.image Sum.inr)

omit [Fintype Roots] in
@[simp] theorem mem_pairTriple (r : Roots) (p : Finset (Fin 3)) (v : Roots ⊕ Fin 3) :
    v ∈ pairTriple r p ↔ v = Sum.inl r ∨ ∃ i ∈ p, Sum.inr i = v := by
  simp [pairTriple]

omit [Fintype Roots] in
theorem card_pairTriple (r : Roots) (p : Finset (Fin 3)) :
    (pairTriple r p).card = p.card+1 := by
  rw [pairTriple, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ Sum.inr_injective]

def extraEdges (baseline selected shared : Roots) : Finset (Finset (Roots ⊕ Fin 3)) :=
  (Finset.univ.powersetCard 2).image (pairTriple baseline) ∪
    {pairTriple selected {0,1}, pairTriple shared {0,1}}

def graph (C : CodeSystem Roots Kinds) (A : Fin 3 → Kinds)
    (baseline selected shared : Roots) : RGraph (Roots ⊕ Fin 3) 3 where
  edges := (OrdinaryCodeFrame.graph C A).edges ∪ extraEdges baseline selected shared
  uniform e he := by
    rcases Finset.mem_union.mp he with he | he
    · exact (OrdinaryCodeFrame.graph C A).uniform e he
    · rcases Finset.mem_union.mp he with he | he
      · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
        rw [card_pairTriple, (Finset.mem_powersetCard.mp hp).2]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> rw [card_pairTriple] <;> decide

theorem frame_edges_subset (C : CodeSystem Roots Kinds) (A : Fin 3 → Kinds)
    (baseline selected shared : Roots) :
    (OrdinaryCodeFrame.graph C A).edges ⊆ (graph C A baseline selected shared).edges :=
  Finset.subset_union_left

theorem baseline_edge (C : CodeSystem Roots Kinds) (A : Fin 3 → Kinds)
    (baseline selected shared : Roots) (p : Finset (Fin 3)) (hp : p.card = 2) :
    pairTriple baseline p ∈ (graph C A baseline selected shared).edges :=
  Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr
    ⟨p, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hp⟩, rfl⟩))

theorem selected_edge (C : CodeSystem Roots Kinds) (A : Fin 3 → Kinds)
    (baseline selected shared : Roots) :
    pairTriple selected {0,1} ∈ (graph C A baseline selected shared).edges :=
  Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))

theorem shared_edge (C : CodeSystem Roots Kinds) (A : Fin 3 → Kinds)
    (baseline selected shared : Roots) :
    pairTriple shared {0,1} ∈ (graph C A baseline selected shared).edges :=
  Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))

theorem coversPairs (C : CodeSystem Roots Kinds) (A : Fin 3 → Kinds)
    (hq : 4 ≤ Fintype.card Roots) (baseline selected shared : Roots) :
    (graph C A baseline selected shared).CoversPairs := by
  intro x y hxy
  cases x with
  | inl r =>
    cases y with
    | inl s =>
      obtain ⟨e,he,hr,hs⟩ := (RGraph.clique_coversPairs (V := Roots)
        (by decide : 2 ≤ 3) (by omega)) r s (by simpa using hxy)
      refine ⟨e.image Sum.inl, frame_edges_subset C A baseline selected shared
        (OrdinaryCodeFrame.root_hom C A e he), ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨r,hr,rfl⟩
      · exact Finset.mem_image.mpr ⟨s,hs,rfl⟩
    | inr i =>
      obtain ⟨s,_,hcode⟩ := perfect_code_neighbor (C.missing (A i)) hq r
      refine ⟨{Sum.inl r,Sum.inl s,Sum.inr i}, frame_edges_subset C A baseline selected shared
        (OrdinaryCodeFrame.pair_edge C A i r s hcode), ?_, ?_⟩ <;> simp
  | inr i =>
    cases y with
    | inl r =>
      obtain ⟨s,_,hcode⟩ := perfect_code_neighbor (C.missing (A i)) hq r
      refine ⟨{Sum.inl r,Sum.inl s,Sum.inr i}, frame_edges_subset C A baseline selected shared
        (OrdinaryCodeFrame.pair_edge C A i r s hcode), ?_, ?_⟩ <;> simp
    | inr j =>
      have hij : i ≠ j := by simpa using hxy
      refine ⟨pairTriple baseline {i,j}, baseline_edge C A baseline selected shared {i,j}
        (Finset.card_pair hij), ?_, ?_⟩ <;> simp

variable {Data : Type w} [DecidableEq Data]

theorem hom_frame (C : CodeSystem Roots Kinds) (A : Fin 3 → Kinds)
    (baseline selected shared : Roots) (G : RGraph (Roots ⊕ Data) 3)
    (f : Roots ⊕ Fin 3 → Roots ⊕ Data)
    (hf : (graph C A baseline selected shared).IsHom G f) :
    (OrdinaryCodeFrame.graph C A).IsHom G f :=
  fun e he => hf e (frame_edges_subset C A baseline selected shared he)

end TuranUniversality.StructuralThree.OrdinaryPhaseTests
