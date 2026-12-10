module

public import TuranUniversality.StructuralThree.RootedGraphPatterns

@[expose] public section

/-! # Actual bounded witnesses for failure of a rooted finite graph family

A realization uses only the image of its finite data carrier. Restriction
to those actual data vertices, retaining the named roots, is still a
realization of the same forbidden graph. This extracts a genuine bounded
subgraph witness and covers empty data carriers without a default vertex.
It does not by itself eliminate the root names.
-/

namespace TuranUniversality.StructuralThree.RootedGraphWitnesses

open RootedGraphPatterns

universe u v
variable {Roots : Type u} {Data : Type v}
  [DecidableEq Roots] [DecidableEq Data] [Fintype Roots]

/-- Retain exactly a finite set of data vertices together with every root. -/
def restrictData (H : RGraph (Roots ⊕ Data) 3) (S : Finset Data) :
    RGraph (Roots ⊕ ↥S) 3 where
  edges := (Finset.univ.powersetCard 3).filter
    (fun e => e.image (Sum.map id (fun a : ↥S => a.val)) ∈ H.edges)
  uniform _ he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

theorem restrictData_eq (H : RGraph (Roots ⊕ Data) 3) (S : Finset Data) :
    restrictData H S = H.functionalPullback (Sum.map id (fun a : ↥S => a.val)) := by
  apply RGraph.ext
  ext e
  simp [restrictData, Finset.mem_powersetCard]

theorem restrictData_isHom (H : RGraph (Roots ⊕ Data) 3) (S : Finset Data) :
    (restrictData H S).IsHom H (Sum.map id (fun a : ↥S => a.val)) := by
  rw [restrictData_eq]
  exact H.functionalPullback_isHom _

omit [DecidableEq Roots] [DecidableEq Data] in
theorem restrictData_vertex_card (S : Finset Data) :
    Fintype.card (Roots ⊕ ↥S) = Fintype.card Roots + S.card := by simp

/-- A real occurrence has an actual witness using at most the source's
number of data vertices. Its source identifications are preserved. -/
theorem realizes_on_finite_data (A : Packed Roots) (H : RGraph (Roots ⊕ Data) 3)
    (h : Realizes A H) :
    ∃ S : Finset Data, S.card ≤ A.1 ∧ Realizes A (restrictData H S) := by
  obtain ⟨f, hf⟩ := h
  let S : Finset Data := Finset.univ.image f
  let g : Fin A.1 → ↥S := fun i => ⟨f i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hfac : Sum.map (id : Roots → Roots) (fun a : ↥S => a.val) ∘ Sum.map id g =
      Sum.map id f := by
    funext v
    cases v <;> rfl
  refine ⟨S, ?_, g, ?_⟩
  · exact Finset.card_image_le.trans_eq (by simp)
  · rw [restrictData_eq]
    intro e he
    apply (H.mem_functionalPullback _ _).mpr
    constructor
    · rw [Finset.card_image_of_injOn]
      · exact A.2.uniform e he
      · intro a ha b hb hab
        apply hf.injOn_edge he ha hb
        have hh := congrArg (Sum.map (id : Roots → Roots) (fun a : ↥S => a.val)) hab
        change (Sum.map id (fun a : ↥S => a.val) ∘ Sum.map id g) a =
          (Sum.map id (fun a : ↥S => a.val) ∘ Sum.map id g) b at hh
        simpa only [hfac] using hh
    · rw [Finset.image_image, hfac]
      exact hf e he

/-- Failing a finite family gives a bounded induced-data subgraph which
still fails the very same family. -/
theorem failure_on_finite_data (F : Finset (Packed Roots))
    (H : RGraph (Roots ⊕ Data) 3) (h : ¬ Free F H) :
    ∃ A ∈ F, ∃ S : Finset Data,
      S.card ≤ A.1 ∧ Realizes A (restrictData H S) ∧ ¬ Free F (restrictData H S) := by
  classical
  obtain ⟨A, hA, hreal⟩ : ∃ A ∈ F, Realizes A H := by
    simpa only [Free, not_forall, Classical.not_not, exists_prop] using h
  obtain ⟨S, hcard, hS⟩ := realizes_on_finite_data A H hreal
  exact ⟨A, hA, S, hcard, hS, fun hf => hf A hA hS⟩

/-- A uniform source-order bound is an actual witness-order bound. -/
theorem bounded_failure (F : Finset (Packed Roots)) (B : ℕ)
    (hB : ∀ A ∈ F, order A ≤ B)
    (H : RGraph (Roots ⊕ Data) 3) (h : ¬ Free F H) :
    ∃ S : Finset Data, Fintype.card (Roots ⊕ ↥S) ≤ B ∧ ¬ Free F (restrictData H S) := by
  obtain ⟨A, hA, S, hcard, _, hS⟩ := failure_on_finite_data F H h
  refine ⟨S, ?_, hS⟩
  rw [restrictData_vertex_card S]
  exact (Nat.add_le_add_left hcard _).trans (hB A hA)

end TuranUniversality.StructuralThree.RootedGraphWitnesses
