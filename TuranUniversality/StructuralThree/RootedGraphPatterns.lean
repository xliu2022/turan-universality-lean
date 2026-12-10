module

public import TuranUniversality.Hypergraph.Hom
public import TuranUniversality.StructuralThree.FunctionalPullback

@[expose] public section

/-! # Finite catalogues of arbitrary rooted three-graphs

Each member is an actual three-graph with finitely many numbered data
vertices. Its edges may have any distribution between roots and data.
The allowed maps fix every named root and send data vertices to data.
No inhabitance assumption on the target data carrier is imposed.
-/

namespace TuranUniversality.StructuralThree.RootedGraphPatterns

universe u v w
variable {Roots : Type u} {Data : Type v} {Data' : Type w}
  [DecidableEq Roots] [DecidableEq Data] [DecidableEq Data']

/-- A finite rooted graph together with its number of data vertices. -/
abbrev Packed (Roots : Type u) [DecidableEq Roots] :=
  Σ n : ℕ, RGraph (Roots ⊕ Fin n) 3

def pack {n : ℕ} (A : RGraph (Roots ⊕ Fin n) 3) : Packed Roots := ⟨n, A⟩

/-- Realization uses an actual edge-preserving map, with roots fixed. -/
def Realizes (A : Packed Roots) (H : RGraph (Roots ⊕ Data) 3) : Prop :=
  ∃ f : Fin A.1 → Data, A.2.IsHom H (Sum.map id f)

@[instance_reducible] def realizesDecidable [Fintype Data]
    (A : Packed Roots) (H : RGraph (Roots ⊕ Data) 3) : Decidable (Realizes A H) :=
  inferInstanceAs (Decidable (∃ f : Fin A.1 → Data, A.2.IsHom H (Sum.map id f)))

attribute [instance] realizesDecidable

@[simp] theorem realizes_pack {n : ℕ} (A : RGraph (Roots ⊕ Fin n) 3)
    (H : RGraph (Roots ⊕ Data) 3) :
    Realizes (pack A) H ↔ ∃ f : Fin n → Data, A.IsHom H (Sum.map id f) := Iff.rfl

def Free (F : Finset (Packed Roots)) (H : RGraph (Roots ⊕ Data) 3) : Prop :=
  ∀ A ∈ F, ¬ Realizes A H

@[instance_reducible] def freeDecidable [Fintype Data]
    (F : Finset (Packed Roots)) (H : RGraph (Roots ⊕ Data) 3) : Decidable (Free F H) :=
  inferInstanceAs (Decidable (∀ A ∈ F, ¬ Realizes A H))

attribute [instance] freeDecidable

@[simp] theorem free_empty (H : RGraph (Roots ⊕ Data) 3) :
    Free (∅ : Finset (Packed Roots)) H := by
  simp [Free]

@[simp] theorem free_singleton (A : Packed Roots) (H : RGraph (Roots ⊕ Data) 3) :
    Free {A} H ↔ ¬ Realizes A H := by
  simp [Free]

@[simp] theorem free_insert (A : Packed Roots) (F : Finset (Packed Roots))
    (H : RGraph (Roots ⊕ Data) 3) :
    Free (insert A F) H ↔ ¬ Realizes A H ∧ Free F H := by
  simp [Free]

theorem free_union (F K : Finset (Packed Roots)) (H : RGraph (Roots ⊕ Data) 3) :
    Free (F ∪ K) H ↔ Free F H ∧ Free K H := by
  simp only [Free, Finset.forall_mem_union]

/-- Removing forbidden tests preserves avoidance. -/
theorem free_of_subset (F K : Finset (Packed Roots)) (H : RGraph (Roots ⊕ Data) 3)
    (hFK : F ⊆ K) (hfree : Free K H) : Free F H := by
  intro A hA
  exact hfree A (hFK hA)

/-- Root-fixing homomorphisms compose without any global injectivity
requirement or choice of a default data vertex. -/
theorem realizes_map_data (A : Packed Roots)
    (G : RGraph (Roots ⊕ Data) 3) (H : RGraph (Roots ⊕ Data') 3)
    (g : Data → Data') (hg : G.IsHom H (Sum.map id g))
    (h : Realizes A G) : Realizes A H := by
  obtain ⟨f, hf⟩ := h
  have hmap : Sum.map (id : Roots → Roots) g ∘ Sum.map id f =
      Sum.map id (g ∘ f) := by
    funext v
    cases v <;> rfl
  refine ⟨g ∘ f, ?_⟩
  rw [← hmap]
  exact hg.comp hf

/-- Avoidance pulls back along every root-fixing, data-sorted homomorphism. -/
theorem free_of_hom (F : Finset (Packed Roots))
    (G : RGraph (Roots ⊕ Data) 3) (H : RGraph (Roots ⊕ Data') 3)
    (g : Data → Data') (hg : G.IsHom H (Sum.map id g))
    (hfree : Free F H) : Free F G := by
  intro A hA hreal
  exact hfree A hA (realizes_map_data A G H g hg hreal)

theorem realizes_iff_of_homs (A : Packed Roots)
    (G : RGraph (Roots ⊕ Data) 3) (H : RGraph (Roots ⊕ Data') 3)
    (g : Data → Data') (h : Data' → Data)
    (hg : G.IsHom H (Sum.map id g)) (hh : H.IsHom G (Sum.map id h)) :
    Realizes A G ↔ Realizes A H :=
  ⟨realizes_map_data A G H g hg, realizes_map_data A H G h hh⟩

theorem free_iff_of_homs (F : Finset (Packed Roots))
    (G : RGraph (Roots ⊕ Data) 3) (H : RGraph (Roots ⊕ Data') 3)
    (g : Data → Data') (h : Data' → Data)
    (hg : G.IsHom H (Sum.map id g)) (hh : H.IsHom G (Sum.map id h)) :
    Free F G ↔ Free F H :=
  ⟨free_of_hom F H G h hh, free_of_hom F G H g hg⟩

theorem Realizes.mono (A : Packed Roots) {G H : RGraph (Roots ⊕ Data) 3}
    (hGH : G.edges ⊆ H.edges) (h : Realizes A G) : Realizes A H := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, fun e he => hGH (hf e he)⟩

/-- Edge deletion preserves the absence of any finite family of actual
rooted graph witnesses. -/
theorem free_of_subgraph (F : Finset (Packed Roots))
    (G H : RGraph (Roots ⊕ Data) 3) (hGH : G.edges ⊆ H.edges)
    (hfree : Free F H) : Free F G := by
  intro A hA hreal
  exact hfree A hA (Realizes.mono A hGH hreal)

section FinitePullback

variable [Fintype Roots] [Fintype Data']

theorem free_functionalPullback (F : Finset (Packed Roots))
    (G : RGraph (Roots ⊕ Data) 3) (g : Data' → Data)
    (hfree : Free F G) : Free F (G.functionalPullback (Sum.map id g)) :=
  free_of_hom F _ G g (G.functionalPullback_isHom (Sum.map id g)) hfree

end FinitePullback

variable [Fintype Roots]

/-- Restriction to a possibly empty set of data vertices retains all roots. -/
theorem free_dataSubtype (F : Finset (Packed Roots))
    (G : RGraph (Roots ⊕ Data) 3) (S : Finset Data) (hfree : Free F G) :
    Free F (G.functionalPullback (Sum.map id (fun a : ↥S => a.val))) :=
  free_functionalPullback F G (fun a : ↥S => a.val) hfree

def order (A : Packed Roots) : ℕ := Fintype.card Roots + A.1

theorem order_eq_vertex_card (A : Packed Roots) :
    order A = Fintype.card (Roots ⊕ Fin A.1) := by
  simp [order]

@[simp] theorem order_pack {n : ℕ} (A : RGraph (Roots ⊕ Fin n) 3) :
    order (pack A) = Fintype.card Roots + n := rfl

end TuranUniversality.StructuralThree.RootedGraphPatterns
