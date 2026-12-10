module

public import TuranUniversality.StructuralThree.OrdinaryPhaseTests
public import TuranUniversality.Density.WeightedHom

@[expose] public section

/-! # Ordinary tests with a common phase anchor and one payload slot per vertex

Each inner vertex receives a whole copy of the three-slot phase test.  All
copies share the roots, the phase port and the neutral slot.  Only their
payload slots differ.  Thus isolated inner vertices are constrained just
as explicitly as vertices lying in an inner edge.
-/

namespace TuranUniversality.StructuralThree.SharedPayloadTest

universe u v w
variable {Roots : Type u} {U : Type v} {V : Type w}
  [DecidableEq Roots] [Fintype U] [DecidableEq U] [DecidableEq V]

abbrev Vertex (Roots : Type u) (U : Type v) := (Roots ⊕ Fin 3) ⊕ U

def copy (a : U) : Roots ⊕ Fin 3 → Vertex Roots U
  | .inl r => .inl (.inl r)
  | .inr i => if i = 0 then .inr a else .inl (.inr i)

omit [DecidableEq Roots] [Fintype U] [DecidableEq U] in
theorem copy_injective (a : U) : Function.Injective (copy (Roots := Roots) a) := by
  intro x y h
  cases x with
  | inl r =>
    cases y with
    | inl s => simpa [copy] using h
    | inr j => fin_cases j <;> simp [copy] at h
  | inr i =>
    cases y with
    | inl s => fin_cases i <;> simp [copy] at h
    | inr j => fin_cases i <;> fin_cases j <;> simp_all [copy]

def graph (T : RGraph (Roots ⊕ Fin 3) 3) (K : RGraph U 3) :
    RGraph (Vertex Roots U) 3 where
  edges := T.edges.image (fun e => e.image Sum.inl) ∪
    (Finset.univ.biUnion fun a : U => T.edges.image (fun e => e.image (copy a))) ∪
      K.edges.image (fun e => e.image Sum.inr)
  uniform e he := by
    rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_union.mp he with he | he
      · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
        rw [Finset.card_image_of_injective _ Sum.inl_injective]
        exact T.uniform d hd
      · obtain ⟨a,_,he⟩ := Finset.mem_biUnion.mp he
        obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
        rw [Finset.card_image_of_injective _ (copy_injective a)]
        exact T.uniform d hd
    · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
      rw [Finset.card_image_of_injective _ Sum.inr_injective]
      exact K.uniform d hd

theorem base_hom (T : RGraph (Roots ⊕ Fin 3) 3) (K : RGraph U 3) :
    T.IsHom (graph T K) Sum.inl := by
  intro e he
  exact Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨e,he,rfl⟩))

theorem copy_hom (T : RGraph (Roots ⊕ Fin 3) 3) (K : RGraph U 3) (a : U) :
    T.IsHom (graph T K) (copy a) := by
  intro e he
  exact Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,Finset.mem_image.mpr ⟨e,he,rfl⟩⟩))

theorem inner_hom (T : RGraph (Roots ⊕ Fin 3) 3) (K : RGraph U 3) :
    K.IsHom (graph T K) Sum.inr := by
  intro e he
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)

theorem isHom_iff (T : RGraph (Roots ⊕ Fin 3) 3) (K : RGraph U 3)
    (H : RGraph V 3) (f : Vertex Roots U → V) :
    (graph T K).IsHom H f ↔ T.IsHom H (f ∘ Sum.inl) ∧
      (∀ a, T.IsHom H (f ∘ copy a)) ∧ K.IsHom H (f ∘ Sum.inr) := by
  constructor
  · intro hf
    exact ⟨hf.comp (base_hom T K),fun a => hf.comp (copy_hom T K a),
      hf.comp (inner_hom T K)⟩
  · rintro ⟨hbase,hcopy,hinner⟩ e he
    rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_union.mp he with he | he
      · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
        simpa only [Finset.image_image] using hbase d hd
      · obtain ⟨a,_,he⟩ := Finset.mem_biUnion.mp he
        obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
        simpa only [Finset.image_image] using hcopy a d hd
    · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
      simpa only [Finset.image_image] using hinner d hd

end TuranUniversality.StructuralThree.SharedPayloadTest
