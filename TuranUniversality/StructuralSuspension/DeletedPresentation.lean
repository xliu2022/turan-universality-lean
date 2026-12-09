module

public import TuranUniversality.StructuralSuspension.Canonical
public import TuranUniversality.StructuralSuspension.CommonFrame
public import TuranUniversality.Hypergraph.VertexDeletion

@[expose] public section

/-! # Presentations and common frames across an actual vertex deletion

The induced graph lives on the retained subtype; the kept-edge graph lives
on the original carrier and makes removed vertices isolated. A retraction
extends a presentation while preserving every retained label. Common frames
and their single-coordinate replacements then transport along subtype
inclusion, with the deleted vertex included in the avoided set.
-/

namespace TuranUniversality.StructuralSuspension.Partition

variable {V : Type*} [DecidableEq V] [Fintype V] {s : ℕ}

def retainedRetraction (D : Finset V) (a : D) (v : V) : D :=
  if hv : v ∈ D then ⟨v, hv⟩ else a

omit [Fintype V] in
@[simp] theorem retainedRetraction_val (D : Finset V) (a x : D) :
    retainedRetraction D a x.val = x := by
  simp [retainedRetraction, x.property]

theorem retainedRetraction_isHom (H : RGraph V (s + 3)) (D : Finset V) (a : D) :
    (H.keepVertices D).IsHom (H.induced D) (retainedRetraction D a) := by
  intro e he
  obtain ⟨heH, heD⟩ := (H.mem_keepVertices D e).mp he
  have him : (e.image (retainedRetraction D a)).map
      (Function.Embedding.subtype (· ∈ D)) = e := by
    rw [Finset.map_eq_image, Finset.image_image]
    calc
      _ = e.image id := Finset.image_congr (fun v hv => by
        simp [Function.comp_apply, retainedRetraction, heD hv])
      _ = e := Finset.image_id
  apply (H.mem_pullback (Function.Embedding.subtype (· ∈ D)) _).mpr
  refine ⟨?_, ?_⟩
  · have hc := congrArg Finset.card him
    rw [Finset.card_map, H.uniform e heH] at hc
    exact hc
  · rw [him]
    exact heH

/-- Extend the actual induced presentation without changing any retained
root or data label. Removed vertices receive the label of a retained point. -/
theorem exists_retained_presentation_extension
    (F : Finset (FiniteGraph 3)) (H : RGraph V (s + 3)) (D : Finset V)
    (hD : D.Nonempty) (θD : D → Role s) (hθD : Presents F (H.induced D) θD) :
    ∃ θ : V → Role s, Presents F (H.keepVertices D) θ ∧
      ∀ x : D, θ x.val = θD x := by
  obtain ⟨a, ha⟩ := hD
  refine ⟨θD ∘ retainedRetraction D ⟨a, ha⟩,
    hθD.precomp (retainedRetraction_isHom H D ⟨a, ha⟩), ?_⟩
  intro x
  simp only [Function.comp_apply, retainedRetraction_val]

/-- The natural subtype inclusion embeds the actual induced graph into
the graph on the old carrier with all deleted vertices made isolated. -/
theorem induced_keepVertices_embedding (H : RGraph V (s + 3)) (D : Finset V) :
    (H.induced D).IsEmbedding (H.keepVertices D) Subtype.val := by
  refine ⟨Subtype.val_injective, ?_⟩
  intro e he
  apply (H.mem_keepVertices D _).mpr
  refine ⟨(H.induced_isEmbedding D).2 e he, ?_⟩
  intro x hx
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
  exact a.property

/-- Restrict a specified ambient set to the retained subtype. -/
def retainedSet (D S : Finset V) : Finset D :=
  Finset.univ.filter (fun x => x.val ∈ S)

omit [Fintype V] in
@[simp] theorem mem_retainedSet (D S : Finset V) (x : D) :
    x ∈ retainedSet D S ↔ x.val ∈ S := by simp [retainedSet]

omit [Fintype V] in
theorem retainedSet_card_le (D S : Finset V) : (retainedSet D S).card ≤ S.card := by
  calc
    (retainedSet D S).card = ((retainedSet D S).image Subtype.val).card :=
      (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ S.card := Finset.card_le_card (by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      exact (mem_retainedSet D S a).mp ha)

omit [Fintype V] in
theorem retainedSet_image (D S : Finset V) (hS : S ⊆ D) :
    (retainedSet D S).image Subtype.val = S := by
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact (mem_retainedSet D S a).mp ha
  · intro hx
    exact Finset.mem_image.mpr ⟨⟨x, hS hx⟩,
      (mem_retainedSet D S _).mpr hx, rfl⟩

omit [Fintype V] in
theorem retainedSet_card (D S : Finset V) (hS : S ⊆ D) :
    (retainedSet D S).card = S.card := by
  calc
    (retainedSet D S).card = ((retainedSet D S).image Subtype.val).card :=
      (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ = S.card := congrArg Finset.card (retainedSet_image D S hS)

/-- Transport the same common frame from the deleted-vertex subtype.
All retained labels agree, and the ambient frame avoids both the specified
set and the deleted vertex. -/
theorem commonFrame_of_induced_erase
    (H : RGraph V (s + 3)) (v : V)
    (θD : ↥(Finset.univ.erase v : Finset V) → Role s) (θ : V → Role s)
    (hag : ∀ x : ↥(Finset.univ.erase v : Finset V), θ x.val = θD x)
    (S : Finset V) (hvS : v ∉ S)
    (f : FrameVertex s → ↥(Finset.univ.erase v : Finset V))
    (hf : IsCommonFrame (H.induced (Finset.univ.erase v)) θD
      (retainedSet (Finset.univ.erase v) S) (retainedSet (Finset.univ.erase v) S) f) :
    IsCommonFrame (H.keepVertices (Finset.univ.erase v)) θ S (insert v S)
      (Subtype.val ∘ f) := by
  obtain ⟨hemb, hav, σ, hroot, hdata, hrep⟩ := hf
  have hinc := induced_keepVertices_embedding H (Finset.univ.erase v)
  refine ⟨hinc.comp hemb, ?_, σ, ?_, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with heq | haS
    · exact (Finset.mem_erase.mp (f a).property).1 heq
    · exact hav a ((mem_retainedSet _ S (f a)).mpr haS)
  · intro i
    exact (hag (f (.inl i))).trans (hroot i)
  · intro i
    exact (hag (f (.inr i))).trans (hdata i)
  · intro y hy i hi
    have hyv : y ≠ v := fun h => hvS (h ▸ hy)
    let yD : ↥(Finset.univ.erase v : Finset V) :=
      ⟨y, Finset.mem_erase.mpr ⟨hyv, Finset.mem_univ _⟩⟩
    have hyD : yD ∈ retainedSet (Finset.univ.erase v) S :=
      (mem_retainedSet _ S yD).mpr hy
    have hrole : θD yD = .inl i := (hag yD).symm.trans hi
    have hh := hinc.comp (hrep yD hyD i hrole)
    have heq : Subtype.val ∘ Function.update f (.inl (σ.symm i)) yD =
        Function.update (Subtype.val ∘ f) (.inl (σ.symm i)) y := by
      funext a
      by_cases ha : a = .inl (σ.symm i)
      · subst a
        simp only [Function.comp_apply, Function.update_self]
        rfl
      · simp only [Function.comp_apply, Function.update_of_ne ha]
    rwa [heq] at hh

/-- An actual incident edge in the induced subtype gives an actual
incident edge in the kept graph on the original carrier. -/
theorem incident_keepVertices_of_induced
    (H : RGraph V (s + 3)) (D : Finset V)
    (hincident : ∀ x : D, ∃ e ∈ (H.induced D).edges, x ∈ e)
    {x : V} (hx : x ∈ D) : ∃ e ∈ (H.keepVertices D).edges, x ∈ e := by
  obtain ⟨e, he, hxe⟩ := hincident ⟨x, hx⟩
  exact ⟨e.image Subtype.val, (induced_keepVertices_embedding H D).2 e he,
    Finset.mem_image.mpr ⟨⟨x, hx⟩, hxe, rfl⟩⟩

theorem incident_keepVertices_erase
    (H : RGraph V (s + 3)) (v : V)
    (hincident : ∀ x : ↥(Finset.univ.erase v : Finset V),
      ∃ e ∈ (H.induced (Finset.univ.erase v)).edges, x ∈ e)
    {x : V} (hx : x ≠ v) :
    ∃ e ∈ (H.keepVertices (Finset.univ.erase v)).edges, x ∈ e :=
  incident_keepVertices_of_induced H _ hincident
    (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩)

end TuranUniversality.StructuralSuspension.Partition
