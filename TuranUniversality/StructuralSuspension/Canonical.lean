module

public import TuranUniversality.StructuralSuspension.Partition
public import TuranUniversality.StructuralSuspension.FrameRigidity
public import TuranUniversality.Hypergraph.InducedDegree

@[expose] public section

/-! # The actual canonical suspension class and homomorphism closure

Pulling back a presentation pulls back its root labels. The inner map is
the original vertex map on the actual projected triples. Thus closure under
ordinary edge-preserving maps is proved for the actual projection, including
isolated vertices, rather than postulated for an abstract canonical class.
-/

namespace TuranUniversality.StructuralSuspension

universe u v
variable {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W] {s : ℕ}

namespace Partition

omit [DecidableEq V] in
/-- Projection to data vertices commutes with a vertex map and pulled-back
root labels, without injectivity assumptions on that map. -/
theorem dataOf_image (θ : W → Role s) (e : Finset V) (f : V → W) :
    dataOf θ (e.image f) = (dataOf (θ ∘ f) e).image f := by
  ext w
  constructor
  · intro hw
    obtain ⟨hwe, hθ⟩ := (mem_dataOf θ (e.image f) w).mp hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hwe
    exact Finset.mem_image.mpr ⟨v, (mem_dataOf (θ ∘ f) e v).mpr ⟨hv, hθ⟩, rfl⟩
  · intro hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hve, hθ⟩ := (mem_dataOf (θ ∘ f) e v).mp hv
    exact (mem_dataOf θ (e.image f) (f v)).mpr
      ⟨Finset.mem_image.mpr ⟨v, hve, rfl⟩, hθ⟩

/-- If every root label occurs, the collapse image has exactly the roots
and the actual data vertices. Cardinalities are treated separately. -/
theorem collapse_image_of_roots (θ : V → Role s) (e : Finset V)
    (hroots : ∀ i : Fin s, ∃ v ∈ e, θ v = .inl i) :
    e.image (collapse θ) = RGraph.suspendEdge s (dataOf θ e) := by
  ext a
  cases a with
  | inl i =>
    constructor
    · intro _
      exact RGraph.mem_suspendEdge_left s _ i
    · intro _
      obtain ⟨v, hv, hθ⟩ := hroots i
      exact Finset.mem_image.mpr ⟨v, hv, (collapse_eq_inl θ v i).mpr hθ⟩
  | inr v =>
    rw [RGraph.mem_suspendEdge_right]
    constructor
    · intro hv
      obtain ⟨a, ha, hav⟩ := Finset.mem_image.mp hv
      obtain ⟨hθ, rfl⟩ := (collapse_eq_inr θ a v).mp hav
      exact (mem_dataOf θ e a).mpr ⟨ha, hθ⟩
    · intro hv
      obtain ⟨hve, hθ⟩ := (mem_dataOf θ e v).mp hv
      exact Finset.mem_image.mpr
        ⟨v, hve, (collapse_eq_inr θ v v).mpr ⟨hθ, rfl⟩⟩

theorem dataOf_card_of_presentationHom (H : RGraph W (s + 3)) (θ : W → Role s)
    (hH : H.IsHom ((projected H θ).suspension s) (collapse θ))
    {e : Finset W} (he : e ∈ H.edges) : (dataOf θ e).card = 3 := by
  obtain ⟨d, hd, him⟩ := ((projected H θ).mem_suspension s _).mp (hH e he)
  rw [dataOf_eq_of_image_eq θ e d him.symm]
  exact (projected H θ).uniform d hd

/-- The original vertex map preserves actual projected data edges. -/
theorem projected_hom_comp_of_hom
    (G : RGraph V (s + 3)) (H : RGraph W (s + 3)) (θ : W → Role s)
    {f : V → W} (hf : G.IsHom H f)
    (hH : H.IsHom ((projected H θ).suspension s) (collapse θ)) :
    (projected G (θ ∘ f)).IsHom (projected H θ) f := by
  intro d hd
  obtain ⟨_, e, he, rfl⟩ := (mem_projected G (θ ∘ f) d).mp hd
  rw [← dataOf_image]
  exact (mem_projected H θ _).mpr
    ⟨dataOf_card_of_presentationHom H θ hH (hf e he), e.image f, hf e he, rfl⟩

/-- Pulled-back root labels give the required actual suspension map. -/
theorem hom_projected_comp_of_hom
    (G : RGraph V (s + 3)) (H : RGraph W (s + 3)) (θ : W → Role s)
    {f : V → W} (hf : G.IsHom H f)
    (hH : H.IsHom ((projected H θ).suspension s) (collapse θ)) :
    G.IsHom ((projected G (θ ∘ f)).suspension s) (collapse (θ ∘ f)) := by
  intro e he
  have hroots : ∀ i : Fin s, ∃ v ∈ e, (θ ∘ f) v = .inl i := by
    intro i
    obtain ⟨v, hv, hvi⟩ := Finset.mem_image.mp
      (RGraph.root_mem_suspension_edge ((hH.comp hf) e he) i)
    exact ⟨v, hv, (collapse_eq_inl θ (f v) i).mp hvi⟩
  have hcard : (dataOf (θ ∘ f) e).card = 3 := by
    calc
      (dataOf (θ ∘ f) e).card = ((dataOf (θ ∘ f) e).image f).card := by
        symm
        apply Finset.card_image_of_injOn
        intro a ha b hb hab
        exact hf.injOn_edge he ((mem_dataOf (θ ∘ f) e a).mp ha).1
          ((mem_dataOf (θ ∘ f) e b).mp hb).1 hab
      _ = (dataOf θ (e.image f)).card := by rw [dataOf_image]
      _ = 3 := dataOf_card_of_presentationHom H θ hH (hf e he)
  apply ((projected G (θ ∘ f)).mem_suspension s _).mpr
  exact ⟨dataOf (θ ∘ f) e, (mem_projected G (θ ∘ f) _).mpr
    ⟨hcard, e, he, rfl⟩, (collapse_image_of_roots (θ ∘ f) e hroots).symm⟩

/-- Canonical presentations pull back along arbitrary ordinary homomorphisms. -/
theorem Presents.precomp {F : Finset (FiniteGraph 3)}
    {G : RGraph V (s + 3)} {H : RGraph W (s + 3)} {θ : W → Role s}
    (hH : Presents F H θ) {f : V → W} (hf : G.IsHom H f) :
    Presents F G (θ ∘ f) :=
  ⟨hom_projected_comp_of_hom G H θ hf hH.hom,
    familyHomFree_of_hom F _ _ (projected_hom_comp_of_hom G H θ hf hH.hom) hH.free⟩

instance [Fintype V] (F : Finset (FiniteGraph 3)) (G : RGraph V (s + 3))
    (θ : V → Role s) : Decidable (Presents F G θ) :=
  decidable_of_iff
    (G.IsHom ((projected G θ).suspension s) (collapse θ) ∧ familyHomFree F (projected G θ))
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.hom, h.free⟩⟩

end Partition

/-- The finite graph admits an actual homomorphism-free suspension presentation. -/
def Canonical (F : Finset (FiniteGraph 3)) (G : RGraph V (s + 3)) : Prop :=
  ∃ θ : V → Partition.Role s, Partition.Presents F G θ

instance [Fintype V] (F : Finset (FiniteGraph 3)) (G : RGraph V (s + 3)) :
    Decidable (Canonical F G) :=
  inferInstanceAs (Decidable (∃ θ : V → Partition.Role s, Partition.Presents F G θ))

theorem Canonical.of_hom {F : Finset (FiniteGraph 3)}
    {G : RGraph V (s + 3)} {H : RGraph W (s + 3)}
    (hH : Canonical F H) {f : V → W} (hf : G.IsHom H f) : Canonical F G := by
  obtain ⟨θ, hθ⟩ := hH
  exact ⟨θ ∘ f, hθ.precomp hf⟩

theorem Canonical.of_embedding {F : Finset (FiniteGraph 3)}
    {G : RGraph V (s + 3)} {H : RGraph W (s + 3)}
    (hH : Canonical F H) {f : V → W} (hf : G.IsEmbedding H f) : Canonical F G :=
  hH.of_hom hf.2

theorem Canonical.edgeless (F : Finset (FiniteGraph 3))
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty) (G : RGraph V (s + 3))
    (hG : G.edges = ∅) : Canonical F G := by
  let θ : V → Partition.Role s := fun _ => .inr ()
  refine ⟨θ, ?_, ?_⟩
  · intro e he
    rw [hG] at he
    exact (Finset.notMem_empty _ he).elim
  · intro A hA ⟨f, hf⟩
    obtain ⟨e, he⟩ := hedges A hA
    have hi := hf e he
    simp only [Partition.projected, hG, Finset.image_empty, Finset.filter_empty,
      Finset.notMem_empty] at hi

theorem Canonical.pullback [Fintype V] {F : Finset (FiniteGraph 3)}
    {H : RGraph W (s + 3)} (hH : Canonical F H) (f : V ↪ W) :
    Canonical F (H.pullback f) := hH.of_hom (H.pullback_isHom f)

theorem Canonical.inverseImage [Fintype V] {F : Finset (FiniteGraph 3)}
    {H : RGraph W (s + 3)} (hH : Canonical F H) (f : V → W) :
    Canonical F (H.inverseImage f) := hH.of_hom (H.inverseImage_projection f)

theorem Canonical.induced [Fintype V] {F : Finset (FiniteGraph 3)}
    {G : RGraph V (s + 3)} (hG : Canonical F G) (T : Finset V) :
    Canonical F (G.induced T) := hG.of_embedding (G.induced_isEmbedding T)

theorem Canonical.blowup [Fintype V] {F : Finset (FiniteGraph 3)}
    {G : RGraph V (s + 3)} (hG : Canonical F G) (sizes : V → ℕ) :
    Canonical F (G.blowup sizes) := by
  apply hG.of_hom
  exact G.blowup_projection sizes

theorem canonical_classMonotone (F : Finset (FiniteGraph 3)) (s : ℕ) :
    FiniteGraph.ClassMonotone (fun G : FiniteGraph (s + 3) => Canonical F G.2) := by
  rintro A G ⟨f, hf⟩ hG
  exact hG.of_embedding hf

end TuranUniversality.StructuralSuspension
