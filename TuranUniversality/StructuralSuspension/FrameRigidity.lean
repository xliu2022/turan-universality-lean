module

public import TuranUniversality.StructuralSuspension.ExactTransversal
public import TuranUniversality.Uniformity.Suspension

/-!
# Rigidity of suspension roots and the common four-data-vertex frame

This file uses the existing `RGraph.suspension`.  If a target root has no
source-root preimage under a suspension homomorphism, its fibre in the source
data vertices is an exact transversal of the source three-graph.  Excluding
such transversals gives a permutation of all roots.  Injectivity on each
edge then forces every nonisolated data vertex to remain data.

No global injectivity of the source homomorphism is assumed.  The special
frame based on `clique (Fin 4) 3` does cover every pair, so its homomorphisms
are additionally ordinary embeddings.
-/

@[expose] public section

namespace TuranUniversality.RGraph

universe u v
variable {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W]
  {J : RGraph V 3} {K : RGraph W 3} {s : ℕ}
  {f : Fin s ⊕ V → Fin s ⊕ W}

/-- Every root of the target is contained in every suspended edge. -/
theorem root_mem_suspension_edge {e : Finset (Fin s ⊕ W)}
    (he : e ∈ (K.suspension s).edges) (i : Fin s) : Sum.inl i ∈ e := by
  obtain ⟨d, _, rfl⟩ := (K.mem_suspension s e).mp he
  exact mem_suspendEdge_left s d i

/-- Each target root has a source-root preimage.  Otherwise its data fibre
would be an actual exact transversal of the source graph. -/
theorem suspension_hom_root_preimage (hJ : J.NoExactTransversal)
    (hf : (J.suspension s).IsHom (K.suspension s) f) (i : Fin s) :
    ∃ j : Fin s, f (Sum.inl j) = Sum.inl i := by
  classical
  by_contra hroot
  apply hJ
  refine ⟨{v : V | f (Sum.inr v) = Sum.inl i}, ?_⟩
  intro e he
  have hs : suspendEdge s e ∈ (J.suspension s).edges :=
    (J.mem_suspension s _).mpr ⟨e, he, rfl⟩
  obtain ⟨a, ha, hai⟩ := Finset.mem_image.mp
    (root_mem_suspension_edge (hf _ hs) i)
  cases a with
  | inl j => exact (hroot ⟨j, hai⟩).elim
  | inr v =>
    refine ⟨v, ⟨(mem_suspendEdge_right s e v).mp ha, hai⟩, ?_⟩
    intro w hw
    exact Sum.inr.inj (hf.injOn_edge hs
      ((mem_suspendEdge_right s e w).mpr hw.1) ha (hw.2.trans hai.symm))

/-- All suspension roots are permuted, including when there are no roots. -/
theorem suspension_hom_root_permutation (hJ : J.NoExactTransversal)
    (hf : (J.suspension s).IsHom (K.suspension s) f) :
    ∃ σ : Equiv.Perm (Fin s), ∀ i, f (Sum.inl i) = Sum.inl (σ i) := by
  classical
  choose pre hpre using suspension_hom_root_preimage hJ hf
  have hpre_inj : Function.Injective pre := by
    intro i j hij
    apply Sum.inl.inj
    exact (hpre i).symm.trans
      ((congrArg (fun k => f (Sum.inl k)) hij).trans (hpre j))
  let e : Equiv.Perm (Fin s) :=
    Equiv.ofBijective pre ⟨hpre_inj, Finite.surjective_of_injective hpre_inj⟩
  refine ⟨e.symm, ?_⟩
  intro i
  have hi : pre (e.symm i) = i := e.apply_symm_apply i
  simpa only [hi] using hpre (e.symm i)

/-- A nonisolated source data vertex cannot map to a target root. -/
theorem suspension_hom_data_of_incident (hJ : J.NoExactTransversal)
    (hf : (J.suspension s).IsHom (K.suspension s) f)
    (v : V) (hv : ∃ e ∈ J.edges, v ∈ e) :
    ∃ w : W, f (Sum.inr v) = Sum.inr w := by
  obtain ⟨σ, hσ⟩ := suspension_hom_root_permutation hJ hf
  cases hfv : f (Sum.inr v) with
  | inr w => exact ⟨w, rfl⟩
  | inl i =>
    obtain ⟨e, he, hve⟩ := hv
    have hs : suspendEdge s e ∈ (J.suspension s).edges :=
      (J.mem_suspension s _).mpr ⟨e, he, rfl⟩
    have him : f (Sum.inl (σ.symm i)) = Sum.inl i := by
      rw [hσ, Equiv.apply_symm_apply]
    have heq := hf.injOn_edge hs
      ((mem_suspendEdge_right s e v).mpr hve)
      (mem_suspendEdge_left s e (σ.symm i)) (hfv.trans him.symm)
    cases heq

/-- Root rigidity with the precise qualification needed for source data:
only vertices lying in an actual source edge are forced into the data part. -/
theorem suspension_hom_rigid (hJ : J.NoExactTransversal)
    (hf : (J.suspension s).IsHom (K.suspension s) f) :
    ∃ σ : Equiv.Perm (Fin s),
      (∀ i, f (Sum.inl i) = Sum.inl (σ i)) ∧
      ∀ v, (∃ e ∈ J.edges, v ∈ e) → ∃ w, f (Sum.inr v) = Sum.inr w := by
  obtain ⟨σ, hσ⟩ := suspension_hom_root_permutation hJ hf
  exact ⟨σ, hσ, suspension_hom_data_of_incident hJ hf⟩

/-- If every source vertex is incident with an edge, its full data map can
be chosen alongside the root permutation. -/
theorem suspension_hom_rigid_of_noIsolates (hJ : J.NoExactTransversal)
    (hincident : ∀ v, ∃ e ∈ J.edges, v ∈ e)
    (hf : (J.suspension s).IsHom (K.suspension s) f) :
    ∃ σ : Equiv.Perm (Fin s), ∃ g : V → W,
      (∀ i, f (Sum.inl i) = Sum.inl (σ i)) ∧
      ∀ v, f (Sum.inr v) = Sum.inr (g v) := by
  classical
  obtain ⟨σ, hσ⟩ := suspension_hom_root_permutation hJ hf
  choose g hg using fun v => suspension_hom_data_of_incident hJ hf v (hincident v)
  exact ⟨σ, g, hσ, hg⟩

/-- Once root and data coordinates are preserved, the data map preserves
the actual inner edges. -/
theorem suspension_hom_data_hom
    (hf : (J.suspension s).IsHom (K.suspension s) f)
    {σ : Fin s → Fin s} {g : V → W}
    (hroot : ∀ i, f (Sum.inl i) = Sum.inl (σ i))
    (hdata : ∀ v, f (Sum.inr v) = Sum.inr (g v)) : J.IsHom K g := by
  intro e he
  have hs : suspendEdge s e ∈ (J.suspension s).edges :=
    (J.mem_suspension s _).mpr ⟨e, he, rfl⟩
  obtain ⟨d, hd, hde⟩ := (K.mem_suspension s _).mp (hf _ hs)
  have himage : e.image g = d := by
    ext w
    constructor
    · rintro hw
      obtain ⟨v, hv, hgv⟩ := Finset.mem_image.mp hw
      have hmem : Sum.inr w ∈ (suspendEdge s e).image f :=
        Finset.mem_image.mpr ⟨Sum.inr v, (mem_suspendEdge_right s e v).mpr hv,
          (hdata v).trans (congrArg Sum.inr hgv)⟩
      rw [← hde] at hmem
      exact (mem_suspendEdge_right s d w).mp hmem
    · intro hw
      have hmem : Sum.inr w ∈ (suspendEdge s e).image f := by
        rw [← hde]
        exact (mem_suspendEdge_right s d w).mpr hw
      obtain ⟨a, ha, haf⟩ := Finset.mem_image.mp hmem
      cases a with
      | inl i =>
        have hcontra := (hroot i).symm.trans haf
        cases hcontra
      | inr v =>
        exact Finset.mem_image.mpr ⟨v, (mem_suspendEdge_right s e v).mp ha,
          Sum.inr.inj ((hdata v).symm.trans haf)⟩
  rw [himage]
  exact hd

/-- With no isolated source data, the entire homomorphism factors as a
root permutation and a homomorphism of the original three-graphs. -/
theorem suspension_hom_factorization (hJ : J.NoExactTransversal)
    (hincident : ∀ v, ∃ e ∈ J.edges, v ∈ e)
    (hf : (J.suspension s).IsHom (K.suspension s) f) :
    ∃ σ : Equiv.Perm (Fin s), ∃ g : V → W,
      f = Sum.map σ g ∧ J.IsHom K g := by
  obtain ⟨σ, g, hσ, hg⟩ := suspension_hom_rigid_of_noIsolates hJ hincident hf
  refine ⟨σ, g, ?_, suspension_hom_data_hom hf hσ hg⟩
  funext a
  cases a with
  | inl i => exact hσ i
  | inr v => exact hg v

/-- Pair coverage is preserved by suspension when the data graph has an
edge and no isolated vertices. -/
theorem suspension_coversPairs (hcover : J.CoversPairs)
    (hne : J.edges.Nonempty) (hincident : ∀ v, ∃ e ∈ J.edges, v ∈ e) (s : ℕ) :
    (J.suspension s).CoversPairs := by
  intro a b hab
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      obtain ⟨e, he⟩ := hne
      exact ⟨suspendEdge s e, (J.mem_suspension s _).mpr ⟨e, he, rfl⟩,
        mem_suspendEdge_left s e i, mem_suspendEdge_left s e j⟩
    | inr v =>
      obtain ⟨e, he, hv⟩ := hincident v
      exact ⟨suspendEdge s e, (J.mem_suspension s _).mpr ⟨e, he, rfl⟩,
        mem_suspendEdge_left s e i, (mem_suspendEdge_right s e v).mpr hv⟩
  | inr u =>
    cases b with
    | inl j =>
      obtain ⟨e, he, hu⟩ := hincident u
      exact ⟨suspendEdge s e, (J.mem_suspension s _).mpr ⟨e, he, rfl⟩,
        (mem_suspendEdge_right s e u).mpr hu, mem_suspendEdge_left s e j⟩
    | inr v =>
      obtain ⟨e, he, hu, hv⟩ := hcover u v (fun huv => hab (congrArg Sum.inr huv))
      exact ⟨suspendEdge s e, (J.mem_suspension s _).mpr ⟨e, he, rfl⟩,
        (mem_suspendEdge_right s e u).mpr hu, (mem_suspendEdge_right s e v).mpr hv⟩

/-- The actual common frame used by structural suspension covers every pair. -/
theorem clique_four_suspension_coversPairs (s : ℕ) :
    ((clique (Fin 4) 3).suspension s).CoversPairs := by
  apply suspension_coversPairs
  · exact clique_coversPairs (by omega) (by simp)
  · exact clique_four_noExactTransversal.edges_nonempty
  · exact clique_four_incident

/-- Homomorphisms of the common frame into any uniform host are injective. -/
theorem clique_four_suspension_hom_injective {L : RGraph W (s + 3)}
    {g : Fin s ⊕ Fin 4 → W}
    (hg : ((clique (Fin 4) 3).suspension s).IsHom L g) :
    Function.Injective g :=
  (clique_four_suspension_coversPairs s).hom_injective hg

/-- In a suspension target, the four-data-vertex frame has a root
permutation and an injective data map. -/
theorem clique_four_suspension_hom_rigid
    {f : Fin s ⊕ Fin 4 → Fin s ⊕ W}
    (hf : ((clique (Fin 4) 3).suspension s).IsHom (K.suspension s) f) :
    ∃ σ : Equiv.Perm (Fin s), ∃ g : Fin 4 → W,
      (∀ i, f (Sum.inl i) = Sum.inl (σ i)) ∧
      (∀ v, f (Sum.inr v) = Sum.inr (g v)) ∧ Function.Injective g := by
  obtain ⟨σ, g, hσ, hg⟩ := suspension_hom_rigid_of_noIsolates
    clique_four_noExactTransversal clique_four_incident hf
  refine ⟨σ, g, hσ, hg, ?_⟩
  intro a b hab
  apply Sum.inr.inj
  apply clique_four_suspension_hom_injective hf
  rw [hg, hg, hab]

/-- The complete frame factorization includes an actual embedded inner
four-clique, not merely four vertices assigned to the data role. -/
theorem clique_four_suspension_hom_factorization
    {f : Fin s ⊕ Fin 4 → Fin s ⊕ W}
    (hf : ((clique (Fin 4) 3).suspension s).IsHom (K.suspension s) f) :
    ∃ σ : Equiv.Perm (Fin s), ∃ g : Fin 4 → W,
      f = Sum.map σ g ∧ (clique (Fin 4) 3).IsEmbedding K g := by
  obtain ⟨σ, g, hfg, hg⟩ := suspension_hom_factorization
    clique_four_noExactTransversal clique_four_incident hf
  refine ⟨σ, g, hfg, ?_, hg⟩
  exact (clique_coversPairs (V := Fin 4) (by omega : 2 ≤ 3) (by simp)).hom_injective hg

end TuranUniversality.RGraph
