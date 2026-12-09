module

public import TuranUniversality.StructuralSuspension.Partition
public import TuranUniversality.StructuralSuspension.FrameRigidity

/-!
# Data roles forced by one actual edge and pinned roots

A homomorphism is injective on each source edge.  Once one vertex of an
edge occupies each target root label, every other vertex of that edge must
be data.  Applying this to two actual suspension presentations proves that
an old data vertex retains its role whenever the root vertices in one of
its incident edges have already been pinned.  Global injectivity and any
forbidden-family condition are unnecessary.
-/

@[expose] public section

namespace TuranUniversality.StructuralSuspension

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {s : ℕ}

/-- Actual edge injectivity excludes all occupied root labels for every
other vertex of that edge.  The root labeling may be permuted. -/
theorem edge_data_of_pinned_roots
    (G : RGraph V (s + 3)) (J : RGraph W 3)
    (c : V → Fin s ⊕ W) (hc : G.IsHom (J.suspension s) c)
    {e : Finset V} (he : e ∈ G.edges)
    (p : Fin s → V) (ρ : Equiv.Perm (Fin s))
    (hp : ∀ i, p i ∈ e) (hroot : ∀ i, c (p i) = Sum.inl (ρ i))
    {v : V} (hv : v ∈ e) (hother : ∀ i, v ≠ p i) :
    ∃ w : W, c v = Sum.inr w := by
  cases hcv : c v with
  | inr w => exact ⟨w, rfl⟩
  | inl i =>
    have hpi : c (p (ρ.symm i)) = Sum.inl i := by
      rw [hroot, Equiv.apply_symm_apply]
    exact (hother (ρ.symm i)
      (hc.injOn_edge he hv (hp (ρ.symm i)) (hcv.trans hpi.symm))).elim

namespace Partition

variable {G : RGraph V (s + 3)} {θ φ : V → Role s}

/-- Every actual edge of a presented graph contains a representative of
each root role. -/
theorem root_exists_in_edge
    (hθ : G.IsHom ((projected G θ).suspension s) (collapse θ))
    {e : Finset V} (he : e ∈ G.edges) (i : Fin s) :
    ∃ v ∈ e, θ v = Sum.inl i := by
  obtain ⟨v, hv, hvi⟩ := Finset.mem_image.mp
    (RGraph.root_mem_suspension_edge (hθ e he) i)
  exact ⟨v, hv, (collapse_eq_inl θ v i).mp hvi⟩

/-- Explicit pinned root representatives force all remaining vertices of
an actual edge into the data role. -/
theorem data_role_of_edge_pinned_roots
    (hθ : G.IsHom ((projected G θ).suspension s) (collapse θ))
    {e : Finset V} (he : e ∈ G.edges)
    (p : Fin s → V) (ρ : Equiv.Perm (Fin s))
    (hp : ∀ i, p i ∈ e) (hroot : ∀ i, θ (p i) = Sum.inl (ρ i))
    {v : V} (hv : v ∈ e) (hother : ∀ i, v ≠ p i) :
    θ v = Sum.inr () := by
  obtain ⟨w, hw⟩ := edge_data_of_pinned_roots G (projected G θ) (collapse θ) hθ he
    p ρ hp (fun i => (collapse_eq_inl θ (p i) (ρ i)).mpr (hroot i)) hv hother
  exact ((collapse_eq_inr θ v w).mp hw).1

/-- When all old root vertices of one edge retain their root roles under
a second presentation, every old data vertex of that edge stays data.
Representatives are obtained from the actual original edge. -/
theorem edge_data_role_preserved
    (hθ : G.IsHom ((projected G θ).suspension s) (collapse θ))
    (hφ : G.IsHom ((projected G φ).suspension s) (collapse φ))
    {e : Finset V} (he : e ∈ G.edges) (ρ : Equiv.Perm (Fin s))
    (hroot : ∀ u ∈ e, ∀ i : Fin s, θ u = Sum.inl i → φ u = Sum.inl (ρ i))
    {v : V} (hv : v ∈ e) (hdata : θ v = Sum.inr ()) :
    φ v = Sum.inr () := by
  cases hφv : φ v with
  | inr a => cases a; rfl
  | inl i =>
    obtain ⟨u, hu, hθu⟩ := root_exists_in_edge hθ he (ρ.symm i)
    have hφu : φ u = Sum.inl i := by
      simpa only [Equiv.apply_symm_apply] using hroot u hu (ρ.symm i) hθu
    have heq : v = u := hφ.injOn_edge he hv hu
      (((collapse_eq_inl φ v i).mpr hφv).trans
        ((collapse_eq_inl φ u i).mpr hφu).symm)
    have hcontra : (Sum.inr () : Role s) = Sum.inl (ρ.symm i) :=
      hdata.symm.trans ((congrArg θ heq).trans hθu)
    cases hcontra

/-- It suffices to pin roots in a finite support containing one actual
incident edge of the old data vertex. -/
theorem data_role_preserved_of_supported_edge
    (hθ : G.IsHom ((projected G θ).suspension s) (collapse θ))
    (hφ : G.IsHom ((projected G φ).suspension s) (collapse φ))
    (Y : Finset V) (ρ : Equiv.Perm (Fin s))
    (hroot : ∀ u ∈ Y, ∀ i : Fin s, θ u = Sum.inl i → φ u = Sum.inl (ρ i))
    {v : V} (hdata : θ v = Sum.inr ())
    (hincident : ∃ e ∈ G.edges, v ∈ e ∧ e ⊆ Y) :
    φ v = Sum.inr () := by
  obtain ⟨e, he, hv, heY⟩ := hincident
  exact edge_data_role_preserved hθ hφ he ρ
    (fun u hu i hi => hroot u (heY hu) i hi) hv hdata

end Partition
end TuranUniversality.StructuralSuspension
