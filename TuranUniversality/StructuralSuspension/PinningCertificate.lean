module

public import TuranUniversality.StructuralSuspension.RootPinning
public import TuranUniversality.StructuralSuspension.DataPinning
public import TuranUniversality.StructuralSuspension.RoleRelabel

@[expose] public section

/-! # Local certificates pin all old witness roles

The certificate graph need retain only the common frame, its prescribed
root replacements, and one actual incident edge per old data witness.
An arbitrary homomorphism of that graph into a suspension must preserve
all witness roles, up to one permutation of the roots. The certificate
graph is not assumed to have a canonical presentation.
-/

namespace TuranUniversality.StructuralSuspension.Partition

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {s : ℕ}

/-- Actual frames and incident edges inside `Q` pin old root and data
roles under any homomorphism of `Q` into any suspension. -/
theorem roles_pinned_by_certificate
    (G Q : RGraph V (s + 3)) (θ : V → Role s)
    (hθ : G.IsHom ((projected G θ).suspension s) (collapse θ))
    (X Y : Finset V) (f : FrameVertex s → V) (σ : Equiv.Perm (Fin s))
    (hbase : (frame s).IsHom Q f)
    (hrep : ∀ y ∈ Y, ∀ i : Fin s, θ y = .inl i →
      (frame s).IsHom Q (Function.update f (.inl (σ.symm i)) y))
    (hincident : ∀ x ∈ X, θ x = .inr () →
      ∃ e ∈ G.edges, e ∈ Q.edges ∧ x ∈ e ∧ e ⊆ Y)
    (J : RGraph W 3) (c : V → Fin s ⊕ W) (hc : Q.IsHom (J.suspension s) c) :
    ∃ ρ : Equiv.Perm (Fin s),
      (∀ y ∈ Y, ∀ i : Fin s, θ y = .inl i → c y = .inl (ρ i)) ∧
      ∀ x ∈ X, θ x = .inr () → ∃ w : W, c x = .inr w := by
  classical
  obtain ⟨τ, hτ⟩ := RGraph.suspension_hom_root_permutation
    RGraph.clique_four_noExactTransversal (hc.comp hbase)
  let ρ : Equiv.Perm (Fin s) := σ.symm.trans τ
  have hroots : ∀ y ∈ Y, ∀ i : Fin s, θ y = .inl i → c y = .inl (ρ i) := by
    intro y hy i hi
    exact root_replacement_pinned Q J c hc f τ hτ (σ.symm i) y (hrep y hy i hi)
  refine ⟨ρ, hroots, ?_⟩
  intro x hx hdata
  obtain ⟨e, heG, heQ, hxe, heY⟩ := hincident x hx hdata
  choose p hp hrole using (fun i : Fin s => root_exists_in_edge hθ heG i)
  apply edge_data_of_pinned_roots Q J c hc heQ p ρ hp
    (fun i => hroots (p i) (heY (hp i)) i (hrole i)) hxe
  intro i heq
  have hbad : (Sum.inr () : Role s) = .inl i :=
    hdata.symm.trans ((congrArg θ heq).trans (hrole i))
  cases hbad

/-- A second actual presentation of the small certificate graph agrees
on every old witness vertex after one simultaneous root permutation. -/
theorem roles_agree_on_certificate
    (G Q : RGraph V (s + 3)) (θ : V → Role s)
    (hθ : G.IsHom ((projected G θ).suspension s) (collapse θ))
    (X Y : Finset V) (hXY : X ⊆ Y)
    (f : FrameVertex s → V) (σ : Equiv.Perm (Fin s))
    (hbase : (frame s).IsHom Q f)
    (hrep : ∀ y ∈ Y, ∀ i : Fin s, θ y = .inl i →
      (frame s).IsHom Q (Function.update f (.inl (σ.symm i)) y))
    (hincident : ∀ x ∈ X, θ x = .inr () →
      ∃ e ∈ G.edges, e ∈ Q.edges ∧ x ∈ e ∧ e ⊆ Y)
    (φ : V → Role s)
    (hφ : Q.IsHom ((projected Q φ).suspension s) (collapse φ)) :
    ∃ ρ : Equiv.Perm (Fin s), ∀ x ∈ X, φ x = permuteRole ρ (θ x) := by
  obtain ⟨ρ, hroots, hdata⟩ := roles_pinned_by_certificate
    G Q θ hθ X Y f σ hbase hrep hincident (projected Q φ) (collapse φ) hφ
  refine ⟨ρ, ?_⟩
  intro x hx
  cases hθx : θ x with
  | inl i =>
    exact (collapse_eq_inl φ x (ρ i)).mp (hroots x (hXY hx) i hθx)
  | inr u =>
    cases u
    obtain ⟨w, hw⟩ := hdata x hx hθx
    exact ((collapse_eq_inr φ x w).mp hw).1

/-- Normalize the second presentation by the one pinned permutation. The
result remains a presentation and agrees literally on all witness vertices. -/
theorem exists_normalized_presentation_on_certificate
    (F : Finset (FiniteGraph 3)) (G Q : RGraph V (s + 3)) (θ : V → Role s)
    (hθ : G.IsHom ((projected G θ).suspension s) (collapse θ))
    (X Y : Finset V) (hXY : X ⊆ Y)
    (f : FrameVertex s → V) (σ : Equiv.Perm (Fin s))
    (hbase : (frame s).IsHom Q f)
    (hrep : ∀ y ∈ Y, ∀ i : Fin s, θ y = .inl i →
      (frame s).IsHom Q (Function.update f (.inl (σ.symm i)) y))
    (hincident : ∀ x ∈ X, θ x = .inr () →
      ∃ e ∈ G.edges, e ∈ Q.edges ∧ x ∈ e ∧ e ⊆ Y)
    (φ : V → Role s) (hφ : Presents F Q φ) :
    ∃ ψ : V → Role s, Presents F Q ψ ∧ ∀ x ∈ X, ψ x = θ x := by
  obtain ⟨ρ, hρ⟩ := roles_agree_on_certificate
    G Q θ hθ X Y hXY f σ hbase hrep hincident φ hφ.hom
  refine ⟨permuteRole ρ.symm ∘ φ, hφ.permute ρ.symm, ?_⟩
  intro x hx
  simp only [Function.comp_apply, hρ x hx, permuteRole_symm_apply]

end TuranUniversality.StructuralSuspension.Partition
