module

public import TuranUniversality.StructuralSuspension.CommonFrame

@[expose] public section

/-! # Root roles fixed by replacement frames

If replacing one root coordinate still gives a frame homomorphism, a
second homomorphism into a suspension must give the replacement vertex
the same root label as that coordinate. The new frame's rigidity puts
the replacement in a root class. Its injectivity then prevents it from
occupying any root label already used by an unchanged coordinate.

Consequently one common frame pins all prescribed old root vertices
under every other suspension presentation, with one common permutation
of the root labels. No restriction on how other vertices are assigned
to data is assumed.
-/

namespace TuranUniversality.StructuralSuspension

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {s : ℕ}

/-- An actual replacement frame forces the replacement vertex to retain
the root label of the replaced coordinate under any suspension homomorphism. -/
theorem root_replacement_pinned
    (G : RGraph V (s + 3)) (J : RGraph W 3)
    (c : V → Fin s ⊕ W) (hc : G.IsHom (J.suspension s) c)
    (f : FrameVertex s → V) (τ : Equiv.Perm (Fin s))
    (hroot : ∀ i, c (f (.inl i)) = .inl (τ i))
    (a : Fin s) (y : V)
    (hrep : (frame s).IsHom G (Function.update f (.inl a) y)) :
    c y = .inl (τ a) := by
  have hnew : ((RGraph.clique (Fin 4) 3).suspension s).IsHom
      (J.suspension s) (c ∘ Function.update f (.inl a) y) := hc.comp hrep
  obtain ⟨σ, hσ⟩ := RGraph.suspension_hom_root_permutation
    RGraph.clique_four_noExactTransversal hnew
  have hcy : c y = .inl (σ a) := by
    simpa only [Function.comp_apply, Function.update_self] using hσ a
  let k := τ.symm (σ a)
  have hτk : τ k = σ a := τ.apply_symm_apply _
  by_cases hka : k = a
  · have hτa : τ a = σ a := by simpa only [hka] using hτk
    exact hcy.trans (congrArg Sum.inl hτa.symm)
  · have hneq : (.inl k : FrameVertex s) ≠ .inl a := fun h => hka (Sum.inl.inj h)
    have hsame : (c ∘ Function.update f (.inl a) y) (.inl k) =
        (c ∘ Function.update f (.inl a) y) (.inl a) := by
      simp only [Function.comp_apply, Function.update_of_ne hneq, Function.update_self]
      exact ((hroot k).trans (congrArg Sum.inl hτk)).trans hcy.symm
    have heq := RGraph.clique_four_suspension_hom_injective hnew hsame
    exact (hka (Sum.inl.inj heq)).elim

namespace Partition

variable {G : RGraph V (s + 3)} {θ : V → Role s}
  {S Y : Finset V} {f : FrameVertex s → V}

/-- The same root permutation works for all prescribed old root vertices,
under an arbitrary actual homomorphism into a suspension. -/
theorem IsCommonFrame.roots_pinned_by_hom
    (hf : IsCommonFrame G θ S Y f)
    (J : RGraph W 3) (c : V → Fin s ⊕ W) (hc : G.IsHom (J.suspension s) c) :
    ∃ ρ : Equiv.Perm (Fin s),
      ∀ y ∈ S, ∀ i : Fin s, θ y = .inl i → c y = .inl (ρ i) := by
  obtain ⟨hemb, _, σ, _, _, hrep⟩ := hf
  obtain ⟨τ, _, hroot, _, _⟩ :=
    RGraph.clique_four_suspension_hom_rigid (hc.comp hemb.2)
  refine ⟨σ.symm.trans τ, ?_⟩
  intro y hy i hθ
  exact root_replacement_pinned G J c hc f τ hroot (σ.symm i) y
    (hrep y hy i hθ).2

/-- Every second suspension partition agrees on the prescribed old root
vertices after one permutation. It suffices that its collapse preserves
actual edges; forbidden-family assumptions are unnecessary here. -/
theorem IsCommonFrame.root_roles_agree
    (hf : IsCommonFrame G θ S Y f) (φ : V → Role s)
    (hφ : G.IsHom ((projected G φ).suspension s) (collapse φ)) :
    ∃ ρ : Equiv.Perm (Fin s),
      ∀ y ∈ S, ∀ i : Fin s, θ y = .inl i → φ y = .inl (ρ i) := by
  obtain ⟨ρ, hρ⟩ := hf.roots_pinned_by_hom (projected G φ) (collapse φ) hφ
  exact ⟨ρ, fun y hy i hi => (collapse_eq_inl φ y (ρ i)).mp (hρ y hy i hi)⟩

end Partition
end TuranUniversality.StructuralSuspension
