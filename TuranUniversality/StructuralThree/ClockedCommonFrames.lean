module

public import TuranUniversality.StructuralThree.ClockedFramePinning
public import TuranUniversality.Density.PinnedSampling

@[expose] public section

/-! # Actual common replacement frames for ordinary three-graphs

Independent finite sampling avoids all prescribed missing-link events.
The fixed three-code frame then pins each root literally, so replacements
align the root roles in every other legal rooted representation as well.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedFixedParameters

open Effective Density TuranUniversality.Computation

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

universe u v w
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {Data : Type v} [Fintype Data] [DecidableEq Data]

def Parameters.HasReplacementFrame (p : Parameters) (G : RGraph V 3)
    (π : V → p.Roots ⊕ Data) (T : Finset V) : Prop :=
  ∃ f : p.Roots ⊕ Fin 3 → V,
    p.frame.IsHom G f ∧ (∀ r, π (f (.inl r)) = .inl r) ∧
    ∀ y ∈ T, ∀ r, π y = .inl r → p.frame.IsHom G (Function.update f (.inl r) y)

/-- The replacement conclusion is constructed from finite numeric sampling
bounds; no frame-existence or extension property is an input. -/
theorem Parameters.replacementFrame_of_link_bounds (p : Parameters) (β : BinaryWord)
    (G : RGraph V 3) (H : RGraph (p.Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
    (π : V → p.Roots ⊕ Data) (hπ : G.IsHom H π)
    (T : Finset V) (x : V → ℝ) (hx : ProbabilityWeights x) (ε : ℝ)
    (hlink : ∀ y ∈ T, ((H.inverseImage π).edgeDifference G).linkPolynomial x y ≤ ε)
    (hpos : (T.card : ℝ) * Fintype.card (p.Roots ⊕ Fin 3) * p.frame.edges.card *
      (3-1).factorial * ε < p.frame.weightedHomDensity G x) :
    p.HasReplacementFrame G π T := by
  obtain ⟨f,hf,havoid⟩ :=
    p.frame.exists_hom_avoiding_pinned_difference G (H.inverseImage π) T x hx ε hlink hpos
  have hpin := (p.frame_hom_pins β H hH (π ∘ f) (hπ.comp hf)).1
  refine ⟨f,hf,hpin,?_⟩
  intro y hy r hr
  have hsame : π ∘ Function.update f (.inl r) y = π ∘ f := by
    funext a
    by_cases ha : a = Sum.inl r
    · subst a
      simpa only [Function.comp_apply, Function.update_self, hr] using (hpin r).symm
    · simp only [Function.comp_apply, Function.update_of_ne ha]
  have hcompleted : p.frame.IsHom (H.inverseImage π) (Function.update f (.inl r) y) := by
    apply (p.frame.isHom_inverseImage_iff H π _).mpr
    rw [hsame]
    exact hπ.comp hf
  intro e he
  by_cases hrmem : Sum.inl r ∈ e
  · have hdone := hcompleted e he
    by_contra hmissing
    exact havoid y hy (.inl r) e he hrmem (Finset.mem_sdiff.mpr ⟨hdone,hmissing⟩)
  · have heq : e.image (Function.update f (.inl r) y) = e.image f := by
      apply Finset.image_congr
      intro a ha
      exact Function.update_of_ne (fun h : a = Sum.inl r => hrmem (h ▸ ha)) y f
    rw [heq]
    exact hf e he

omit [Fintype V] [Fintype Data] [DecidableEq Data] in
/-- A sampled replacement frame forces the same named root role in every
legal rooted target of the original ordinary graph. -/
theorem Parameters.HasReplacementFrame.root_roles (p : Parameters)
    (G : RGraph V 3) (π : V → p.Roots ⊕ Data) (T : Finset V)
    (hframe : p.HasReplacementFrame G π T)
    {Other : Type w} [Fintype Other] [DecidableEq Other]
    (β : BinaryWord) (K : RGraph (p.Roots ⊕ Other) 3)
    (hK : RootedGraphPatterns.Free (p.rootedFamily β) K)
    (σ : V → p.Roots ⊕ Other) (hσ : G.IsHom K σ) :
    ∀ y ∈ T, ∀ r, π y = .inl r → σ y = .inl r := by
  obtain ⟨f,_,_,hrepl⟩ := hframe
  intro y hy r hr
  have hpin := (p.frame_hom_pins β K hK
    (σ ∘ Function.update f (.inl r) y) (hσ.comp (hrepl y hy r hr))).1 r
  simpa only [Function.comp_apply, Function.update_self] using hpin

end TuranUniversality.StructuralThree.ClockedFixedParameters
