module

public import TuranUniversality.StructuralThree.CommonCodePairs
public import TuranUniversality.StructuralThree.RootedRoleWitness
public import TuranUniversality.Density.PinnedSampling

@[expose] public section

/-! # One actual frame synchronizes root and data roles

The three-code frame already contains a pair through each named root that
is permitted by every physical code. Replacing its payload slot only in
these common pairs fixes every prescribed data role as well as all root
roles. The same finite missing-link sampling estimate therefore supplies
all the role information needed by the bounded one-vertex obstruction.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedFixedParameters

open Effective Density TuranUniversality.Computation RootedCanonicalPresentation

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

universe u v
variable {V : Type u} [Fintype V] [DecidableEq V]

def Parameters.rootRole (p : Parameters) {Data : Type v}
    (π : V → p.Roots ⊕ Data) : V → Option p.Roots :=
  fun y => (π y).elim some (fun _ => none)

def Parameters.HasRoleFrame (p : Parameters) (G : RGraph V 3)
    (θ : V → Option p.Roots) (S : Finset V) : Prop :=
  ∃ f : p.Roots ⊕ Fin 3 → V,
    p.frame.IsHom G f ∧
    (∀ y ∈ S, ∀ r, θ y = some r → p.frame.IsHom G (Function.update f (.inl r) y)) ∧
    ∀ y ∈ S, θ y = none → ∀ r, ∃ s,
      ({f (.inl r),f (.inl s),y} : Finset V) ∈ G.edges

theorem Parameters.frame_roots_of_presents (p : Parameters) (β : BinaryWord)
    (G : RGraph V 3) (θ : V → Option p.Roots)
    (hθ : Presents (p.rootedFamily β) G θ)
    (f : p.Roots ⊕ Fin 3 → V) (hf : p.frame.IsHom G f) :
    ∀ r, θ (f (.inl r)) = some r := by
  have hp := (p.frame_hom_pins β (graph G θ) hθ.free
    (collapse θ ∘ f) (hθ.hom.comp hf)).1
  intro r
  exact (collapse_eq_root_iff θ _ r).mp (hp r)

/-- The frame and its local replacement edges force literal agreement of
every prescribed root or data role in any legal collapsed presentation. -/
theorem Parameters.HasRoleFrame.roles (p : Parameters) (β : BinaryWord)
    (G : RGraph V 3) (θ : V → Option p.Roots) (S : Finset V)
    (hframe : p.HasRoleFrame G θ S) (σ : V → Option p.Roots)
    (hσ : Presents (p.rootedFamily β) G σ) : ∀ y ∈ S, σ y = θ y := by
  obtain ⟨f,hf,hr,hd⟩ := hframe
  have hp := p.frame_roots_of_presents β G σ hσ f hf
  intro y hy
  cases hθ : θ y with
  | some r =>
    have hh := p.frame_roots_of_presents β G σ hσ (Function.update f (.inl r) y)
      (hr y hy r hθ) r
    simpa only [Function.update_self] using hh
  | none =>
    cases hs : σ y with
    | none => rfl
    | some r =>
      obtain ⟨s,he⟩ := hd y hy hθ r
      have hsame : y = f (.inl r) := hσ.root_class_injective he
        (by simp) (by simp) r hs (hp r)
      have hcard := G.uniform _ he
      have hsmall : ({f (.inl r),f (.inl s),y} : Finset V).card ≤ 2 := by
        have hsub : ({f (.inl r),f (.inl s),y} : Finset V) ⊆
            {f (.inl r),f (.inl s)} := by
          intro a ha
          simp only [Finset.mem_insert,Finset.mem_singleton] at ha ⊢
          rcases ha with ha | ha | ha
          · exact Or.inl ha
          · exact Or.inr ha
          · exact Or.inl (ha.trans hsame)
        exact (Finset.card_le_card hsub).trans
          ((Finset.card_insert_le (f (.inl r)) ({f (.inl s)} : Finset V)).trans_eq (by simp))
      omega

variable {Data : Type v} [Fintype Data] [DecidableEq Data]

/-- Actual same-weight missing-link bounds construct all root and data
replacement witnesses. Data vertices may retain ambiguous candidates. -/
theorem Parameters.roleFrame_of_link_bounds (p : Parameters) (β : BinaryWord)
    (G : RGraph V 3) (H : RGraph (p.Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
    (hcomplete : ActualCodeCompletion.graph (codePairs p.scalar.codes) H = H)
    (π : V → p.Roots ⊕ Data) (hπ : G.IsHom H π)
    (S : Finset V) (x : V → ℝ) (hx : ProbabilityWeights x) (ε : ℝ)
    (hlink : ∀ y ∈ S, ((H.inverseImage π).edgeDifference G).linkPolynomial x y ≤ ε)
    (hpos : (S.card : ℝ) * Fintype.card (p.Roots ⊕ Fin 3) * p.frame.edges.card *
      (3-1).factorial * ε < p.frame.weightedHomDensity G x) :
    p.HasRoleFrame G (p.rootRole π) S := by
  obtain ⟨f,hf,havoid⟩ :=
    p.frame.exists_hom_avoiding_pinned_difference G (H.inverseImage π) S x hx ε hlink hpos
  have hpin := (p.frame_hom_pins β H hH (π ∘ f) (hπ.comp hf)).1
  refine ⟨f,hf,?_,?_⟩
  · intro y hy r hr
    have hry : π y = Sum.inl r := by
      cases h : π y with
      | inl s => simpa [rootRole,h] using hr
      | inr d => simp [rootRole,h] at hr
    have hsame : π ∘ Function.update f (.inl r) y = π ∘ f := by
      funext a
      by_cases ha : a = Sum.inl r
      · subst a
        simpa only [Function.comp_apply, Function.update_self, hry] using (hpin r).symm
      · simp only [Function.comp_apply, Function.update_of_ne ha]
    have hcompleted : p.frame.IsHom (H.inverseImage π) (Function.update f (.inl r) y) := by
      apply (p.frame.isHom_inverseImage_iff H π _).mpr
      rw [hsame]
      exact hπ.comp hf
    intro e he
    by_cases hrmem : Sum.inl r ∈ e
    · by_contra hmissing
      exact havoid y hy (.inl r) e he hrmem (Finset.mem_sdiff.mpr ⟨hcompleted e he,hmissing⟩)
    · have heq : e.image (Function.update f (.inl r) y) = e.image f := by
        apply Finset.image_congr
        intro a ha
        exact Function.update_of_ne (fun h : a = Sum.inl r => hrmem (h ▸ ha)) y f
      rw [heq]
      exact hf e he
  · intro y hy hdata r
    obtain ⟨d,hd⟩ : ∃ d : Data, π y = Sum.inr d := by
      cases h : π y with
      | inl r => simp [rootRole,h] at hdata
      | inr d => exact ⟨d,rfl⟩
    obtain ⟨s,hrs,hpair⟩ := p.common_code_pair r
    let e : Finset (p.Roots ⊕ Fin 3) := {Sum.inl r,Sum.inl s,Sum.inr 0}
    have he : e ∈ p.frame.edges := OrdinaryCodeFrame.pair_edge p.scalar.codes
      (PhysicalFramePinning.frameKind (StructuralClockedMachine.terminal p.padding)) 0 r s (hpair _)
    let g := Function.update f (Sum.inr 0) y
    have himage : e.image g = {f (.inl r),f (.inl s),y} := by simp [e,g]
    have htarget : (e.image g).image π = {Sum.inl r,Sum.inl s,Sum.inr d} := by
      rw [himage]
      simp only [Finset.image_insert,Finset.image_singleton,hd]
      exact congrArg₂ (fun a b => ({a,b,Sum.inr d} : Finset (p.Roots ⊕ Data))) (hpin r) (hpin s)
    have hHedge : (e.image g).image π ∈ H.edges := by
      rw [htarget]
      rw [← hcomplete]
      exact common_code_pair_in_completion p.scalar.codes H r s hrs hpair d
    have hcard : (e.image g).card = 3 := by
      have hlo := Finset.card_image_le (s := e.image g) (f := π)
      have hhi := Finset.card_image_le (s := e) (f := g)
      rw [H.uniform _ hHedge] at hlo
      rw [p.frame.uniform e he] at hhi
      omega
    have hcompleted : e.image g ∈ (H.inverseImage π).edges :=
      (H.mem_inverseImage π _).mpr ⟨hcard,hHedge⟩
    have hactual : e.image g ∈ G.edges := by
      by_contra hmissing
      exact havoid y hy (Sum.inr 0) e he (by simp [e])
        (Finset.mem_sdiff.mpr ⟨hcompleted,hmissing⟩)
    exact ⟨s,himage ▸ hactual⟩

end TuranUniversality.StructuralThree.ClockedFixedParameters
