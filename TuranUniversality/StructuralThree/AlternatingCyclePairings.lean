module

public import TuranUniversality.Construction.BlockCodes
public import TuranUniversality.StructuralThree.AlternatingFourCycleCompletion

@[expose] public section

/-! # The distinguished pair of alternating cycle matchings

Identity and one-step cyclic translation give actual disjoint perfect
pairings. Their union has no alternating four-cycle when the cyclic
side has more than two vertices. This supplies the exceptional pair
used by the rigid root-code catalogue construction.
-/

namespace TuranUniversality.StructuralThree.AlternatingCyclePairings

open Weighted Construction AlternatingFourCycleCompletion
universe u
variable {A : Type u} [Fintype A] [DecidableEq A]

@[simp] theorem graph_left_right (σ : A ≃ A) (a b : A) :
    (bipartitePairing σ).graph.Adj (Sum.inl a) (Sum.inr b) ↔ σ a = b := by
  simp [PerfectPairing.graph,bipartitePairing,bipartitePair,eq_comm]

@[simp] theorem graph_right_left (σ : A ≃ A) (a b : A) :
    (bipartitePairing σ).graph.Adj (Sum.inr a) (Sum.inl b) ↔ σ b = a := by
  rw [(bipartitePairing σ).graph.adj_comm,graph_left_right]

@[simp] theorem graph_left_left (σ : A ≃ A) (a b : A) :
    ¬ (bipartitePairing σ).graph.Adj (Sum.inl a) (Sum.inl b) := by
  simp [PerfectPairing.graph,bipartitePairing,bipartitePair]
  aesop

@[simp] theorem graph_right_right (σ : A ≃ A) (a b : A) :
    ¬ (bipartitePairing σ).graph.Adj (Sum.inr a) (Sum.inr b) := by
  simp [PerfectPairing.graph,bipartitePairing,bipartitePair]
  aesop

theorem no_four_cycle (σ τ : A ≃ A)
    (hno : ∀ a b, ¬ (σ a = τ b ∧ σ b = τ a)) :
    ¬ AlternatingFourCycle (bipartitePairing σ) (bipartitePairing τ) := by
  rintro ⟨u,v,w,z,huv,hwz,hdis,hp,hq,hp',hq'⟩
  have huw : u ≠ w := by
    intro h
    exact Finset.disjoint_left.mp hdis (show u ∈ ({u,v} : Finset (A ⊕ A)) by simp)
      (by simp [h])
  have hvz : v ≠ z := by
    intro h
    exact Finset.disjoint_left.mp hdis (show v ∈ ({u,v} : Finset (A ⊕ A)) by simp)
      (by simp [h])
  have h₁ : (bipartitePairing σ).graph.Adj u v := ⟨huv,{u,v},hp,by simp,by simp⟩
  have h₂ : (bipartitePairing σ).graph.Adj w z := ⟨hwz,{w,z},hq,by simp,by simp⟩
  have h₃ : (bipartitePairing τ).graph.Adj u w := ⟨huw,{u,w},hp',by simp,by simp⟩
  have h₄ : (bipartitePairing τ).graph.Adj v z := ⟨hvz,{v,z},hq',by simp,by simp⟩
  cases u with
  | inl a =>
    cases v with
    | inl b => exact graph_left_left σ a b h₁
    | inr b =>
      cases w with
      | inl c => exact graph_left_left τ a c h₃
      | inr c =>
        cases z with
        | inr d => exact graph_right_right σ c d h₂
        | inl d =>
          exact hno a d ⟨(graph_left_right σ a b).mp h₁ |>.trans
            ((graph_right_left τ b d).mp h₄).symm,
            (graph_right_left σ c d).mp h₂ |>.trans ((graph_left_right τ a c).mp h₃).symm⟩
  | inr a =>
    cases v with
    | inr b => exact graph_right_right σ a b h₁
    | inl b =>
      cases w with
      | inr c => exact graph_right_right τ a c h₃
      | inl c =>
        cases z with
        | inl d => exact graph_left_left σ c d h₂
        | inr d =>
          exact hno b c ⟨(graph_right_left σ a b).mp h₁ |>.trans
            ((graph_right_left τ a c).mp h₃).symm,
            (graph_left_right σ c d).mp h₂ |>.trans ((graph_left_right τ b d).mp h₄).symm⟩

theorem identity_translation_no_four_cycle (τ : A ≃ A)
    (hno : ∀ a, τ (τ a) ≠ a) :
    ¬ AlternatingFourCycle (bipartitePairing (Equiv.refl A)) (bipartitePairing τ) := by
  apply no_four_cycle
  intro a b h
  exact hno a ((congrArg τ h.2).symm.trans h.1.symm)

/-- The two actual alternating cyclic matchings are disjoint, and are
the distinguished pair without an alternating four-cycle. -/
theorem cyclic_pair (n : ℕ) [NeZero n] (hn : 2 < n) :
    Disjoint (bipartitePairing (Equiv.refl (Fin n))).pairs
      (bipartitePairing (Equiv.addRight (1 : Fin n))).pairs ∧
    ¬ AlternatingFourCycle (bipartitePairing (Equiv.refl (Fin n)))
      (bipartitePairing (Equiv.addRight (1 : Fin n))) := by
  have h1 : (1 : Fin n) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    change 1 % n = 0 at hv
    rw [Nat.mod_eq_of_lt (show 1 < n by omega)] at hv
    omega
  have h2 : (1 : Fin n)+1 ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    change ((1 % n)+(1 % n)) % n = 0 at hv
    rw [Nat.mod_eq_of_lt (show 1 < n by omega)] at hv
    norm_num only [show (1+1 : ℕ)=2 by omega,Nat.mod_eq_of_lt hn] at hv
  constructor
  · apply bipartitePairing_disjoint
    intro a h
    have heq : a + (1 : Fin n) = a + 0 := by simpa using h.symm
    exact h1 (add_left_cancel heq)
  · apply identity_translation_no_four_cycle
    intro a h
    have heq : a + ((1 : Fin n)+1) = a + 0 := by
      simpa [add_assoc] using h
    exact h2 (add_left_cancel heq)

end TuranUniversality.StructuralThree.AlternatingCyclePairings
