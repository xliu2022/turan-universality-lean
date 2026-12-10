module

public import TuranUniversality.Computation.ClockedR1

/-!
# A finite bound on every actual past reaching a terminal row

The concrete R1 theorem makes the state words in any such finite history
pairwise distinct.  Thus its number of rows is bounded solely by the
finite alphabet and the horizontal width, independently of the carrier
of an ambient hypergraph or the weights of earlier rows.
-/

@[expose] public section

namespace TuranUniversality.Computation.ClockedLocalSystem

open Turing

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

theorem row_chain_reachable {n k : ℕ} (M : TM0.Machine Γ Λ)
    (p : Fin (k + 1) → CyclicRow n Γ Λ)
    (hp : ∀ i : Fin k, RowStep M (p i.castSucc) (p i.succ))
    (i j : Fin (k + 1)) (hij : i ≤ j) :
    Relation.ReflTransGen (RowStep M) (p i) (p j) := by
  induction j using Fin.induction generalizing i with
  | zero =>
    have hi : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero hij)
    subst i
    exact .refl
  | succ j ih =>
    by_cases hle : i ≤ j.castSucc
    · exact (ih i hle).tail (hp j)
    · have hi : i = j.succ := by
        apply Fin.ext
        change i.val = j.val + 1
        have hij' : i.val ≤ j.val + 1 := hij
        have hgt : j.val < i.val := Nat.lt_of_not_ge hle
        omega
      subst i
      exact .refl

theorem row_chain_transGen {n k : ℕ} (M : TM0.Machine Γ Λ)
    (p : Fin (k + 1) → CyclicRow n Γ Λ)
    (hp : ∀ i : Fin k, RowStep M (p i.castSucc) (p i.succ))
    (i j : Fin (k + 1)) (hij : i < j) :
    Relation.TransGen (RowStep M) (p i) (p j) := by
  have hi : i.val < k := by have := j.isLt; change i.val < j.val at hij; omega
  let t : Fin k := ⟨i.val, hi⟩
  have ht : t.castSucc = i := rfl
  have hle : t.succ ≤ j := hij
  exact Relation.TransGen.trans_left (.single (ht ▸ hp t))
    (row_chain_reachable M p hp t.succ j hle)

theorem row_chain_injective_of_terminal {n k : ℕ} (M : TM0.Machine Γ Λ)
    (p : Fin (k + 1) → CyclicRow n Γ Λ)
    (hp : ∀ i : Fin k, RowStep M (p i.castSucc) (p i.succ))
    {z : CyclicRow n Γ Λ}
    (hz : Relation.ReflTransGen (RowStep M) (p (Fin.last k)) z)
    (hterm : rowPhase z = .terminal) : Function.Injective p := by
  intro i j heq
  by_contra hne
  have hconflict {i j : Fin (k + 1)} (hij : i < j) (heq : p i = p j) : False := by
    have hc := row_chain_transGen M p hp i j hij
    rw [← heq] at hc
    have hf := (row_chain_reachable M p hp i (Fin.last k) (Fin.le_last i)).trans hz
    exact no_cycle_to_terminal M hc hf hterm
  rcases lt_or_gt_of_ne hne with h | h
  · exact hconflict h heq
  · exact hconflict h heq.symm

theorem row_chain_card_bound [Fintype Γ] [Fintype Λ] {n k : ℕ}
    (M : TM0.Machine Γ Λ) (p : Fin (k + 1) → CyclicRow n Γ Λ)
    (hp : ∀ i : Fin k, RowStep M (p i.castSucc) (p i.succ))
    {z : CyclicRow n Γ Λ}
    (hz : Relation.ReflTransGen (RowStep M) (p (Fin.last k)) z)
    (hterm : rowPhase z = .terminal) :
    k < Fintype.card (CyclicRow n Γ Λ) := by
  have h := Fintype.card_le_of_injective p
    (row_chain_injective_of_terminal M p hp hz hterm)
  simpa only [Fintype.card_fin, Nat.succ_le_iff] using h

theorem backward_chain_card_bound [Fintype Γ] [Fintype Λ] {n k : ℕ}
    (M : TM0.Machine Γ Λ) (p : Fin (k + 1) → CyclicRow n Γ Λ)
    (hp : ∀ i : Fin k, RowStep M (p i.succ) (p i.castSucc))
    {z : CyclicRow n Γ Λ}
    (hz : Relation.ReflTransGen (RowStep M) (p 0) z)
    (hterm : rowPhase z = .terminal) :
    k < Fintype.card (CyclicRow n Γ Λ) := by
  apply row_chain_card_bound M (fun i => p i.rev)
  · intro i
    simpa only [Fin.rev_castSucc, Fin.rev_succ] using hp i.rev
  · simpa only [Fin.rev_last] using hz
  · exact hterm

end TuranUniversality.Computation.ClockedLocalSystem
