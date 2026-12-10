module

public import TuranUniversality.StructuralThree.AlternatingCyclePairings
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

@[expose] public section

/-! # A genuine Hamilton cycle in the first two root matchings -/

namespace TuranUniversality.StructuralThree.AlternatingCycleHamiltonian

open Weighted Construction AlternatingCyclePairings
open scoped SimpleGraph

def cycleUnion (n : ℕ) [NeZero n] : SimpleGraph (Fin n ⊕ Fin n) :=
  (bipartitePairing (Equiv.refl (Fin n))).graph ⊔
    (bipartitePairing (Equiv.addRight (1 : Fin n))).graph

def half {n : ℕ} (a : Fin (2*n)) : Fin n := ⟨a.val/2,by omega⟩

def vertex {n : ℕ} [NeZero n] (a : Fin (2*n)) : Fin n ⊕ Fin n :=
  if a.val % 2 = 0 then Sum.inl (half a) else Sum.inr (half a+1)

theorem vertex_injective (n : ℕ) [NeZero n] : Function.Injective (@vertex n _) := by
  intro a b hab
  by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0
  · simp only [vertex,ha,hb,ite_true,Sum.inl.injEq] at hab
    have hh := congrArg Fin.val hab
    apply Fin.ext
    dsimp [half] at hh
    omega
  · simp [vertex,ha,hb] at hab
  · simp [vertex,ha,hb] at hab
  · simp only [vertex,ha,hb,ite_false,Sum.inr.injEq] at hab
    have hh := congrArg Fin.val (add_right_cancel hab)
    apply Fin.ext
    dsimp [half] at hh
    omega

theorem next_adj (n : ℕ) [NeZero n] (a : Fin (2*n)) :
    (cycleUnion n).Adj (vertex a) (vertex (a+1)) := by
  have hn : 0 < n := NeZero.pos n
  have h2n : 1 < 2*n := by omega
  have hval : (a+1).val = (a.val+1) % (2*n) := by
    change (a.val+(1 % (2*n))) % (2*n) = _
    rw [Nat.mod_eq_of_lt h2n]
  by_cases hwrap : a.val+1 < 2*n
  · have hval' : (a+1).val = a.val+1 := hval.trans (Nat.mod_eq_of_lt hwrap)
    by_cases ha : a.val % 2 = 0
    · have hb : (a+1).val % 2 ≠ 0 := by omega
      have hh : half (a+1) = half a := by apply Fin.ext; dsimp [half]; omega
      change _ ∨ _
      apply Or.inr
      simp only [vertex,ha,hb,ite_true,ite_false,graph_left_right]
      simpa using congrArg (fun z : Fin n => z+1) hh.symm
    · have hb : (a+1).val % 2 = 0 := by omega
      have hh : half (a+1) = half a+1 := by
        apply Fin.ext
        change (a+1).val/2 = (a.val/2+(1%n))%n
        have hone : 1 % n = 1 ∨ n = 1 := by
          by_cases h : 1 < n
          · exact Or.inl (Nat.mod_eq_of_lt h)
          · exact Or.inr (by omega)
        rcases hone with hone | hone
        · rw [hone,Nat.mod_eq_of_lt (show a.val/2+1<n by omega)]
          omega
        · subst n
          omega
      change _ ∨ _
      apply Or.inl
      simp only [vertex,ha,hb,ite_true,ite_false,graph_right_left,Equiv.refl_apply]
      exact hh
  · have haLast : a.val+1=2*n := by omega
    have hb : (a+1).val=0 := by rw [hval,haLast,Nat.mod_self]
    have haOdd : a.val%2≠0 := by omega
    have hbEven : (a+1).val%2=0 := by omega
    have hh : half (a+1) = half a+1 := by
      apply Fin.ext
      change (a+1).val/2 = (a.val/2+(1%n))%n
      by_cases h : 1 < n
      · rw [Nat.mod_eq_of_lt h]
        have hhalf : a.val/2+1=n := by omega
        rw [hhalf,Nat.mod_self,hb]
      · have hnOne : n=1 := by omega
        subst n
        omega
    change _ ∨ _
    apply Or.inl
    simp only [vertex,haOdd,hbEven,ite_false,ite_true,graph_right_left,Equiv.refl_apply]
    exact hh

theorem cycle_copy (n : ℕ) [NeZero n] (hn : 2 < 2*n) :
    SimpleGraph.cycleGraph (2*n) ⊑ cycleUnion n := by
  refine ⟨⟨⟨vertex,?_⟩,vertex_injective n⟩⟩
  intro a b hab
  have ha : a-b=1 ∨ b-a=1 := by
    have hone : (1 : Fin (2*n)).val = 1 := by
      change 1 % (2*n)=1
      exact Nat.mod_eq_of_lt (by omega)
    rcases SimpleGraph.cycleGraph_adj'.mp hab with h | h
    · exact Or.inl (Fin.ext (h.trans hone.symm))
    · exact Or.inr (Fin.ext (h.trans hone.symm))
  rcases ha with ha | ha
  · have heq : a=b+1 := by
      apply (sub_eq_iff_eq_add).mp at ha
      simpa [add_comm] using ha
    rw [heq]
    exact (next_adj n b).symm
  · have heq : b=a+1 := by
      apply (sub_eq_iff_eq_add).mp at ha
      simpa [add_comm] using ha
    rw [heq]
    exact next_adj n a

/-- The union of the two explicitly constructed matchings really is
Hamiltonian; the statement does not assume a cycle or a code family. -/
theorem isHamiltonian (n : ℕ) [NeZero n] (hn : 2 < n) :
    (cycleUnion n).IsHamiltonian := by
  intro _
  obtain ⟨a,p,hcycle,hlen⟩ := (SimpleGraph.cycleGraph_isContained_iff
    (show 2 < 2*n by omega)).mp (cycle_copy n (by omega))
  refine ⟨a,p,SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hcycle,?_⟩⟩
  simpa only [Fintype.card_sum,Fintype.card_fin,two_mul] using hlen

end TuranUniversality.StructuralThree.AlternatingCycleHamiltonian
