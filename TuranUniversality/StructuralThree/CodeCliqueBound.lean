module

public import TuranUniversality.StructuralThree.PairingPermutation

@[expose] public section

/-! # A full-code clique uses at most half of the roots

Every missing perfect-matching pair contributes at most one vertex.
This finite counting bound pins the root clique of the ordinary frame.
-/

namespace TuranUniversality.Weighted.PerfectPairing

open scoped BigOperators

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem code_clique_card_le_half (M : PerfectPairing (Finset.univ : Finset V))
    (I : Finset V)
    (hI : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ({a,b} : Finset V) ∈ M.code) :
    2*I.card ≤ Fintype.card V := by
  have hpair (p : Finset V) (hp : p ∈ M.pairs) : (p ∩ I).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra hab
    have heq : ({a,b} : Finset V) = p := by
      apply Finset.eq_of_subset_of_card_le
      · intro c hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact (Finset.mem_inter.mp ha).1
        · exact (Finset.mem_inter.mp hb).1
      · rw [Finset.card_pair hab, M.pair_card p hp]
    have hh := hI a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2 hab
    exact (Finset.mem_sdiff.mp hh).2 (heq ▸ hp)
  have hd : Set.PairwiseDisjoint (M.pairs : Set (Finset V)) (fun p => p ∩ I) := by
    intro p hp q hq hpq
    exact (M.disjoint hp hq hpq).mono Finset.inter_subset_left Finset.inter_subset_left
  have hc : M.pairs.biUnion (fun p => p ∩ I) = I := by
    rw [← Finset.biUnion_inter]
    change (M.pairs.biUnion id) ∩ I = I
    rw [M.cover, Finset.univ_inter]
  have hcard : I.card ≤ M.pairs.card := by
    rw [← hc, Finset.card_biUnion hd]
    calc
      (∑ p ∈ M.pairs, (p ∩ I).card) ≤ ∑ _p ∈ M.pairs, 1 :=
        Finset.sum_le_sum hpair
      _ = M.pairs.card := by simp
  have hcover := M.card_cover
  simp only [Finset.card_univ] at hcover
  omega

end TuranUniversality.Weighted.PerfectPairing
