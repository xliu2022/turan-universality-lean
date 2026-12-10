module

public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! # Completing a dense bipartite avoidance relation

Two sides of equal finite size admit a bijection avoiding a relation
whose forbidden degree on each side is at most d, provided 2d is at
most the side size. Hall's condition is proved by a small/large-set split.
-/

namespace TuranUniversality.StructuralThree.DenseBipartiteMatching

universe u v
variable {L : Type u} {R : Type v} [Fintype L] [Fintype R]
  [DecidableEq L] [DecidableEq R]

theorem exists_equiv_avoiding (forbidden : L → R → Prop) [DecidableRel forbidden]
    (d : ℕ) (hcard : Fintype.card L = Fintype.card R)
    (hsize : 2*d ≤ Fintype.card R)
    (hleft : ∀ a, (Finset.univ.filter (forbidden a)).card ≤ d)
    (hright : ∀ b, (Finset.univ.filter fun a => forbidden a b).card ≤ d) :
    ∃ f : L ≃ R, ∀ a, ¬ forbidden a (f a) := by
  classical
  let neigh (a : L) : Finset R := Finset.univ.filter fun b => ¬ forbidden a b
  have hneigh (a : L) : Fintype.card R - d ≤ (neigh a).card := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset R))
      (forbidden a)
    have hl := hleft a
    simp only [Finset.card_univ] at hsplit
    dsimp [neigh]
    omega
  have hall (s : Finset L) : s.card ≤ (s.biUnion neigh).card := by
    by_cases hs0 : s = ∅
    · rw [hs0,Finset.card_empty]
      exact Nat.zero_le _
    have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs0
    by_cases hsmall : s.card ≤ Fintype.card R-d
    · obtain ⟨a,ha⟩ := hsne
      exact hsmall.trans ((hneigh a).trans (Finset.card_le_card
        (Finset.subset_biUnion_of_mem neigh ha)))
    · have hfull : s.biUnion neigh = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro b
        by_contra hnot
        have hsub : s ⊆ Finset.univ.filter fun a => forbidden a b := by
          intro a ha
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _,?_⟩
          by_contra hab
          exact hnot (Finset.mem_biUnion.mpr
            ⟨a,ha,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab⟩⟩)
        have hle := (Finset.card_le_card hsub).trans (hright b)
        omega
      rw [hfull,Finset.card_univ]
      exact (Finset.card_le_univ s).trans_eq hcard
  obtain ⟨f,hf,hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective neigh).mp hall
  let e : L ≃ R := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hcard⟩)
  refine ⟨e,?_⟩
  intro a
  exact (Finset.mem_filter.mp (hmem a)).2

end TuranUniversality.StructuralThree.DenseBipartiteMatching
