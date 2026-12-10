module

public import TuranUniversality.StructuralThree.CodeCliqueBound
public import TuranUniversality.StructuralThree.RootScalar

@[expose] public section

/-! # Full actual code inclusions are equalities and identify the type -/

namespace TuranUniversality.StructuralThree

open Weighted

universe u v
variable {Roots : Type u} {Kinds : Type v} [Fintype Roots] [DecidableEq Roots]

theorem perfect_code_card_eq (M N : PerfectPairing (Finset.univ : Finset Roots)) :
    M.code.card = N.code.card := by
  have hc : M.pairs.card = N.pairs.card := by have := M.card_cover; have := N.card_cover; omega
  simp only [PerfectPairing.code, Finset.card_sdiff_of_subset M.subset_pairs,
    Finset.card_sdiff_of_subset N.subset_pairs, hc]

theorem perfect_code_image_eq_of_subset (M N : PerfectPairing (Finset.univ : Finset Roots))
    (ρ : Roots ≃ Roots) (h : M.code.image (fun p => p.image ρ) ⊆ N.code) :
    M.code.image (fun p => p.image ρ) = N.code := by
  apply Finset.eq_of_subset_of_card_le h
  rw [Finset.card_image_of_injective _ (Finset.image_injective ρ.injective)]
  exact (perfect_code_card_eq M N).ge

theorem codePairs_injective (C : CodeSystem Roots Kinds) (hq : 0 < Fintype.card Roots) :
    Function.Injective (codePairs C) := by
  intro A B h
  by_contra hAB
  have hc := (C.missing A).card_cover
  have hn : (C.missing A).pairs.Nonempty := by
    apply Finset.card_pos.mp
    simp only [Finset.card_univ] at hc
    omega
  obtain ⟨p, hp⟩ := hn
  have hpB : p ∈ codePairs C B := Finset.mem_sdiff.mpr
    ⟨(C.missing A).subset_pairs hp, fun hB => Finset.disjoint_left.mp (C.disjoint A B hAB) hp hB⟩
  rw [← h] at hpB
  exact (Finset.mem_sdiff.mp hpB).2 hp

theorem perfect_code_neighbor (M : PerfectPairing (Finset.univ : Finset Roots))
    (hq : 4 ≤ Fintype.card Roots) (r : Roots) :
    ∃ s : Roots, r ≠ s ∧ ({r,s} : Finset Roots) ∈ M.code := by
  have hr : r ∈ M.pairs.biUnion id := by rw [M.cover]; exact Finset.mem_univ _
  obtain ⟨p, hp, hrp⟩ := Finset.mem_biUnion.mp hr
  have hex : ∃ s : Roots, s ∉ p := by
    by_contra hn
    push Not at hn
    have hc := Finset.card_le_card (show (Finset.univ : Finset Roots) ⊆ p from fun s _ => hn s)
    rw [Finset.card_univ, M.pair_card p hp] at hc
    omega
  obtain ⟨s, hs⟩ := hex
  have hrs : r ≠ s := by intro hh; exact hs (hh ▸ hrp)
  refine ⟨s, hrs, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [hrs]⟩
  · intro hpair
    have hne : p ≠ ({r,s} : Finset Roots) := by intro h; exact hs (h.symm ▸ (by simp : s ∈ ({r,s} : Finset Roots)))
    exact Finset.disjoint_left.mp (M.disjoint hp hpair hne) hrp (by simp)

end TuranUniversality.StructuralThree
