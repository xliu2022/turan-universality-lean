module

public import TuranUniversality.StructuralThree.GainMatchingDefect
public import TuranUniversality.StructuralThree.CausalTermination

@[expose] public section

/-! # Actual causal-network energy is controlled by typed matching defects

Horizontal and derived attachment pairs are united without duplicating
an identical edge. The time source domain is explicit. Any required time
source outside that domain must have zero weight; no unrelated port is
charged as a missing master incidence. Signed weights are allowed here.
-/

namespace TuranUniversality.StructuralThree.CausalEnergyComparison

open scoped BigOperators
open Weighted CausalTermination

universe u
variable {Data : Type u} [DecidableEq Data] [Fintype Data]

theorem missingTime_sum_le (P : ArrowSystem Data) {U V : Finset Data}
    (T : PartialMatching U V) (x : Data → ℝ)
    (hT : P.vertical = T.pairs)
    (hdomain : ∀ a, P.terminal a = false → a ∈ U ∨ x a = 0) :
    (∑ a ∈ P.missingTime, (x a)^2) ≤ ∑ a ∈ U \ T.leftMatched, (x a)^2 := by
  have he : (∑ a ∈ P.missingTime, (x a)^2) =
      ∑ a ∈ P.missingTime ∩ (U \ T.leftMatched), (x a)^2 := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro a ha hnot
    obtain ⟨hterm,hmissing⟩ := (P.mem_missingTime a).mp ha
    rcases hdomain a hterm with haU | hx
    · exfalso
      apply hnot
      refine Finset.mem_inter.mpr ⟨ha,Finset.mem_sdiff.mpr ⟨haU,?_⟩⟩
      intro hm
      obtain ⟨p,hp,hpa⟩ := Finset.mem_image.mp hm
      apply hmissing
      refine ⟨p.2,?_⟩
      rw [hT]
      simpa only [← hpa] using hp
    · simp only [hx, zero_pow (by decide : 2 ≠ 0)]
  rw [he]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun _ _ _ => sq_nonneg _)

/-- The effective network uses actual pair sets; no energy comparison
is assumed. Only its prescribed time-source domain is supplied. -/
theorem network_energy_le (P : ArrowSystem Data)
    {UH VH UA VA UT VT : Finset Data}
    (H : PartialMatching UH VH) (A : PartialMatching UA VA) (T : PartialMatching UT VT)
    (x : Data → ℝ)
    (hH : P.horizontal = H.pairs ∪ A.pairs) (hT : P.vertical = T.pairs)
    (hdomain : ∀ a, P.terminal a = false → a ∈ UT ∨ x a = 0) :
    P.network.energy x ≤ H.defect x x + A.defect x x + T.gainDefect 2 x x := by
  have hu := Finset.sum_union_inter (s₁ := H.pairs) (s₂ := A.pairs)
    (f := fun p : Data × Data => (x p.1-x p.2)^2)
  have hi : 0 ≤ ∑ p ∈ H.pairs ∩ A.pairs, (x p.1-x p.2)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hHbound : (∑ p ∈ H.pairs, (x p.1-x p.2)^2) ≤ H.defect x x := by
    simpa only [one_mul, H.gainDefect_one] using H.gainDefect_pairs_le 1 x x
  have hAbound : (∑ p ∈ A.pairs, (x p.1-x p.2)^2) ≤ A.defect x x := by
    simpa only [one_mul, A.gainDefect_one] using A.gainDefect_pairs_le 1 x x
  have hground := missingTime_sum_le P T x hT hdomain
  have ht : 0 ≤ ∑ a ∈ VT \ T.rightMatched, (x a)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [P.network_energy, hH, hT]
  unfold PartialMatching.gainDefect
  linarith

end TuranUniversality.StructuralThree.CausalEnergyComparison
