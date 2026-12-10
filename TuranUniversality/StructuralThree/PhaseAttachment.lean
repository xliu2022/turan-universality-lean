module

public import TuranUniversality.StructuralThree.MatchingComposition
public import TuranUniversality.StructuralThree.PhaseCompletion

@[expose] public section

/-! # The derived payload--seed attachment is an actual matching

The relation is exactly the manuscript's common-port composition of J and
F. The opposite-type rule permits restriction to payload J incidences and
seed F incidences without creating an artificial missing incidence. Its
ordinary defect is therefore at most twice the actual J/F physical defect.
-/

namespace TuranUniversality.StructuralThree.PhaseAttachment

open Weighted PhaseRelations PhaseCompletion
open scoped BigOperators

universe u
variable {Data : Type u} [DecidableEq Data]

set_option backward.isDefEq.respectTransparency false

/-- The actual ports used by a payload J incidence or a seed F incidence. -/
def activePorts (A : System Data) : Finset Data :=
  (A.J.pairs.filter fun p => p.1 ∈ A.payload).image Prod.snd ∪
    (A.F.pairs.filter fun p => p.1 ∈ A.seeds).image Prod.snd

theorem mem_activePorts (A : System Data) (b : Data) : b ∈ activePorts A ↔
    (∃ p ∈ A.payload, (p, b) ∈ A.J.pairs) ∨
      (∃ c ∈ A.seeds, (c, b) ∈ A.F.pairs) := by
  constructor
  · intro hb
    rcases Finset.mem_union.mp hb with hJ | hF
    · obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hJ
      exact Or.inl ⟨p.1, (Finset.mem_filter.mp hp).2,
        by simpa only [← heq] using (Finset.mem_filter.mp hp).1⟩
    · obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hF
      exact Or.inr ⟨p.1, (Finset.mem_filter.mp hp).2,
        by simpa only [← heq] using (Finset.mem_filter.mp hp).1⟩
  · rintro (⟨p, hp, hJ⟩ | ⟨c, hc, hF⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(p, b), Finset.mem_filter.mpr ⟨hJ, hp⟩, rfl⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(c, b), Finset.mem_filter.mpr ⟨hF, hc⟩, rfl⟩)

theorem activePorts_subset (A : System Data) : activePorts A ⊆ A.Y := by
  intro b hb
  rcases (mem_activePorts A b).mp hb with ⟨p, _, hJ⟩ | ⟨c, _, hF⟩
  · exact A.J.right_mem _ hJ
  · exact A.F.right_mem _ hF

/-- The opposite-type rule ensures that retaining an active port keeps
its J partner exactly when that partner is a payload. -/
theorem J_endpoint_iff (A : System Data) {p b : Data} (hJ : (p, b) ∈ A.J.pairs) :
    p ∈ A.payload ↔ b ∈ activePorts A := by
  constructor
  · intro hp
    exact (mem_activePorts A b).mpr (Or.inl ⟨p, hp, hJ⟩)
  · intro hb
    rcases (mem_activePorts A b).mp hb with ⟨q, hq, hqJ⟩ | ⟨c, hc, hcF⟩
    · exact (pair_right_unique A.J hJ hqJ).symm ▸ hq
    · exact (A.opposite p c b hJ hcF).mpr (Finset.mem_sdiff.mp hc).2

/-- The corresponding endpoint compatibility for seed F incidences. -/
theorem F_endpoint_iff (A : System Data) {c b : Data} (hF : (c, b) ∈ A.F.pairs) :
    c ∈ A.seeds ↔ b ∈ activePorts A := by
  constructor
  · intro hc
    exact (mem_activePorts A b).mpr (Or.inr ⟨c, hc, hF⟩)
  · intro hb
    rcases (mem_activePorts A b).mp hb with ⟨p, hp, hpJ⟩ | ⟨d, hd, hdF⟩
    · exact Finset.mem_sdiff.mpr ⟨A.F.left_mem _ hF, (A.opposite p c b hpJ hF).mp hp⟩
    · exact (pair_right_unique A.F hF hdF).symm ▸ hd

def payloadJ (A : System Data) : PartialMatching A.payload (activePorts A) :=
  A.J.restrict A.payload (activePorts A)

def seedF (A : System Data) : PartialMatching A.seeds (activePorts A) :=
  A.F.restrict A.seeds (activePorts A)

/-- The derived attachment is computed from the two actual relations,
without requiring a separately supplied partial-matching certificate. -/
def attachment (A : System Data) : PartialMatching A.payload A.seeds :=
  (payloadJ A).compose (seedF A)

theorem mem_attachment (A : System Data) (p c : Data) :
    (p, c) ∈ (attachment A).pairs ↔
      p ∈ A.payload ∧ c ∈ A.seeds ∧ ∃ b, (p, b) ∈ A.J.pairs ∧ (c, b) ∈ A.F.pairs := by
  constructor
  · intro h
    obtain ⟨b, hJ, hF⟩ := ((payloadJ A).mem_compose (seedF A) p c).mp h
    obtain ⟨hJ, hp, _⟩ := (A.J.mem_restrict A.payload (activePorts A) p b).mp hJ
    obtain ⟨hF, hc, _⟩ := (A.F.mem_restrict A.seeds (activePorts A) c b).mp hF
    exact ⟨hp, hc, b, hJ, hF⟩
  · rintro ⟨hp, hc, b, hJ, hF⟩
    have hb := (J_endpoint_iff A hJ).mp hp
    exact ((payloadJ A).mem_compose (seedF A) p c).mpr ⟨b,
      (A.J.mem_restrict A.payload (activePorts A) p b).mpr ⟨hJ, hp, hb⟩,
      (A.F.mem_restrict A.seeds (activePorts A) c b).mpr ⟨hF, hc, hb⟩⟩

/-- Single payload-J anchoring forces at most one actual attachment edge. -/
theorem card_pairs_le_one (A : System Data) : (attachment A).pairs.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha d hd
  obtain ⟨hap, _, b, haJ, _⟩ := (mem_attachment A a.1 a.2).mp ha
  obtain ⟨hdp, _, e, hdJ, _⟩ := (mem_attachment A d.1 d.2).mp hd
  exact (attachment A).left_injective ha hd (A.anchor a.1 d.1 b e hap hdp haJ hdJ)

theorem payloadJ_defect_le (A : System Data) (x : Data → ℝ) :
    (payloadJ A).defect x x ≤ A.J.defect x x :=
  A.J.restrict_defect_le A.payload (activePorts A) A.payload_subset
    (activePorts_subset A) (fun _ _ h => J_endpoint_iff A h) x x

theorem seedF_defect_le (A : System Data) (x : Data → ℝ) :
    (seedF A).defect x x ≤ A.F.defect x x :=
  A.F.restrict_defect_le A.seeds (activePorts A) Finset.sdiff_subset
    (activePorts_subset A) (fun _ _ h => F_endpoint_iff A h) x x

/-- The quantitative derived-attachment estimate uses the actual
ordinary matching defect, including every unmatched payload and seed. -/
theorem defect_le (A : System Data) (x : Data → ℝ) :
    (attachment A).defect x x ≤ 2 * (A.J.defect x x + A.F.defect x x) := by
  exact ((payloadJ A).compose_defect_le (seedF A) x x x).trans
    (mul_le_mul_of_nonneg_left (add_le_add (payloadJ_defect_le A x) (seedF_defect_le A x))
      (by norm_num))

theorem defect_le_total (A : System Data) (x : Data → ℝ) :
    (attachment A).defect x x ≤ 2 * A.defect x := by
  have h := defect_le A x
  have hG := A.G.defect_nonneg x x
  unfold System.defect
  linarith

theorem defect_eq_zero (A : System Data) (x : Data → ℝ)
    (hJ : A.J.defect x x = 0) (hF : A.F.defect x x = 0) :
    (attachment A).defect x x = 0 := by
  have h := defect_le A x
  have hn := (attachment A).defect_nonneg x x
  rw [hJ, hF] at h
  linarith

/-- A completed component records precisely its payload--seed edge in
the derived relation; the global anchor excludes every other edge. -/
theorem pairs_eq_singleton_of_completion (A : System Data) {p c b₀ b₁ : Data}
    (h : Completion A p c b₀ b₁) : (attachment A).pairs = {(p, c)} := by
  have hp : (p, c) ∈ (attachment A).pairs := (mem_attachment A p c).mpr
    ⟨h.payload_mem, h.seed_mem, b₀, h.J_payload, h.F_seed⟩
  exact Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hp, fun q hq => Finset.card_le_one.mp (card_pairs_le_one A) q hq (p, c) hp⟩

theorem weight_eq_of_completion (A : System Data) {p c b₀ b₁ : Data}
    (h : Completion A p c b₀ b₁) (x : Data → ℝ) :
    (attachment A).weight x x = x p * x c := by
  unfold PartialMatching.weight
  rw [pairs_eq_singleton_of_completion A h]
  simp

/-- Zero physical J/F defect forces every nonzero payload to have its
actual derived seed partner. -/
theorem payload_has_partner_of_zero (A : System Data) (x : Data → ℝ)
    (hJ : A.J.defect x x = 0) (hF : A.F.defect x x = 0)
    (p : Data) (hp : p ∈ A.payload) (hxp : x p ≠ 0) :
    ∃ c, (p, c) ∈ (attachment A).pairs ∧ x p = x c := by
  have hz := defect_eq_zero A x hJ hF
  have hm := (attachment A).left_matched_of_nonzero x x hz p hp hxp
  obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hm
  have hpair : (p, q.2) ∈ (attachment A).pairs := by simpa only [← hqp] using hq
  exact ⟨q.2, hpair, ((attachment A).defect_eq_zero_iff x x).mp hz |>.1 _ hpair⟩

theorem seed_has_partner_of_zero (A : System Data) (x : Data → ℝ)
    (hJ : A.J.defect x x = 0) (hF : A.F.defect x x = 0)
    (c : Data) (hc : c ∈ A.seeds) (hxc : x c ≠ 0) :
    ∃ p, (p, c) ∈ (attachment A).pairs ∧ x p = x c := by
  have hz := defect_eq_zero A x hJ hF
  have hm := (attachment A).right_matched_of_nonzero x x hz c hc hxc
  obtain ⟨q, hq, hqc⟩ := Finset.mem_image.mp hm
  have hpair : (q.1, c) ∈ (attachment A).pairs := by simpa only [← hqc] using hq
  exact ⟨q.1, hpair, ((attachment A).defect_eq_zero_iff x x).mp hz |>.1 _ hpair⟩

end TuranUniversality.StructuralThree.PhaseAttachment
