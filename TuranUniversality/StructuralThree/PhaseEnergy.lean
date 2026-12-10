module

public import TuranUniversality.StructuralThree.PhaseCompletion
public import TuranUniversality.StructuralThree.PhasePathEnergy

@[expose] public section

/-! # Actual phase defects force completion below the cubic threshold

Present matching pairs contribute their real squared errors; every absent
required incidence contributes the actual endpoint square. The auxiliary
ground graph is built from exactly those terms, so a missing incidence in the
marked component is controlled by the physical defect, without an assumed
energy certificate or an assumed completed four-vertex set.
-/

namespace TuranUniversality.StructuralThree.PhaseEnergy

open Weighted PhaseRelations PhaseCompletion PhasePathEnergy
open scoped BigOperators

universe u
variable {Data : Type u} [DecidableEq Data]

set_option backward.isDefEq.respectTransparency false

def groundedWeight (x : Data → ℝ) : Option Data → ℝ := fun a => a.elim 0 x

omit [DecidableEq Data] in
@[simp] theorem groundedWeight_none (x : Data → ℝ) : groundedWeight x none = 0 := rfl
omit [DecidableEq Data] in
@[simp] theorem groundedWeight_some (x : Data → ℝ) (a : Data) : groundedWeight x (some a) = x a := rfl

namespace Matching

variable {D : Type*} [DecidableEq D] {U V : Finset D}

def presentGroundEdges (P : PartialMatching U V) : Finset (Sym2 (Option D)) :=
  P.pairs.image fun p => s(some p.1, some p.2)

def leftGroundEdges (P : PartialMatching U V) : Finset (Sym2 (Option D)) :=
  (U \ P.leftMatched).image fun a => s(some a, none)

def rightGroundEdges (P : PartialMatching U V) : Finset (Sym2 (Option D)) :=
  (V \ P.rightMatched).image fun a => s(some a, none)

def groundEdges (P : PartialMatching U V) : Finset (Sym2 (Option D)) :=
  ((presentGroundEdges P) ∪ (leftGroundEdges P)) ∪ (rightGroundEdges P)

theorem present_mem_groundEdges (P : PartialMatching U V) {a b : D} (hp : (a, b) ∈ P.pairs) :
    s(some a, some b) ∈ (groundEdges P) :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(a, b), hp, rfl⟩))

theorem missing_left_mem_groundEdges (P : PartialMatching U V) {a : D}
    (ha : a ∈ U) (hmiss : ¬ ∃ b, (a, b) ∈ P.pairs) : s(some a, none) ∈ (groundEdges P) := by
  apply Finset.mem_union_left
  apply Finset.mem_union_right
  apply Finset.mem_image.mpr
  refine ⟨a, Finset.mem_sdiff.mpr ⟨ha, ?_⟩, rfl⟩
  intro hmatched
  obtain ⟨p, hp, hpa⟩ := Finset.mem_image.mp hmatched
  exact hmiss ⟨p.2, by simpa only [← hpa] using hp⟩

theorem missing_right_mem_groundEdges (P : PartialMatching U V) {b : D}
    (hb : b ∈ V) (hmiss : ¬ ∃ a, (a, b) ∈ P.pairs) : s(some b, none) ∈ (groundEdges P) := by
  apply Finset.mem_union_right
  apply Finset.mem_image.mpr
  refine ⟨b, Finset.mem_sdiff.mpr ⟨hb, ?_⟩, rfl⟩
  intro hmatched
  obtain ⟨p, hp, hpb⟩ := Finset.mem_image.mp hmatched
  exact hmiss ⟨p.1, by simpa only [← hpb] using hp⟩

theorem presentGroundEdges_energy (P : PartialMatching U V) (hUV : Disjoint U V) (x : D → ℝ) :
    (∑ e ∈ (presentGroundEdges P), pairEnergy (groundedWeight x) e) =
      ∑ p ∈ P.pairs, (x p.1 - x p.2) ^ 2 := by
  unfold presentGroundEdges
  rw [Finset.sum_image]
  · simp
  · intro p hp q hq heq
    rcases Sym2.eq_iff.mp heq with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact Prod.ext (Option.some.inj hl) (Option.some.inj hr)
    · exact False.elim ((pair_endpoints_ne hUV (P.left_mem p hp) (P.right_mem q hq))
        (Option.some.inj hl))

theorem leftGroundEdges_energy (P : PartialMatching U V) (x : D → ℝ) :
    (∑ e ∈ (leftGroundEdges P), pairEnergy (groundedWeight x) e) =
      ∑ a ∈ U \ P.leftMatched, (x a) ^ 2 := by
  unfold leftGroundEdges
  rw [Finset.sum_image]
  · simp
  · intro a ha b hb heq
    rcases Sym2.eq_iff.mp heq with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact Option.some.inj hl
    · cases hl

theorem rightGroundEdges_energy (P : PartialMatching U V) (x : D → ℝ) :
    (∑ e ∈ (rightGroundEdges P), pairEnergy (groundedWeight x) e) =
      ∑ a ∈ V \ P.rightMatched, (x a) ^ 2 := by
  unfold rightGroundEdges
  rw [Finset.sum_image]
  · simp
  · intro a ha b hb heq
    rcases Sym2.eq_iff.mp heq with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact Option.some.inj hl
    · cases hl

/-- Parallel incidences and coincident ground edges are charged at most
once in the simple graph and retain all their charges in the defect. -/
theorem groundEdges_energy_le (P : PartialMatching U V) (hUV : Disjoint U V) (x : D → ℝ) :
    (∑ e ∈ (groundEdges P), pairEnergy (groundedWeight x) e) ≤ P.defect x x := by
  have h1 := nonneg_sum_union_le (presentGroundEdges P) (leftGroundEdges P)
    (pairEnergy (groundedWeight x)) (pairEnergy_nonneg _)
  have h2 := nonneg_sum_union_le ((presentGroundEdges P) ∪ (leftGroundEdges P)) (rightGroundEdges P)
    (pairEnergy (groundedWeight x)) (pairEnergy_nonneg _)
  rw [presentGroundEdges_energy P hUV, leftGroundEdges_energy P] at h1
  rw [rightGroundEdges_energy P] at h2
  change (∑ e ∈ (groundEdges P), pairEnergy (groundedWeight x) e) ≤ _ at h2
  unfold Weighted.PartialMatching.defect
  linarith

end Matching

def groundEdges (A : System Data) : Finset (Sym2 (Option Data)) :=
  (Matching.groundEdges A.J ∪ Matching.groundEdges A.F) ∪ Matching.groundEdges A.G

def groundGraph (A : System Data) : SimpleGraph (Option Data) :=
  SimpleGraph.fromEdgeSet (groundEdges A : Set (Sym2 (Option Data)))

theorem J_groundEdges_subset (A : System Data) : Matching.groundEdges A.J ⊆ groundEdges A :=
  Finset.subset_union_left.trans Finset.subset_union_left

theorem F_groundEdges_subset (A : System Data) : Matching.groundEdges A.F ⊆ groundEdges A :=
  Finset.subset_union_right.trans Finset.subset_union_left

theorem G_groundEdges_subset (A : System Data) : Matching.groundEdges A.G ⊆ groundEdges A :=
  Finset.subset_union_right

theorem groundEdges_energy_le (A : System Data) (x : Data → ℝ) :
    (∑ e ∈ groundEdges A, pairEnergy (groundedWeight x) e) ≤ A.defect x := by
  have h₁ := nonneg_sum_union_le (Matching.groundEdges A.J) (Matching.groundEdges A.F)
    (pairEnergy (groundedWeight x)) (pairEnergy_nonneg _)
  have h₂ := nonneg_sum_union_le (Matching.groundEdges A.J ∪ Matching.groundEdges A.F)
    (Matching.groundEdges A.G) (pairEnergy (groundedWeight x)) (pairEnergy_nonneg _)
  have hJ := Matching.groundEdges_energy_le A.J A.disjoint x
  have hF := Matching.groundEdges_energy_le A.F A.disjoint x
  have hG := Matching.groundEdges_energy_le A.G A.disjoint x
  change (∑ e ∈ groundEdges A, pairEnergy (groundedWeight x) e) ≤ _ at h₂
  unfold System.defect
  linarith

theorem neighbor_ne (A : System Data) {a b : Data} (h : A.Neighbor a b) : a ≠ b := by
  rcases (A.neighbor_iff a b).mp h with h | h | h | h | h | h
  · exact A.source_ne_port (A.J.left_mem _ h) (A.J.right_mem _ h)
  · exact (A.source_ne_port (A.J.left_mem _ h) (A.J.right_mem _ h)).symm
  · exact A.source_ne_port (A.F.left_mem _ h) (A.F.right_mem _ h)
  · exact (A.source_ne_port (A.F.left_mem _ h) (A.F.right_mem _ h)).symm
  · exact A.source_ne_port (A.G.left_mem _ h) (A.G.right_mem _ h)
  · exact (A.source_ne_port (A.G.left_mem _ h) (A.G.right_mem _ h)).symm

theorem neighbor_groundAdj (A : System Data) {a b : Data} (h : A.Neighbor a b) :
    (groundGraph A).Adj (some a) (some b) := by
  apply (SimpleGraph.fromEdgeSet_adj _).mpr
  constructor
  · change s(some a, some b) ∈ groundEdges A
    rcases (A.neighbor_iff a b).mp h with h | h | h | h | h | h
    · exact J_groundEdges_subset A (Matching.present_mem_groundEdges A.J h)
    · rw [Sym2.eq_swap]
      exact J_groundEdges_subset A (Matching.present_mem_groundEdges A.J h)
    · exact F_groundEdges_subset A (Matching.present_mem_groundEdges A.F h)
    · rw [Sym2.eq_swap]
      exact F_groundEdges_subset A (Matching.present_mem_groundEdges A.F h)
    · exact G_groundEdges_subset A (Matching.present_mem_groundEdges A.G h)
    · rw [Sym2.eq_swap]
      exact G_groundEdges_subset A (Matching.present_mem_groundEdges A.G h)
  · exact fun hab => neighbor_ne A h (Option.some.inj hab)

theorem connected_groundReachable (A : System Data) {a b : Data}
    (h : A.Connected a b) : (groundGraph A).Reachable (some a) (some b) := by
  apply (SimpleGraph.reachable_iff_reflTransGen _ _).mpr
  induction h with
  | refl => exact .refl
  | tail _ hn ih => exact ih.tail (neighbor_groundAdj A hn)

/-- Failure of actual indexed completeness supplies an actual path to
the ground vertex, not a separate witness assumption. -/
theorem not_closed_groundReachable (A : System Data) (a : Data) (h : ¬ A.ClosedAt a) :
    (groundGraph A).Reachable (some a) none := by
  classical
  have hmissing : ∃ b, A.Connected a b ∧ s(some b, none) ∈ groundEdges A := by
    by_contra hnot
    apply h
    intro b hb
    have hn : s(some b, none) ∉ groundEdges A := fun he => hnot ⟨b, hb, he⟩
    constructor
    · intro hx
      refine ⟨?_, ?_, ?_⟩
      · by_contra hmiss
        exact hn (J_groundEdges_subset A (Matching.missing_left_mem_groundEdges A.J hx hmiss))
      · by_contra hmiss
        exact hn (F_groundEdges_subset A (Matching.missing_left_mem_groundEdges A.F hx hmiss))
      · by_contra hmiss
        exact hn (G_groundEdges_subset A (Matching.missing_left_mem_groundEdges A.G hx hmiss))
    · intro hy
      refine ⟨?_, ?_, ?_⟩
      · by_contra hmiss
        exact hn (J_groundEdges_subset A (Matching.missing_right_mem_groundEdges A.J hy hmiss))
      · by_contra hmiss
        exact hn (F_groundEdges_subset A (Matching.missing_right_mem_groundEdges A.F hy hmiss))
      · by_contra hmiss
        exact hn (G_groundEdges_subset A (Matching.missing_right_mem_groundEdges A.G hy hmiss))
  obtain ⟨b, hb, hedge⟩ := hmissing
  have hadj : (groundGraph A).Adj (some b) none :=
    (SimpleGraph.fromEdgeSet_adj _).mpr ⟨hedge, by simp⟩
  exact (connected_groundReachable A hb).trans hadj.reachable

/-- Actual matching defects control every marked open phase component. -/
theorem open_grounded_bound [Fintype Data] (A : System Data)
    (x : Data → ℝ) (hx : ∀ d, 0 ≤ x d) (a : Data) (hopen : ¬ A.ClosedAt a) :
    (x a) ^ 3 ≤ 4 * (∑ d, x d) * A.defect x := by
  have h := graph_grounded_bound (groundGraph A) (groundEdges A)
    (fun v w hvw => ((SimpleGraph.fromEdgeSet_adj _).mp hvw).1)
    (groundedWeight x) (by intro v; cases v <;> simp [hx]) (some a) none rfl
    (not_closed_groundReachable A a hopen)
  have hsum : (∑ v : Option Data, groundedWeight x v) = ∑ d, x d := by
    simp [Fintype.sum_option]
  rw [hsum, groundedWeight_some] at h
  have hm : 0 ≤ 4 * (∑ d, x d) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun d _ => hx d)
  exact h.trans (mul_le_mul_of_nonneg_left (groundEdges_energy_le A x) hm)

/-- The manuscript's cubic threshold forces every required J/F/G
incidence in the actual marked component to be present. -/
theorem closed_of_small_defect [Fintype Data] (A : System Data)
    (x : Data → ℝ) (hx : ∀ d, 0 ≤ x d) (p : Data) (hp : 0 < x p)
    (v : ℝ) (hmass : (∑ d, x d) ≤ v)
    (hsmall : A.defect x < (x p) ^ 3 / (8 * v)) : A.ClosedAt p := by
  have hpv : x p ≤ v :=
    (Finset.single_le_sum (fun d _ => hx d) (Finset.mem_univ p)).trans hmass
  have hv : 0 < v := hp.trans_le hpv
  have hmul := (lt_div_iff₀ (show 0 < 8 * v by positivity)).mp hsmall
  by_contra hopen
  have hbound := (open_grounded_bound A x hx p hopen).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass (by norm_num))
      (A.defect_nonneg x))
  have hnonneg := mul_nonneg hv.le (A.defect_nonneg x)
  nlinarith

/-- A single actual present incidence square is part of its defect. -/
theorem present_square_le_defect {U V : Finset Data} (P : PartialMatching U V)
    (x : Data → ℝ) {a b : Data} (hab : (a, b) ∈ P.pairs) :
    (x a - x b) ^ 2 ≤ P.defect x x := by
  have h := Finset.single_le_sum (s := P.pairs)
    (f := fun q => (x q.1 - x q.2) ^ 2) (fun q _ => sq_nonneg _) hab
  have hl : 0 ≤ ∑ a ∈ U \ P.leftMatched, (x a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr : 0 ≤ ∑ b ∈ V \ P.rightMatched, (x b) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold PartialMatching.defect
  linarith

/-- In the actual completed component every vertex is at unit-path
distance at most two from the payload, with both errors charged to D. -/
theorem completion_square_distance (A : System Data) (x : Data → ℝ)
    {p c b₀ b₁ : Data} (C : Completion A p c b₀ b₁) (z : Data)
    (hz : A.Connected p z) : (x p - x z) ^ 2 ≤ 2 * A.defect x := by
  have hJ := present_square_le_defect A.J x C.J_payload
  have hF := present_square_le_defect A.F x C.F_payload
  have hc := present_square_le_defect A.F x C.F_seed
  have hnJ := A.J.defect_nonneg x x
  have hnF := A.F.defect_nonneg x x
  have hnG := A.G.defect_nonneg x x
  rcases (C.component z).mp hz with hzp | hzc | hzb₀ | hzb₁
  · rw [hzp]
    simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (A.defect_nonneg x)
  · rw [hzc]
    unfold System.defect
    nlinarith [sq_nonneg ((x p - x b₀) + (x c - x b₀))]
  · rw [hzb₀]
    unfold System.defect
    nlinarith
  · rw [hzb₁]
    unfold System.defect
    nlinarith

/-- The cubic threshold gives the paper's four-position completion and
the strict half-mass bound throughout the entire actual component. -/
theorem completion_of_small_defect [Fintype Data] (A : System Data)
    (x : Data → ℝ) (hx : ∀ d, 0 ≤ x d) (p : Data) (hp : p ∈ A.payload)
    (hxp : 0 < x p) (v : ℝ) (hmass : (∑ d, x d) ≤ v)
    (hsmall : A.defect x < (x p) ^ 3 / (8 * v)) :
    ∃ c b₀ b₁, Completion A p c b₀ b₁ ∧
      ∀ z, A.Connected p z → x p / 2 < x z := by
  have hclosed := closed_of_small_defect A x hx p hxp v hmass hsmall
  obtain ⟨c, b₀, b₁, C⟩ := exists_completion A p hp hclosed
  have hpv : x p ≤ v :=
    (Finset.single_le_sum (fun d _ => hx d) (Finset.mem_univ p)).trans hmass
  have hv : 0 < v := hxp.trans_le hpv
  have hmul := (lt_div_iff₀ (show 0 < 8 * v by positivity)).mp hsmall
  have hscale : 8 * x p * A.defect x ≤ 8 * v * A.defect x :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpv (by norm_num)) (A.defect_nonneg x)
  have hsquare : 8 * A.defect x < (x p) ^ 2 := by
    by_contra hnot
    have hbad := mul_le_mul_of_nonneg_left (le_of_not_gt hnot) hxp.le
    nlinarith
  refine ⟨c, b₀, b₁, C, ?_⟩
  intro z hz
  have hdist := completion_square_distance A x C z hz
  by_contra hnot
  have hlow : x z ≤ x p / 2 := le_of_not_gt hnot
  have hsq : (x p / 2) ^ 2 ≤ (x p - x z) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by linarith)).mpr (by linarith)
  nlinarith

end TuranUniversality.StructuralThree.PhaseEnergy
