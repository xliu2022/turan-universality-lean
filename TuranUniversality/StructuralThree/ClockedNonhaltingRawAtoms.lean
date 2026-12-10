module

public import TuranUniversality.StructuralThree.ClockedNonhaltingNearAtoms

@[expose] public section

/-! # Nonhalting indexed square mass in unchanged original hosts

The actual finite laws preserve each original coordinate in expectation.
Jensen's square inequality bounds the original indexed square sum by its
leaf expectation. The carrier-uniform geometric cutoff controls good
leaves, and the true score deficit controls the other leaves. Thus every
original rooted near-extremal sequence has vanishing indexed square mass,
with no coverage or declaration assumption on the original graphs.
-/

noncomputable section

open Filter Topology
open scoped BigOperators Classical

namespace TuranUniversality.StructuralThree.ClockedNonhaltingRawAtoms

open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  StructuralPhysicalTypes RootedGraphSplit ClockedResultAmbiguity

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

def indexed (p : Parameters) (C : Finset p.PhysicalKinds) : Prop :=
  ∃ k,C = {k} ∧ k ≠ neutral (StructuralClockedMachine.terminal p.padding)

universe u v
variable (p : Parameters) {Data : Type u} [Fintype Data] [DecidableEq Data]

def indexedSquares (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ) : ℝ :=
  ActualCandidateMass.mass (codePairs p.scalar.codes) H (indexed p) (fun a => (x (.inr a))^2)

theorem indexedSquares_nonneg (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ) :
    0 ≤ indexedSquares p H x := ActualCandidateMass.mass_nonneg _ _ _ _ (fun _ => sq_nonneg _)

theorem indexedSquares_le_one (H : RGraph (p.Roots ⊕ Data) 3)
    (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) : indexedSquares p H x ≤ 1 := by
  apply le_trans _ (ActualCandidateMass.mass_le_one (codePairs p.scalar.codes) H (indexed p) x hx)
  apply Finset.sum_le_sum
  intro a _
  have ha : x (.inr a) ≤ 1 := (Finset.single_le_sum (fun v _ => hx.1 v) (Finset.mem_univ (.inr a))).trans_eq hx.2
  nlinarith [hx.1 (.inr a)]

theorem indexedSquares_normalized (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ) :
    indexedSquares p (ClockedRawLaw.outerGraph p H) x = indexedSquares p H x :=
  ClockedRawAmbiguity.normalized_candidate_mass p H (fun v => (x v)^2) (indexed p)

theorem indexedSquares_le_expect {Outcome : Type v} (H : RGraph (p.Roots ⊕ Data) 3)
    (x : p.Roots ⊕ Data → ℝ) (μ : FiniteLaw Outcome) (y : Outcome → p.Roots ⊕ Data → ℝ)
    (hmean : ∀ v,μ.expect (fun a => y a v) = x v) :
    indexedSquares p H x ≤ μ.expect (fun a => indexedSquares p H (y a)) := by
  unfold indexedSquares ActualCandidateMass.mass
  rw [FiniteLaw.expect_sum]
  apply Finset.sum_le_sum
  intro a _
  have h := μ.square_expect_le (fun s => y s (.inr a))
  rwa [hmean] at h

theorem bound_of_law {Outcome : Type v} (H : RGraph (p.Roots ⊕ Data) 3)
    (x : p.Roots ⊕ Data → ℝ) (μ : FiniteLaw Outcome) (P : Outcome → ℝ)
    (y : Outcome → p.Roots ⊕ Data → ℝ)
    (hprob : μ.All (fun a => ProbabilityWeights (y a)))
    (hmean : ∀ v,μ.expect (fun a => y a v) = x v)
    (hscore : H.edgePolynomial x ≤ μ.expect P)
    (hupper : μ.All (fun a => P a ≤ p.scalar.macroMaximum))
    (ε η : ℝ) (hε : 0 ≤ ε) (hη : 0 < η)
    (hleaf : μ.All (fun a => p.scalar.macroMaximum-η ≤ P a → indexedSquares p H (y a) ≤ ε)) :
    indexedSquares p H x ≤ ε+(p.scalar.macroMaximum-H.edgePolynomial x)/η := by
  let Y := fun a => indexedSquares p H (y a)
  have hY : μ.All (fun a => 0 ≤ Y a ∧ Y a ≤ 1) :=
    hprob.imp fun a ha => ⟨indexedSquares_nonneg p H (y a),indexedSquares_le_one p H (y a) ha⟩
  have hgood : μ.All (fun a => p.scalar.macroMaximum-η ≤ P a → 0 ≤ Y a ∧ Y a ≤ ε) :=
    hleaf.imp fun a ha hp => ⟨indexedSquares_nonneg p H (y a),ha hp⟩
  exact (indexedSquares_le_expect p H x μ y hmean).trans
    (μ.category_expect_bounds_of_deficit P Y (H.edgePolynomial x) p.scalar.macroMaximum
      p.scalar.macroMaximum η 0 ε hη le_rfl hupper hscore (by norm_num) hε hY hgood).2

variable (β : BinaryWord) (hβ : ¬WordHalts β)

include hβ in
theorem result_bound (R : ReductionResult p β (Data := Data))
    (ε : ℝ) (hε : 0 < ε) (W : ℕ) (hW : 32/ε ≤ (W:ℝ))
    (hnear : p.scalar.macroMaximum-ClockedNonhaltingNearAtoms.threshold p ε W ≤ R.score) :
    indexedSquares p R.outerGraph R.terminal.weights ≤ ε := by
  apply ClockedNonhaltingNearAtoms.result_indexed_square_le p β hβ R ε hε W hW hnear
  intro a ha
  exact (Finset.mem_filter.mp ha).2

include hβ in
/-- An explicit original-coordinate estimate, valid for every legal raw
host and probability weighting, including zero inner mass. -/
theorem raw_bound (H : RGraph (p.Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
    (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)
    (ε : ℝ) (hε : 0 < ε) (W : ℕ) (hW : 32/ε ≤ (W:ℝ)) :
    indexedSquares p H x ≤ ε+(p.scalar.macroMaximum-H.edgePolynomial x)/
      ClockedNonhaltingNearAtoms.threshold p ε W := by
  by_cases hzero : innerMass ((endpointData H).image Sum.inr) x = 0
  · obtain ⟨c,C,hscore⟩ := ClockedUnmarkedLaw.exists_law p H x β hH hx hzero
    apply bound_of_law p H x C.law (ClockedRawLaw.outerGraph p H).edgePolynomial id
      C.probability C.mean_coordinate hscore
      (ClockedUnmarkedLaw.all_score_le p H x c C β hH hx hzero p.scalar.macroMaximum le_rfl
        (ClockedNonhaltingBounds.decorated p β hβ)) ε _ hε.le
      (ClockedNonhaltingNearAtoms.threshold_pos p ε hε W) ?_
    apply (FiniteLaw.all_iff_forall_leaf _ _).mpr
    intro y hy hnear
    have h := result_bound p β hβ (ClockedUnmarkedLaw.resultOfLeaf p H x c C β hH hx hzero y hy)
      ε hε W hW (by rwa [ClockedUnmarkedLaw.result_score])
    change indexedSquares p (ClockedRawLaw.outerGraph p H) y ≤ ε at h
    rwa [indexedSquares_normalized] at h
  · have ha : 0 < innerMass ((endpointData H).image Sum.inr) x :=
      lt_of_le_of_ne (innerMass_nonneg _ x (fun v _ => hx.1 v)) (Ne.symm hzero)
    obtain ⟨C,hscore⟩ := ClockedRawLaw.exists_law p H x β hH hx ha
    apply bound_of_law p H x C.law
      (ProtectedRandomReduction.terminalScore (ClockedRawLaw.outerGraph p H) (ClockedRawLaw.actualCoefficient p H x))
      Prod.snd C.probability C.mean_coordinate hscore
      (ClockedRawLaw.all_score_le p H x C β hH hx p.scalar.macroMaximum le_rfl
        (ClockedNonhaltingBounds.decorated p β hβ)) ε _ hε.le
      (ClockedNonhaltingNearAtoms.threshold_pos p ε hε W) ?_
    apply (FiniteLaw.all_iff_forall_leaf _ _).mpr
    intro s hs hnear
    have h := result_bound p β hβ (ClockedRawLaw.resultOfLeaf p H x C β hH hx s hs)
      ε hε W hW (by rwa [ClockedRawLaw.result_score])
    change indexedSquares p (ClockedRawLaw.outerGraph p H) s.2 ≤ ε at h
    rwa [indexedSquares_normalized] at h

include hβ in
/-- The threshold is independent of the number of original vertices. -/
theorem exists_deficit_threshold (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ,0 < δ ∧ ∀ (Data : Type u) [Fintype Data] [DecidableEq Data]
      (H : RGraph (p.Roots ⊕ Data) 3),RootedGraphPatterns.Free (p.rootedFamily β) H →
      ∀ x,ProbabilityWeights x → p.scalar.macroMaximum-δ ≤ H.edgePolynomial x →
        indexedSquares p H x < ε := by
  obtain ⟨W,hW⟩ := exists_nat_ge (32/(ε/2))
  let η := ClockedNonhaltingNearAtoms.threshold p (ε/2) W
  have hη : 0 < η := ClockedNonhaltingNearAtoms.threshold_pos p _ (half_pos hε) W
  refine ⟨η*ε/4,by positivity,?_⟩
  intro Data _ _ H hH x hx hnear
  have h := raw_bound p β hβ H hH x hx (ε/2) (half_pos hε) W hW
  have hd : (p.scalar.macroMaximum-H.edgePolynomial x)/η ≤ ε/4 := by
    apply (div_le_iff₀ hη).mpr
    linarith
  change indexedSquares p H x ≤ ε/2+(p.scalar.macroMaximum-H.edgePolynomial x)/η at h
  linarith

include hβ in
/-- Raw varying-carrier near-extremal sequences have vanishing actual
indexed square mass. All coordinates remain the original coordinates. -/
theorem indexedSquares_tendsto_zero {I : Type v} {X : I → Type u}
    [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]
    (H : ∀ i,RGraph (p.Roots ⊕ X i) 3)
    (hH : ∀ i,RootedGraphPatterns.Free (p.rootedFamily β) (H i))
    (x : ∀ i,p.Roots ⊕ X i → ℝ) (hx : ∀ i,ProbabilityWeights (x i))
    (l : Filter I) (hscore : Tendsto (fun i => (H i).edgePolynomial (x i)) l (𝓝 p.scalar.macroMaximum)) :
    Tendsto (fun i => indexedSquares p (H i) (x i)) l (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun i => ha.trans_le (indexedSquares_nonneg p (H i) (x i))
  · intro ε hε
    obtain ⟨δ,hδ,hd⟩ := exists_deficit_threshold.{u} p β hβ ε hε
    have ht := (tendsto_order.mp hscore).1 (p.scalar.macroMaximum-δ) (by linarith)
    exact ht.mono fun i hi => hd (X i) (H i) (hH i) (x i) (hx i) hi.le

end TuranUniversality.StructuralThree.ClockedNonhaltingRawAtoms
