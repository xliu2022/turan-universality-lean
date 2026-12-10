module

public import TuranUniversality.StructuralThree.ActualZeroPooling
public import TuranUniversality.StructuralThree.ClockedUnifiedRawMargins
public import TuranUniversality.StructuralThree.ClockedInnerLimits

@[expose] public section

/-! # Near-extremal original exterior shadows have vanishing zero triples

The fixed clocked parameters supply both the genuine upper bound under
all original weight variations and uniform positive original root
weights.  No covered, declared, normalized, or saturated host hypothesis
is used in the resulting quantitative estimate or convergence theorem.
-/

namespace TuranUniversality.StructuralThree.ClockedZeroTriples

open scoped BigOperators Topology
open Filter TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  ActualShadowTriples ActualZeroPooling

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

noncomputable def rootFloor (p : Parameters) : ℝ := 15/(16*(Fintype.card p.Roots : ℝ))

theorem rootFloor_pos (p : Parameters) : 0 < rootFloor p := by
  have hq : (0:ℝ) < Fintype.card p.Roots := by
    exact_mod_cast p.thresholds.ambiguity.roots_pos
  exact div_pos (by norm_num) (mul_pos (by norm_num) hq)

noncomputable def tolerance (p : Parameters) (ε : ℝ) : ℝ :=
  min (ClockedUnifiedRawMargins.tolerance p) (ε*rootFloor p/4)

theorem tolerance_pos (p : Parameters) (ε : ℝ) (hε : 0 < ε) : 0 < tolerance p ε :=
  lt_min (ClockedUnifiedRawMargins.tolerance_pos p)
    (div_pos (mul_pos hε (rootFloor_pos p)) (by norm_num))

universe u v
variable (p : Parameters) (β : BinaryWord) (F : ℝ) (hmacro : p.scalar.macroMaximum ≤ F)
  (hbound : DecoratedUpperBound.{u} p β F)

include hmacro hbound in
/-- A bound on literal nonadjacency triples in the original exterior.
The factor is fixed independently of the graph's number of vertices. -/
theorem deficit_bound_of_near {Data : Type u} [Fintype Data] [DecidableEq Data]
    (H : RGraph (p.Roots ⊕ Data) 3) (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
    (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)
    (hnear : F-ClockedUnifiedRawMargins.tolerance p ≤ H.edgePolynomial x) :
    nontransitiveMass H (exterior H) (fun a => x (.inr a)) ≤
      2*(F-H.edgePolynomial x)/rootFloor p := by
  have hm := (ClockedUnifiedRawMargins.margins_of_near p H x β F hmacro hbound hH hx hnear).1
  have he : Sum.elim (fun r => x (.inl r)) (fun a => x (.inr a)) = x := by
    funext a
    cases a <;> rfl
  have hp : ProbabilityWeights (Sum.elim (fun r => x (.inl r)) (fun a => x (.inr a))) := by
    rw [he]
    exact hx
  have h := nontransitiveMass_le_deficit H (fun r => x (.inl r)) (exterior H)
    (exterior_disjoint H) (fun a => x (.inr a)) hp (rootFloor p) (rootFloor_pos p)
    (fun r => (hm r).le) F (fun w hw => ClockedGlobalUpper.rooted_score_le
      p β F hmacro hbound H hH w hw)
  simpa only [he] using h

include hmacro hbound in
theorem mass_lt_of_near {Data : Type u} [Fintype Data] [DecidableEq Data]
    (H : RGraph (p.Roots ⊕ Data) 3) (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
    (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)
    (ε : ℝ) (hε : 0 < ε) (hnear : F-tolerance p ε ≤ H.edgePolynomial x) :
    nontransitiveMass H (exterior H) (fun a => x (.inr a)) < ε := by
  have ht₁ : tolerance p ε ≤ ClockedUnifiedRawMargins.tolerance p := min_le_left _ _
  have ht₂ : tolerance p ε ≤ ε*rootFloor p/4 := min_le_right _ _
  have h := deficit_bound_of_near p β F hmacro hbound H hH x hx (by linarith)
  have hu : 2*(F-H.edgePolynomial x)/rootFloor p ≤ ε/2 := by
    apply (div_le_iff₀ (rootFloor_pos p)).mpr
    linarith
  exact (h.trans hu).trans_lt (by linarith)

variable {Index : Type v} {Data : Index → Type u}
  [∀ i, Fintype (Data i)] [∀ i, DecidableEq (Data i)]
  (H : ∀ i, RGraph (p.Roots ⊕ Data i) 3)
  (hH : ∀ i, RootedGraphPatterns.Free (p.rootedFamily β) (H i))
  (x : ∀ i, p.Roots ⊕ Data i → ℝ) (hx : ∀ i, ProbabilityWeights (x i))

include hmacro hbound hH hx in
theorem nontransitiveMass_tendsto_zero (l : Filter Index)
    (hscore : Tendsto (fun i => (H i).edgePolynomial (x i)) l (𝓝 F)) :
    Tendsto (fun i => nontransitiveMass (H i) (exterior (H i))
      (fun a => x i (.inr a))) l (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun i => ha.trans_le
      (nontransitiveMass_nonneg _ _ _ (fun a => (hx i).1 (.inr a)))
  · intro ε hε
    have ht : F-tolerance p ε < F := sub_lt_self F (tolerance_pos p ε hε)
    filter_upwards [(tendsto_order.mp hscore).1 _ ht] with i hi
    exact mass_lt_of_near p β F hmacro hbound (H i) (hH i) (x i) (hx i) ε hε hi.le

include hH hx in
/-- At the genuine ordinary halting density, every original near-extremal
sequence has vanishing zero-shadow nontransitivity in its unchanged
exterior vertex sets. -/
theorem nontransitiveMass_tendsto_zero_at_density (A : History p β) (l : Filter Index)
    (hscore : Tendsto (fun i => (H i).edgePolynomial (x i)) l
      (𝓝 (ClockedClosedCore.densityScore p β))) :
    Tendsto (fun i => nontransitiveMass (H i) (exterior (H i))
      (fun a => x i (.inr a))) l (𝓝 0) :=
  nontransitiveMass_tendsto_zero p β (ClockedClosedCore.densityScore p β)
    (ClockedClosedCore.macro_lt_densityScore p β A).le (ClockedInnerLimits.actual_density_bound p β A)
    H hH x hx l hscore

end TuranUniversality.StructuralThree.ClockedZeroTriples
