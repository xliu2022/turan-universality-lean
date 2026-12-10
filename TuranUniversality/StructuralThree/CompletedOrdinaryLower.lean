module

public import TuranUniversality.StructuralThree.FiniteCompletedScore
public import TuranUniversality.StructuralThree.PayloadSubstitutionLegality
public import TuranUniversality.Density.FamilyLower

/-!
# Completed physical scores give ordinary density lower bounds

Every finite reservoir approximation is followed by actual inner-graph
substitution.  The resulting graph is hom-free for the ordinary compiled
family. Taking the proved finite-reservoir limit gives the completed score
as an ordinary Turan-density lower bound.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.CompletedOrdinaryLower

open Weighted CompletedProfile DecodedGuardedPatterns Filter
open scoped BigOperators Topology

set_option backward.isDefEq.respectTransparency false

universe u v w t c a
variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]
  {Data : Type t} {Components : Type c} {Inner : Type a}
  [Fintype Data] [DecidableEq Data] [Fintype Components]
  [Fintype Inner] [DecidableEq Inner]
  {S : ScalarData Roots Kinds Modules}

variable (P : SaturatedPresentation S Data Components) (o : Data) (payload : Kinds)
  (hkind : P.kind o = payload) (r s : Roots) (hrs : r ≠ s)
  (L : Finset (Pattern Kinds (Option Modules)))
  (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
  (hfree : ∀ n : ℕ, ∀ K : RGraph (Roots ⊕ (Data ⊕ FiniteCompletedScore.Reservoir Kinds n)) 3,
    Free (codePairs S.codes) S.rootBlock L (FiniteCompletedScore.presentation P n).graph K)
  {q : ℕ} (Q : RGraph (Fin q) 3)
  (J : RGraph Inner 3) (i : Inner) (hJ : Q.HomFree J)
  (t : Inner → ℝ) (ht : ProbabilityWeights t)

local notation "F" => RootedStrictComplete.ordinaryFamily Q (codePairs S.codes) payload S.rootBlock L

include hkind hrs hpos hfree i hJ ht in
omit [Fintype Modules] in
theorem finite_score_le_density (n : ℕ) (hn : 0 < n)
    (p : Coord Roots Data Kinds → ℝ) (hp : ProbabilityWeights p) :
    6*((FiniteCompletedScore.presentation P n).graph.edgePolynomial (FiniteCompletedScore.weights n p) +
      J.edgePolynomial t * (core p o)^3) ≤ familyTuranDensity F := by
  have hq : 0 < Fintype.card Roots := Fintype.card_pos_iff.mpr ⟨r⟩
  let G := (FiniteCompletedScore.presentation P n).graph
  let o' : Data ⊕ FiniteCompletedScore.Reservoir Kinds n := Sum.inl o
  let x := Sum.elim (core p) (FiniteReservoirModel.weights n (reservoir p))
  have houter : RootShadow.IsOuter G := SaturatedReservoirExtension.isOuter P Prod.fst
  have hdecl (a : Data ⊕ FiniteCompletedScore.Reservoir Kinds n) :
      GuardedRootCode.candidates (codePairs S.codes) G a =
        {(FiniteCompletedScore.presentation P n).kind a} :=
    SaturatedPresentation.graph_declared _ hq a
  have hpay : payload ∈ GuardedRootCode.candidates (codePairs S.codes) G o' := by
    rw [hdecl]
    simpa only [FiniteCompletedScore.presentation, SaturatedReservoirExtension.kind_inl,
      o', hkind] using (Finset.mem_singleton_self payload)
  have hleg : ∀ a, (GuardedRootCode.candidates (codePairs S.codes) G a).Nonempty := by
    intro a
    rw [hdecl]
    exact Finset.singleton_nonempty _
  have hf := PayloadSubstitution.ordinary_homFree Q (codePairs S.codes) payload S.rootBlock L hpos
    G o' J i hJ houter r s hrs hpay hleg (hfree n _)
  have hx : ProbabilityWeights (Sum.elim (root p) x) :=
    FiniteCompletedScore.probability n hn p hp
  have hlow := familyTuranDensity_lower_of_homFree F (PayloadSubstitution.graph G o' J) hf
    (PayloadSubstitution.weights o' (root p) x t) (PayloadSubstitution.probability o' (root p) x t hx ht)
  rw [PayloadSubstitution.edgePolynomial G o' J houter (root p) x t ht.2] at hlow
  exact hlow

include hkind hrs hpos hfree i hJ ht in
/-- The completed value is a lower bound for the ordinary forbidden
family, using a genuine finite hom-free inner coefficient. -/
theorem score_le_density (p : Coord Roots Data Kinds → ℝ) (hp : ProbabilityWeights p) :
    6 * score P o (J.edgePolynomial t) p ≤ familyTuranDensity F := by
  have hlim := (tendsto_const_nhds (x := (6 : ℝ))).mul
    (FiniteCompletedScore.score_tendsto P o (J.edgePolynomial t) p)
  apply le_of_tendsto hlim
  exact Eventually.of_forall fun n => finite_score_le_density P o payload hkind r s hrs L hpos
    hfree Q J i hJ t ht (n+1) (Nat.succ_pos n) p hp

include hkind hrs hpos hfree i hJ ht in
/-- A real zero-defect core and a positive inner finite template force
strict excess over a positive macro probability profile. -/
theorem strict_of_zero_defect_core
    (φ : Data → ℝ) (hφ : ∀ a, 0 ≤ φ a) (ho : φ o = 1)
    (hzero : ∀ e, (P.relation e).defect φ = 0)
    (pstar : Roots ⊕ Kinds → ℝ) (hpstar : ProbabilityWeights pstar)
    (hstar : ∀ A, 0 < pstar (Sum.inr A)) (hκ : 0 < J.edgePolynomial t) :
    6 * S.jointPhi pstar < familyTuranDensity F := by
  obtain ⟨p, hp, hgain⟩ := exists_score_gt_macro P o φ hφ ho hzero pstar hpstar hstar
    (J.edgePolynomial t) hκ
  exact (mul_lt_mul_of_pos_left hgain (by norm_num)).trans_le
    (score_le_density P o payload hkind r s hrs L hpos hfree Q J i hJ t ht p hp)

end TuranUniversality.StructuralThree.CompletedOrdinaryLower
