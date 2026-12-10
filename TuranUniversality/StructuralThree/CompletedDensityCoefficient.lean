module

public import TuranUniversality.StructuralThree.CompletedOrdinaryLower
public import TuranUniversality.Density.FamilyVariational
public import Mathlib.Topology.Order.Monotone

/-! # The genuine inner-density coefficient in the completed lower bound

Finite hom-free inner templates approximate their ordinary density in
the proved variational formula. The completed score is continuous in
that coefficient. Its closed sublevel set therefore contains the genuine
supremum, without assuming an inner extremizer or an extremal template.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.CompletedDensityCoefficient

open Weighted CompletedProfile

set_option backward.isDefEq.respectTransparency false

universe u v w t c
variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]
  {Data : Type t} {Components : Type c}
  [Fintype Data] [DecidableEq Data] [Fintype Components]
  {S : ScalarData Roots Kinds Modules}

theorem score_le_density (P : SaturatedPresentation S Data Components) (o : Data) (payload : Kinds)
    (hkind : P.kind o = payload) (r s : Roots) (hrs : r ≠ s)
    (L : Finset (DecodedGuardedPatterns.Pattern Kinds (Option Modules)))
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (hfree : ∀ n : ℕ, ∀ K : RGraph
      (Roots ⊕ (Data ⊕ FiniteCompletedScore.Reservoir Kinds n)) 3,
      DecodedGuardedPatterns.Free (codePairs S.codes) S.rootBlock L
        (FiniteCompletedScore.presentation P n).graph K)
    {q : ℕ} (Q : RGraph (Fin q) 3) (hQ : Q.edges.Nonempty)
    (p : Coord Roots Data Kinds → ℝ) (hp : ProbabilityWeights p) :
    6 * score P o (turanDensity Q / 6) p ≤ familyTuranDensity
      (RootedStrictComplete.ordinaryFamily Q (codePairs S.codes) payload S.rootBlock L) := by
  let F : Finset (FiniteGraph 3) := {⟨q,Q⟩}
  let B := familyTuranDensity
    (RootedStrictComplete.ordinaryFamily Q (codePairs S.codes) payload S.rootBlock L)
  let T : Set ℝ := {z | 6 * score P o (z/6) p ≤ B}
  have hF : ∀ A ∈ F, A.2.edges.Nonempty := by
    intro A hA
    have : A = ⟨q,Q⟩ := Finset.mem_singleton.mp hA
    rw [this]
    exact hQ
  have hclosed : IsClosed T := by
    apply isClosed_le _ continuous_const
    unfold score
    fun_prop
  have hsub : familyWeightedValues F ⊆ T := by
    rintro z ⟨m, J, t, hJ, ht, rfl⟩
    have hm : 0 < m := by
      by_contra h
      have hm : m = 0 := by omega
      subst m
      have hh := ht.2
      simp at hh
    have hJ' : Q.HomFree J := by
      simpa only [F, familyHomFree_singleton] using hJ
    have hlow := CompletedOrdinaryLower.score_le_density P o payload hkind r s hrs L hpos hfree
      Q J ⟨0, hm⟩ hJ' t ht p hp
    change 6 * score P o (((Nat.factorial 3 : ℝ) * J.edgePolynomial t) / 6) p ≤ B
    have hk : ((Nat.factorial 3 : ℝ) * J.edgePolynomial t) / 6 = J.edgePolynomial t := by
      norm_num
    rw [hk]
    exact hlow
  have hsup := (closure_minimal hsub hclosed)
    (csSup_mem_closure ⟨0, zero_mem_familyWeightedValues F hF⟩ (familyWeightedValues_bddAbove F))
  have hd : turanDensity Q = sSup (familyWeightedValues F) := by
    simpa only [F, familyTuranDensity_singleton] using
      familyTuranDensity_eq_sSup_weighted F (by norm_num) hF
  change 6 * score P o (sSup (familyWeightedValues F)/6) p ≤ B at hsup
  rwa [← hd] at hsup

end TuranUniversality.StructuralThree.CompletedDensityCoefficient
