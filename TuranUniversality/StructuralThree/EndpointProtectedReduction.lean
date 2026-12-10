module

public import TuranUniversality.StructuralThree.EndpointPatternLegality
public import TuranUniversality.StructuralThree.ProtectedTerminalExpansion
public import TuranUniversality.StructuralThree.GuardedReducedSupport
public import TuranUniversality.StructuralThree.EndpointUnmarkedReduction

@[expose] public section

/-! # Protected reduction with weight-independent endpoint legality

The forbidden patterns in this module refer only to present edges. Their
legality does not disappear when a vertex weight is zero. We retain the entire
original inner graph, without deleting zero-product edges. Each terminal
coarse state is expanded on the original vertex set with exactly its coarse
score. The actual cloned outer graph is reduced after pooling its protected
set. Root weights and the normalized surviving inner payload are preserved.

The two finite pattern families are explicit parameters. Compiling the
manuscript's complete rooted/typed causal grammar into these families is not
asserted here.
-/

namespace TuranUniversality.StructuralThree.EndpointProtectedReduction

open EndpointPatternLegality

universe u v
variable {Roots : Type u} {Data : Type v}
  [DecidableEq Roots] [DecidableEq Data] [Fintype Roots] [Fintype Data]

/-- Every leaf is realized by an actual legal graph, including avoidance of
forbidden witnesses using zero-weight vertices. All model weights are
nonnegative probability weights. -/
theorem certificate_terminals
    (F : Finset (FiniteGraph 3)) (M : Finset MarkedOuterPattern)
    (G J : RGraph (Roots ⊕ Data) 3) (U : Finset Data)
    (x : Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)
    (ha : 0 < innerMass (U.image Sum.inr) x)
    (houter : RootShadow.IsOuter G)
    (hJ : ∀ e ∈ J.edges, e ⊆ U.image Sum.inr)
    (hU : ∀ p ∈ U, Sum.inr p ∈ InnerEndpoints.endpoints J)
    (hlegal : MixedLegal F M G J)
    (C : ProtectedRandomReduction.Certificate G RootedRandomReduction.dataVertices
      (U.image Sum.inr) (innerCoefficient J (U.image Sum.inr) x) x) :
    C.law.All (fun s =>
      let z := ProtectedWeightExpansion.weights x (U.image Sum.inr) s.1 s.2
      ∃ p ∈ U, s.1 = Sum.inr p ∧ ProbabilityWeights z ∧
        MixedLegal F M (GuardedRootClone.graph G U p) J ∧
        FiniteDecoratedReduction.Reduced (GuardedRootClone.graph G U p)
          RootedRandomReduction.dataVertices
          (RandomClone.weights z (U.image Sum.inr) (Sum.inr p)) ∧
        (∀ i : Roots, z (Sum.inl i) = x (Sum.inl i)) ∧
        (innerMass (U.image Sum.inr) z ≠ 0 →
          innerWeights (U.image Sum.inr) z = innerWeights (U.image Sum.inr) x) ∧
        (ProtectedPayloadGraph.union (GuardedRootClone.graph G U p) J).edgePolynomial z =
          ProtectedRandomReduction.terminalScore G
            (innerCoefficient J (U.image Sum.inr) x) s) := by
  apply (FiniteLaw.all_iff_forall_leaf _ _).mpr
  rintro ⟨c, y⟩ hs
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (C.origin.of_leaf hs).1
  have hp' : (Sum.inr p : Roots ⊕ Data) ∈ U.image Sum.inr :=
    Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hsingle := C.single_endpoint.of_leaf hs
  refine ⟨p, hp, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ProtectedWeightExpansion.probability x (U.image Sum.inr) (Sum.inr p) y
      hp' (ne_of_gt ha) (fun v _ => hx.1 v) (C.probability.of_leaf hs) hsingle
  · exact MixedLegal.clone_of_mem_endpoints F M G J U p hJ (hU p hp) hlegal
  · rw [ProtectedWeightExpansion.pooled_eq x (U.image Sum.inr) (Sum.inr p) y
      hp' (ne_of_gt ha) hsingle]
    exact GuardedReducedSupport.reduced_clone G houter U p y hsingle (C.reduced.of_leaf hs)
  · intro i
    rw [ProtectedWeightExpansion.weights_not_mem x (U.image Sum.inr)
      (Sum.inr p) y (by simp)]
    exact (C.outside.of_leaf hs) (Sum.inl i) (RootedRandomReduction.inl_not_mem_dataVertices i)
  · intro hm
    have hyp : y (Sum.inr p) ≠ 0 := by
      simpa only [ProtectedWeightExpansion.mass x (U.image Sum.inr) (Sum.inr p) y
        (ne_of_gt ha)] using hm
    exact ProtectedWeightExpansion.normalized_weights x (U.image Sum.inr)
      (Sum.inr p) y (ne_of_gt ha) hyp
  · exact ProtectedTerminalExpansion.actual_score G J x y U p hp (ne_of_gt ha) hJ hsingle

/-- A deterministic legal reduced presentation has at least the original
score. It uses the original vertex set and the entire unchanged inner graph.
Only the outer row and the weights change. -/
theorem exists_reduction
    (F : Finset (FiniteGraph 3)) (M : Finset MarkedOuterPattern)
    (G J : RGraph (Roots ⊕ Data) 3) (U : Finset Data)
    (x : Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)
    (ha : 0 < innerMass (U.image Sum.inr) x)
    (houter : RootShadow.IsOuter G)
    (hJ : ∀ e ∈ J.edges, e ⊆ U.image Sum.inr)
    (hU : ∀ p ∈ U, Sum.inr p ∈ InnerEndpoints.endpoints J)
    (hind : RandomClone.AtMostOne G (U.image Sum.inr))
    (hlegal : MixedLegal F M G J) :
    ∃ p ∈ U, ∃ z : Roots ⊕ Data → ℝ,
      ProbabilityWeights z ∧ MixedLegal F M (GuardedRootClone.graph G U p) J ∧
      FiniteDecoratedReduction.Reduced (GuardedRootClone.graph G U p)
        RootedRandomReduction.dataVertices (RandomClone.weights z (U.image Sum.inr) (Sum.inr p)) ∧
      (∀ i : Roots, z (Sum.inl i) = x (Sum.inl i)) ∧
      (innerMass (U.image Sum.inr) z ≠ 0 →
        innerWeights (U.image Sum.inr) z = innerWeights (U.image Sum.inr) x) ∧
      (ProtectedPayloadGraph.union G J).edgePolynomial x ≤
        (ProtectedPayloadGraph.union (GuardedRootClone.graph G U p) J).edgePolynomial z := by
  have hUD : U.image Sum.inr ⊆ (RootedRandomReduction.dataVertices : Finset (Roots ⊕ Data)) := by
    intro v hv
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
    exact RootedRandomReduction.inr_mem_dataVertices p
  obtain ⟨C, hinit⟩ := ProtectedRandomReduction.exists_certificate_with_inner
    G J RootedRandomReduction.dataVertices (U.image Sum.inr) hUD hind hJ x hx ha
  obtain ⟨s, hs, hge⟩ := C.law.exists_leaf_ge_expect
    (ProtectedRandomReduction.terminalScore G (innerCoefficient J (U.image Sum.inr) x))
  obtain ⟨p, hp, _, hz, hleg, hred, hroots, hnorm, hscore⟩ :=
    (certificate_terminals F M G J U x hx ha houter hJ hU hlegal C).of_leaf hs
  exact ⟨p, hp, _, hz, hleg, hred, hroots, hnorm, hinit.trans (hge.trans_eq hscore.symm)⟩

/-- It suffices to bound actual legal reduced models. Illegal coarse states
and positive-weight-only surrogate grammars do not occur in the premise. -/
theorem score_le_of_reduced_bound
    (F : Finset (FiniteGraph 3)) (M : Finset MarkedOuterPattern)
    (G J : RGraph (Roots ⊕ Data) 3) (U : Finset Data)
    (x : Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)
    (ha : 0 < innerMass (U.image Sum.inr) x)
    (houter : RootShadow.IsOuter G)
    (hJ : ∀ e ∈ J.edges, e ⊆ U.image Sum.inr)
    (hU : ∀ p ∈ U, Sum.inr p ∈ InnerEndpoints.endpoints J)
    (hind : RandomClone.AtMostOne G (U.image Sum.inr))
    (hlegal : MixedLegal F M G J) (B : ℝ)
    (hB : ∀ p ∈ U, ∀ z, ProbabilityWeights z →
      MixedLegal F M (GuardedRootClone.graph G U p) J →
      FiniteDecoratedReduction.Reduced (GuardedRootClone.graph G U p)
        RootedRandomReduction.dataVertices (RandomClone.weights z (U.image Sum.inr) (Sum.inr p)) →
      (ProtectedPayloadGraph.union (GuardedRootClone.graph G U p) J).edgePolynomial z ≤ B) :
    (ProtectedPayloadGraph.union G J).edgePolynomial x ≤ B := by
  obtain ⟨p, hp, z, hz, hleg, hred, _, _, hscore⟩ :=
    exists_reduction F M G J U x hx ha houter hJ hU hind hlegal
  exact hscore.trans (hB p hp z hz hleg hred)

/-- The finite protected reduction for every endpoint mass, including an
empty inner graph. The entire inner graph is unchanged. Reducedness is
checked on the actual outer graph, with the inner set pooled when present. -/
theorem exists_reduction_all_masses
    (F : Finset (FiniteGraph 3)) (M : Finset MarkedOuterPattern)
    (G J : RGraph (Roots ⊕ Data) 3) (U : Finset Data)
    (x : Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)
    (houter : RootShadow.IsOuter G)
    (hJ : ∀ e ∈ J.edges, e ⊆ U.image Sum.inr)
    (hU : ∀ p ∈ U, Sum.inr p ∈ InnerEndpoints.endpoints J)
    (hind : RandomClone.AtMostOne G (U.image Sum.inr))
    (hlegal : MixedLegal F M G J) :
    ∃ (H : RGraph (Roots ⊕ Data) 3) (z : Roots ⊕ Data → ℝ),
      RootShadow.IsOuter H ∧ RandomClone.AtMostOne H (U.image Sum.inr) ∧
      ProbabilityWeights z ∧ MixedLegal F M H J ∧
      (∀ i : Roots, z (Sum.inl i) = x (Sum.inl i)) ∧
      (innerMass (U.image Sum.inr) z ≠ 0 →
        innerWeights (U.image Sum.inr) z = innerWeights (U.image Sum.inr) x) ∧
      ((innerMass (U.image Sum.inr) z = 0 ∧
          FiniteDecoratedReduction.Reduced H RootedRandomReduction.dataVertices z) ∨
        ∃ p ∈ U, FiniteDecoratedReduction.Reduced H RootedRandomReduction.dataVertices
          (RandomClone.weights z (U.image Sum.inr) (Sum.inr p))) ∧
      (ProtectedPayloadGraph.union G J).edgePolynomial x ≤
        (ProtectedPayloadGraph.union H J).edgePolynomial z := by
  by_cases ha : innerMass (U.image Sum.inr) x = 0
  · obtain ⟨z, hz, hred, hroots, hzero, hleg, hscore⟩ :=
      EndpointUnmarkedReduction.exists_reduction F M G J U x hx hJ hind ha hlegal
    have hm : innerMass (U.image Sum.inr) z = 0 := Finset.sum_eq_zero hzero
    exact ⟨G, z, houter, hind, hz, hleg, hroots,
      fun h => False.elim (h hm), Or.inl ⟨hm, hred⟩, hscore⟩
  · have hpos : 0 < innerMass (U.image Sum.inr) x :=
      lt_of_le_of_ne (innerMass_nonneg _ x (fun v _ => hx.1 v)) (Ne.symm ha)
    obtain ⟨p, hp, z, hz, hleg, hred, hroots, hnorm, hscore⟩ :=
      exists_reduction F M G J U x hx hpos houter hJ hU hind hlegal
    exact ⟨GuardedRootClone.graph G U p, z,
      GuardedRootClone.graph_isOuter G houter U p,
      GuardedRootClone.graph_atMostOne G U p, hz, hleg, hroots, hnorm,
      Or.inr ⟨p, hp, hred⟩, hscore⟩

end TuranUniversality.StructuralThree.EndpointProtectedReduction
