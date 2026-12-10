module

public import TuranUniversality.StructuralThree.ClockedResultCorePalette
public import TuranUniversality.Density.WeightedVertexDeletion

@[expose] public section

/-! # Returning declared-support edits to the original terminal carrier

The actual declared support omits exactly the original ambiguity mass;
all other omitted data coordinates are zero.  An arbitrary original
template therefore incurs at most that mass when its induced edit bound
is returned to the full original carrier.  No canonical selection and
no extra structural hypothesis on the template are needed.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedResultEditTransfer

open scoped BigOperators Classical
open TuranUniversality.Computation ClockedFixedParameters ClockedCompletedUpper
  ClockedResultAmbiguity ClockedResultClosedCore ActualDeclaredNormalization

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

universe u
variable (p : Parameters) (β : BinaryWord) {Data : Type u} [Fintype Data] [DecidableEq Data]
  (R : ReductionResult p β (Data := Data))

def declaredEmbedding : p.Roots ⊕ Carrier p β R ↪ p.Roots ⊕ Data :=
  RootedDataEmbedding.embedding (toOriginal p β R)

theorem graph_eq_pullback :
    graph p β R = R.outerGraph.pullback (declaredEmbedding p β R) := by
  change graph p β R = R.outerGraph.pullback (RootedDataEmbedding.embedding (toOriginal p β R))
  rw [← RootedDataEmbedding.graph_eq_pullback]
  apply RGraph.ext
  ext e
  rw [graph_mem_original, RootedDataEmbedding.mem_graph]

theorem weight_pullback : R.terminal.weights ∘ declaredEmbedding p β R = originalDeclaredWeight p β R := by
  funext v
  cases v <;> rfl

theorem data_range_iff (a : Data) : a ∈ Set.range (toOriginal p β R) ↔
    0 < R.terminal.weights (.inr a) ∧
      (GuardedRootCode.candidates (codePairs p.scalar.codes) R.outerGraph a).card = 1 := by
  constructor
  · rintro ⟨d, rfl⟩
    refine ⟨(ProtectedReducedBridge.mem_dataSupport _ d.val.val).mp d.val.property, ?_⟩
    have hd := d.property
    rw [← RootedDataRestriction.candidates_outer, OrdinaryDecoratedSupport.candidates] at hd
    exact hd
  · rintro ⟨hpos, hcard⟩
    let a' : OrdinaryDecoratedSupport.Carrier R :=
      ⟨a, (ProtectedReducedBridge.mem_dataSupport _ a).mpr hpos⟩
    have hc : (GuardedRootCode.candidates (codePairs p.scalar.codes) (OrdinaryDecoratedSupport.graph R) a').card = 1 := by
      rw [← RootedDataRestriction.candidates_outer, OrdinaryDecoratedSupport.candidates]
      exact hcard
    exact ⟨⟨a', hc⟩, rfl⟩

theorem root_mem_range (r : p.Roots) : (.inl r : p.Roots ⊕ Data) ∈ Set.range (declaredEmbedding p β R) :=
  ⟨.inl r, rfl⟩

theorem inr_mem_range_iff (a : Data) :
    (.inr a : p.Roots ⊕ Data) ∈ Set.range (declaredEmbedding p β R) ↔ a ∈ Set.range (toOriginal p β R) := by
  constructor
  · rintro ⟨v, hv⟩
    cases v with
    | inl r => exact (Sum.inl_ne_inr hv).elim
    | inr d => exact ⟨d, Sum.inr.inj hv⟩
  · rintro ⟨d, rfl⟩
    exact ⟨.inr d, rfl⟩

theorem omitted_mass_eq_ambiguity :
    (∑ v ∈ Finset.univ.filter (fun v => v ∉ Set.range (declaredEmbedding p β R)), R.terminal.weights v) =
      ambiguity p β R := by
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  have hr : (∑ r : p.Roots,
      if (.inl r : p.Roots ⊕ Data) ∉ Set.range (declaredEmbedding p β R) then R.terminal.weights (.inl r) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro r _
    exact ite_eq_right (not_not.mpr (root_mem_range p β R r))
  rw [hr, zero_add, ambiguity_eq_original, ActualCandidateMass.ambiguous_eq, ActualCandidateMass.mass_eq_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [inr_mem_range_iff, data_range_iff]
  by_cases hpos : 0 < R.terminal.weights (.inr a)
  · simp only [hpos, true_and]
  · have hz : R.terminal.weights (.inr a) = 0 :=
      le_antisymm (le_of_not_gt hpos) (R.terminal.probability.1 (.inr a))
    simp only [hz, ite_self]

theorem pullback_symmDiff (G T : RGraph (p.Roots ⊕ Data) 3) :
    (G.edgeSymmDifference T).pullback (declaredEmbedding p β R) =
      (G.pullback (declaredEmbedding p β R)).edgeSymmDifference
        (T.pullback (declaredEmbedding p β R)) := by
  apply RGraph.ext
  ext e
  simp only [RGraph.mem_pullback, RGraph.edgeSymmDifference, Finset.mem_symmDiff]
  tauto

/-- Any polynomial loss incurred by omitting the actual declared support
is paid for by the original ambiguity mass. -/
theorem polynomial_le_pullback_add_ambiguity (G : RGraph (p.Roots ⊕ Data) 3) :
    G.edgePolynomial R.terminal.weights ≤
      (G.pullback (declaredEmbedding p β R)).edgePolynomial (originalDeclaredWeight p β R) +
        ambiguity p β R := by
  have h := G.edgePolynomial_le_pullback_add_mass (declaredEmbedding p β R)
    R.terminal.weights R.terminal.probability
  rwa [weight_pullback, omitted_mass_eq_ambiguity] at h

/-- The template is arbitrary on the entire original carrier.  Its edit
cost on the original weights is controlled by the literal induced edit
cost at the unnormalized original declared weights, plus ambiguity. -/
theorem edit_le_declared_add_ambiguity (T : RGraph (p.Roots ⊕ Data) 3) :
    (R.outerGraph.edgeSymmDifference T).edgePolynomial R.terminal.weights ≤
      ((graph p β R).edgeSymmDifference (T.pullback (declaredEmbedding p β R))).edgePolynomial
        (originalDeclaredWeight p β R) + ambiguity p β R := by
  have h := polynomial_le_pullback_add_ambiguity p β R (R.outerGraph.edgeSymmDifference T)
  rwa [pullback_symmDiff, ← graph_eq_pullback] at h

end TuranUniversality.StructuralThree.ClockedResultEditTransfer
