module

public import TuranUniversality.StructuralThree.ClockedResultClosedCore
public import TuranUniversality.StructuralThree.ClockedOptimizers

/-!
# The closed result comparison uses the original terminal coordinates

The canonical injection lands in actual original vertices.  Normalized
root and core coordinates differ from those original coordinates by the
single retained-mass factor.  The neutral reservoir is exactly the
corresponding original singleton candidate class divided by that factor.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedResultClosedCore

open scoped BigOperators
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  ClockedClosedCore CompletedProfile StructuralPhysicalTypes RootedGraphSplit
  ActualCandidatePartition ActualDeclaredNormalization ClockedResultAmbiguity
  PhysicalSubcoreExterior

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32000

universe u
variable (p : Parameters) (β : BinaryWord)
  {Data : Type u} [Fintype Data] [DecidableEq Data]
  (R : ReductionResult p β (Data := Data))
  (A : History p β) (phase : Bool) (a : Carrier p β R)
  (Q : Comparison p β R A phase a)

noncomputable def originalEmbedding : Core A ↪ Data :=
  ⟨fun i => toOriginal p β R (Q.embedding i), (toOriginal p β R).injective.comp Q.embedding.injective⟩

theorem original_embedding_declared (i : Core A) :
    GuardedRootCode.candidates (codePairs p.scalar.codes) R.outerGraph
      (originalEmbedding p β R A phase a Q i) = {(presentation p A phase).kind i} := by
  have h := candidates_declared (codePairs p.scalar.codes) (OrdinaryDecoratedSupport.graph R) (Q.embedding i)
  rw [← RootedDataRestriction.candidates_outer, OrdinaryDecoratedSupport.candidates] at h
  change GuardedRootCode.candidates (codePairs p.scalar.codes) R.outerGraph
    (originalEmbedding p β R A phase a Q i) = {declaredKind p β R (Q.embedding i)} at h
  rwa [Q.kind_eq] at h

theorem root_original_eq (hw : ambiguity p β R < 1) (r : p.Roots) :
    R.terminal.weights (.inl r) = (1 - ambiguity p β R) * root Q.weights r := by
  exact (ActualCandidateNormalization.retained_root (OrdinaryDecoratedSupport.rootWeight R)
    (ambiguity p β R) hw r).symm

theorem core_original_eq (hw : ambiguity p β R < 1) (i : Core A) :
    R.terminal.weights (.inr (originalEmbedding p β R A phase a Q i)) =
      (1 - ambiguity p β R) * core Q.weights i := by
  exact (ActualCandidateNormalization.retained_root
    (fun d : Carrier p β R => OrdinaryDecoratedSupport.dataWeight R d.val)
    (ambiguity p β R) hw (Q.embedding i)).symm

theorem neutral_original_eq (hw : ambiguity p β R < 1) :
    ActualCandidateMass.mass (codePairs p.scalar.codes) R.outerGraph
      (fun C => C = {neutral (StructuralClockedMachine.terminal p.padding)})
      (fun b => R.terminal.weights (.inr b)) =
      (1 - ambiguity p β R) * reservoir Q.weights (neutral (StructuralClockedMachine.terminal p.padding)) := by
  have h := ActualCandidateNormalization.retained_mass (codePairs p.scalar.codes)
    (OrdinaryDecoratedSupport.graph R) (neutral (StructuralClockedMachine.terminal p.padding))
    (OrdinaryDecoratedSupport.dataWeight R) (ambiguity p β R) hw
  rw [ActualCandidateMass.support] at h
  have htype : (typePartition (declaredKind p β R)).mass (dataWeight p β R)
      (neutral (StructuralClockedMachine.terminal p.padding)) =
      reservoir Q.weights (neutral (StructuralClockedMachine.terminal p.padding)) := by
    have he := congrFun Q.aggregate_eq (neutral (StructuralClockedMachine.terminal p.padding))
    rw [aggregate, ClockedOptimizers.neutral_core_mass_zero, zero_add] at he
    exact he.symm
  change (1 - ambiguity p β R) * (typePartition (declaredKind p β R)).mass (dataWeight p β R)
    (neutral (StructuralClockedMachine.terminal p.padding)) = _ at h
  rw [htype] at h
  exact h.symm

noncomputable def originalExteriorWeight : Data → ℝ :=
  outsideWeight (Finset.univ.image (originalEmbedding p β R A phase a Q))
    (fun b => R.terminal.weights (.inr b))

theorem originalExterior_nonneg : ∀ b, 0 ≤ originalExteriorWeight p β R A phase a Q b :=
  outsideWeight_nonneg _ _ (fun b => R.terminal.probability.1 (.inr b))

theorem originalExterior_mass_le_one : ∑ b, originalExteriorWeight p β R A phase a Q b ≤ 1 := by
  have hm := R.terminal.probability.2
  rw [Fintype.sum_sum_type] at hm
  have hr : 0 ≤ ∑ r, R.terminal.weights (.inl r) :=
    Finset.sum_nonneg fun r _ => R.terminal.probability.1 (.inl r)
  exact (outsideWeight_sum_le _ _ (fun b => R.terminal.probability.1 (.inr b))).trans (by linarith)

/-- No new weight is substituted here: even before normalization, every
original declared indexed coordinate outside the actual core is small. -/
theorem original_indexed_lt (hw : ambiguity p β R < 1) (ε : ℝ) (hε : 0 < ε)
    (hsmall : ∀ d k,
      GuardedRootCode.candidates (codePairs p.scalar.codes) (outer (graph p β R)) d = {k} →
      k ≠ neutral (StructuralClockedMachine.terminal p.padding) → Q.exteriorWeights d < ε)
    (b : Data) (k : p.PhysicalKinds)
    (hb : GuardedRootCode.candidates (codePairs p.scalar.codes) R.outerGraph b = {k})
    (hk : k ≠ neutral (StructuralClockedMachine.terminal p.padding)) :
    originalExteriorWeight p β R A phase a Q b < ε := by
  classical
  by_cases hcore : b ∈ Finset.univ.image (originalEmbedding p β R A phase a Q)
  · simpa only [originalExteriorWeight, outsideWeight, ite_eq_left hcore] using hε
  by_cases hpos : 0 < R.terminal.weights (.inr b)
  · let v : OrdinaryDecoratedSupport.Carrier R :=
      ⟨b, (ProtectedReducedBridge.mem_dataSupport _ b).mpr hpos⟩
    have hb' : GuardedRootCode.candidates (codePairs p.scalar.codes) (OrdinaryDecoratedSupport.graph R) v = {k} := by
      rw [← RootedDataRestriction.candidates_outer, OrdinaryDecoratedSupport.candidates]
      exact hb
    let d : Carrier p β R := ⟨v, by rw [hb', Finset.card_singleton]⟩
    have hdKind : declaredKind p β R d = k := Finset.singleton_inj.mp
      ((candidates_declared (codePairs p.scalar.codes) (OrdinaryDecoratedSupport.graph R) d).symm.trans hb')
    have hd : GuardedRootCode.candidates (codePairs p.scalar.codes) (outer (graph p β R)) d = {k} := by
      rw [graph_declared, hdKind]
    have hn : d ∉ Finset.univ.image Q.embedding := by
      intro h
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      apply hcore
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg (toOriginal p β R) hi⟩
    have hext : Q.exteriorWeights d = dataWeight p β R d := outsideWeight_of_notMem _ _ hn
    have hle : R.terminal.weights (.inr b) ≤ dataWeight p β R d := by
      change R.terminal.weights (.inr b) ≤ R.terminal.weights (.inr b) / (1 - ambiguity p β R)
      apply (le_div_iff₀ (sub_pos.mpr hw)).mpr
      nlinarith [mul_nonneg hpos.le (ambiguity_nonneg p β R)]
    have hl := hsmall d k hd hk
    rw [hext] at hl
    simpa only [originalExteriorWeight, outsideWeight, ite_eq_right hcore] using hle.trans_lt hl
  · simpa only [originalExteriorWeight, outsideWeight, ite_eq_right hcore] using
      (le_of_not_gt hpos).trans_lt hε

theorem original_indexed_square_le (hw : ambiguity p β R < 1) (ε : ℝ) (hε : 0 < ε)
    (hsmall : ∀ d k,
      GuardedRootCode.candidates (codePairs p.scalar.codes) (outer (graph p β R)) d = {k} →
      k ≠ neutral (StructuralClockedMachine.terminal p.padding) → Q.exteriorWeights d < ε)
    (I : Finset Data) (hI : ∀ b ∈ I, ∃ k : p.PhysicalKinds,
      GuardedRootCode.candidates (codePairs p.scalar.codes) R.outerGraph b = {k} ∧
        k ≠ neutral (StructuralClockedMachine.terminal p.padding)) :
    ∑ b ∈ I, (originalExteriorWeight p β R A phase a Q b)^2 ≤ ε := by
  have hx := originalExterior_nonneg p β R A phase a Q
  have hm : ∑ b ∈ I, originalExteriorWeight p β R A phase a Q b ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _ => hx b)).trans
      (originalExterior_mass_le_one p β R A phase a Q)
  calc
    _ ≤ ∑ b ∈ I, ε * originalExteriorWeight p β R A phase a Q b := by
      apply Finset.sum_le_sum
      intro b hb
      obtain ⟨k, hdecl, hk⟩ := hI b hb
      have hs := original_indexed_lt p β R A phase a Q hw ε hε hsmall b k hdecl hk
      nlinarith [mul_nonneg (sub_nonneg.mpr hs.le) (hx b)]
    _ = ε * (∑ b ∈ I, originalExteriorWeight p β R A phase a Q b) := (Finset.mul_sum _ _ _).symm
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hm hε.le
    _ = ε := mul_one _

end TuranUniversality.StructuralThree.ClockedResultClosedCore
