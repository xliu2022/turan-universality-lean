module

public import TuranUniversality.StructuralThree.ClockedResultTemplateEdit
public import TuranUniversality.StructuralThree.ClockedNeutralAtom

/-!
# Every heavy original terminal atom is a canonical core or neutral atom

The threshold is compared with the original ambiguity mass and the proved
exterior cutoff.  Thus a representative sample cannot create an extra
macroscopic role by assigning a large mass to an exterior or ambiguous
vertex.  The resulting finite set and its cardinality are exact.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedResultClosedCore

open scoped BigOperators
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  ClockedClosedCore CompletedProfile StructuralPhysicalTypes RootedGraphSplit
  ClockedResultAmbiguity ClockedResultStability ActualCandidatePartition

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32000

universe u
variable (p : Parameters) (β : BinaryWord)
  {Data : Type u} [Fintype Data] [DecidableEq Data]
  (R : ReductionResult p β (Data := Data))

local notation "term" => StructuralClockedMachine.terminal p.padding
local notation "E" => codePairs p.scalar.codes

theorem original_declared (d : Carrier p β R) :
    GuardedRootCode.candidates E R.outerGraph (toOriginal p β R d) = {declaredKind p β R d} := by
  have h := candidates_declared E (OrdinaryDecoratedSupport.graph R) d
  rw [← RootedDataRestriction.candidates_outer,OrdinaryDecoratedSupport.candidates] at h
  exact h

theorem exists_declared_of_positive (b : Data) (k : p.PhysicalKinds)
    (hpos : 0 < R.terminal.weights (.inr b))
    (hb : GuardedRootCode.candidates E R.outerGraph b = {k}) :
    ∃ d : Carrier p β R, toOriginal p β R d = b ∧ declaredKind p β R d = k := by
  let v : OrdinaryDecoratedSupport.Carrier R :=
    ⟨b,(ProtectedReducedBridge.mem_dataSupport _ b).mpr hpos⟩
  have hv : GuardedRootCode.candidates E (OrdinaryDecoratedSupport.graph R) v = {k} := by
    rw [← RootedDataRestriction.candidates_outer,OrdinaryDecoratedSupport.candidates]
    exact hb
  let d : Carrier p β R := ⟨v,by rw [hv,Finset.card_singleton]⟩
  refine ⟨d,rfl,?_⟩
  exact Finset.singleton_inj.mp
    ((candidates_declared E (OrdinaryDecoratedSupport.graph R) d).symm.trans hv)

theorem original_weight_le_ambiguity (b : Data)
    (hb : (GuardedRootCode.candidates E R.outerGraph b).card ≠ 1) :
    R.terminal.weights (.inr b) ≤ ambiguity p β R := by
  rw [ambiguity_eq_original,ActualCandidateMass.ambiguous_eq]
  apply Finset.single_le_sum (fun d _ => R.terminal.probability.1 (.inr d))
  simp only [ActualCandidateMass.dataClass,Finset.mem_filter,Finset.mem_univ,true_and]
  exact hb

namespace Selection

variable {p β R} {A : History p β} (C : Selection p β R A) (hC : C.HasBounds)

include hC in
theorem heavy_mem_core_or_neutral (t : ℝ) (ht : 0 < t)
    (hamb : ambiguity p β R < t)
    (hsmall : densityScore p β - R.score <
      ClockedDeclaredMargins.gamma p * ClockedExteriorAtoms.threshold p t)
    (b : Data) (hb : t ≤ R.terminal.weights (.inr b)) :
    b ∈ Finset.univ.image C.originalEmbedding ∨
      GuardedRootCode.candidates (codePairs p.scalar.codes) R.outerGraph b =
        {neutral (StructuralClockedMachine.terminal p.padding)} := by
  classical
  have hcard : (GuardedRootCode.candidates (codePairs p.scalar.codes) R.outerGraph b).card = 1 := by
    by_contra hn
    exact (not_lt_of_ge hb) ((original_weight_le_ambiguity p β R b hn).trans_lt hamb)
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp hcard
  by_cases hn : k = neutral (StructuralClockedMachine.terminal p.padding)
  · exact Or.inr (hn ▸ hk)
  · apply Or.inl
    by_contra hcore
    have he := original_indexed_lt p β R A C.phase C.active C.comparison (C.retained hC)
      t ht (exterior_indexed_lt_of_deficit p β A R C hC t ht hsmall) b k hk hn
    change PhysicalSubcoreExterior.outsideWeight (Finset.univ.image C.originalEmbedding)
      (fun d => R.terminal.weights (.inr d)) b < t at he
    rw [PhysicalSubcoreExterior.outsideWeight_of_notMem _ _ hcore] at he
    exact (not_lt_of_ge hb) he

theorem core_ne_neutral (d : Carrier p β R)
    (hd : declaredKind p β R d = neutral (StructuralClockedMachine.terminal p.padding))
    (i : Core A) : C.originalEmbedding i ≠ toOriginal p β R d := by
  intro he
  have he' : C.comparison.embedding i = d := (toOriginal p β R).injective he
  have hk := C.comparison.kind_eq i
  rw [he',hd] at hk
  exact ClockedOptimizers.kind_ne_neutral p β A C.phase i hk.symm

/-- All named data roles are distinct actual original vertices. -/
noncomputable def namedDataEmbedding (d : Carrier p β R)
    (hd : declaredKind p β R d = neutral (StructuralClockedMachine.terminal p.padding)) :
    Core A ⊕ Unit ↪ Data where
  toFun := Sum.elim C.originalEmbedding (fun _ => toOriginal p β R d)
  inj' := by
    intro v w h
    cases v with
    | inl i =>
      cases w with
      | inl j => exact congrArg Sum.inl (C.originalEmbedding.injective h)
      | inr u => exact (C.core_ne_neutral d hd i h).elim
    | inr u =>
      cases w with
      | inl j => exact (C.core_ne_neutral d hd j h.symm).elim
      | inr v => exact congrArg Sum.inr (Subsingleton.elim u v)

noncomputable def heavyData (t : ℝ) : Finset Data :=
  Finset.univ.filter fun b => t ≤ R.terminal.weights (.inr b)

include hC in
theorem heavyData_eq (t : ℝ) (ht : 0 < t)
    (hamb : ambiguity p β R < t)
    (hsmall : densityScore p β - R.score <
      ClockedDeclaredMargins.gamma p * ClockedExteriorAtoms.threshold p t)
    (d : Carrier p β R)
    (hd : declaredKind p β R d = neutral (StructuralClockedMachine.terminal p.padding))
    (hcore : ∀ i,t ≤ R.terminal.weights (.inr (C.originalEmbedding i)))
    (hneut : t ≤ R.terminal.weights (.inr (toOriginal p β R d))) :
    heavyData (R := R) t = Finset.univ.image (C.namedDataEmbedding d hd) := by
  classical
  ext b
  constructor
  · intro hb
    have hb' := (Finset.mem_filter.mp hb).2
    rcases C.heavy_mem_core_or_neutral hC t ht hamb hsmall b hb' with hbcore | hbneut
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hbcore
      exact Finset.mem_image.mpr ⟨.inl i,Finset.mem_univ _,hi⟩
    · obtain ⟨d',hd',hkind⟩ := exists_declared_of_positive p β R b
        (neutral (StructuralClockedMachine.terminal p.padding)) (ht.trans_le hb') hbneut
      have he := ClockedNeutralAtom.declared_neutral_unique p β R d' d hkind hd
      exact Finset.mem_image.mpr ⟨.inr (),Finset.mem_univ _,by
        change toOriginal p β R d = b
        rwa [he] at hd'⟩
  · intro hb
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hb
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    cases v with
    | inl i => exact hcore i
    | inr u => exact hneut

include hC in
theorem heavyData_card (t : ℝ) (ht : 0 < t)
    (hamb : ambiguity p β R < t)
    (hsmall : densityScore p β - R.score <
      ClockedDeclaredMargins.gamma p * ClockedExteriorAtoms.threshold p t)
    (d : Carrier p β R)
    (hd : declaredKind p β R d = neutral (StructuralClockedMachine.terminal p.padding))
    (hcore : ∀ i,t ≤ R.terminal.weights (.inr (C.originalEmbedding i)))
    (hneut : t ≤ R.terminal.weights (.inr (toOriginal p β R d))) :
    (heavyData (R := R) t).card = Fintype.card (Core A) + 1 := by
  rw [C.heavyData_eq hC t ht hamb hsmall d hd hcore hneut,
    Finset.card_image_of_injective _ (C.namedDataEmbedding d hd).injective,Finset.card_univ]
  simp

end Selection
end TuranUniversality.StructuralThree.ClockedResultClosedCore
