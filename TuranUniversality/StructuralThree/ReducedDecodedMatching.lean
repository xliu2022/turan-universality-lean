module

public import TuranUniversality.StructuralThree.DecodedMatchingRules
public import TuranUniversality.StructuralThree.DecodedModelNormalization

@[expose] public section

/-! # Concrete matching consequences on the actual reduced support

The finite reducer supplies the pair guards required by the concrete fork
and anchor rules. Thus these consequences need no extra shadow-coverage
assumption on positive-weight data. For a protected terminal, the weight
used here is the pooled coarse weight; the expanded inner endpoints are
not asserted to cover each other.
-/

namespace TuranUniversality.StructuralThree.ReducedDecodedMatching

open DecodedGuardedPatterns DecodedMatchingRules

universe u v w t s
variable {Roots : Type u} {Data : Type v} {C : Type w} {Kind : Type t} {Block : Type s}
  [DecidableEq Roots] [DecidableEq Data] [DecidableEq C]
  [DecidableEq Kind] [DecidableEq Block] [Fintype Data] [Fintype Kind]
  {P : RGraph C 3} {E : Kind → Finset (Finset Roots)} {payload : Kind}
  {block : Roots → Block} {L : Finset (Pattern Kind Block)}
  {G J : RGraph (Roots ⊕ Data) 3} {U : Finset Data}

/-- A fork prohibition gives actual unique neighbours in the reduced
positive support. The two relation edges supply the other pair guards. -/
theorem matching_right_unique_of_reduced
    (h : DecodedModelNormalization.IsModel P E payload block L G J U)
    (x : Roots ⊕ Data → ℝ)
    (hred : FiniteDecoratedReduction.Reduced G RootedRandomReduction.dataVertices x)
    (source target : Kind) (b : Block)
    (hmem : matchingFork source target b ∈ L)
    (a c d : Data)
    (hs : GuardedRootCode.candidates E G a = {source})
    (hc : GuardedRootCode.candidates E G c = {target})
    (hd : GuardedRootCode.candidates E G d = {target})
    (hac : Relation block G b a c) (had : Relation block G b a d)
    (hxc : 0 < x (Sum.inr c)) (hxd : 0 < x (Sum.inr d)) : c = d := by
  apply DecodedMatchingRules.matching_right_unique E block L G J source target b
    hmem h.rules a c d hs hc hd hac had
  exact (RootedRandomReduction.reduced_iff_shadow G h.endpoint.outer x).mp hred
    c d hxc hxd

/-- In the actual reduced support there is at most one positive
payload--phase anchor edge of the specified declared type pair. -/
theorem anchor_pair_unique_of_reduced
    (h : DecodedModelNormalization.IsModel P E payload block L G J U)
    (x : Roots ⊕ Data → ℝ)
    (hred : FiniteDecoratedReduction.Reduced G RootedRandomReduction.dataVertices x)
    (phase : Kind) (b : Block) (hkind : payload ≠ phase)
    (hsource : matchingFork payload phase b ∈ L)
    (htarget : matchingFork phase payload b ∈ L)
    (hanchor : singleAnchor payload phase b ∈ L)
    (p c q d : Data)
    (hp : GuardedRootCode.candidates E G p = {payload})
    (hc : GuardedRootCode.candidates E G c = {phase})
    (hq : GuardedRootCode.candidates E G q = {payload})
    (hd : GuardedRootCode.candidates E G d = {phase})
    (hpc : Relation block G b p c) (hqd : Relation block G b q d)
    (hxp : 0 < x (Sum.inr p)) (hxc : 0 < x (Sum.inr c))
    (hxq : 0 < x (Sum.inr q)) (hxd : 0 < x (Sum.inr d)) : p = q ∧ c = d := by
  have hpos : ∀ a ∈ ({p, c, q, d} : Finset Data), 0 < x (Sum.inr a) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> assumption
  apply DecodedMatchingRules.anchor_pair_unique E block L G J payload phase b hkind
    hsource htarget hanchor h.rules p c q d hp hc hq hd hpc hqd
  intro a ha a' ha' hne
  exact (RootedRandomReduction.reduced_iff_shadow G h.endpoint.outer x).mp hred
    a a' (hpos a ha) (hpos a' ha') hne

end TuranUniversality.StructuralThree.ReducedDecodedMatching
