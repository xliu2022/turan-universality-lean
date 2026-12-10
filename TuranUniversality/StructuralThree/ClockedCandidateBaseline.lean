module

public import TuranUniversality.StructuralThree.ClockedNonhaltingRawAtoms
public import TuranUniversality.StructuralThree.BaselinePatternRealization
public import TuranUniversality.StructuralThree.ClockedBaselineProfile

@[expose] public section

/-! # The baseline role assignment in the unchanged original host

A uniquely declared vertex receives its actual physical kind. Every other
data vertex receives the neutral kind. This is a fixed function of the
original candidate sets, so normalization and the finite reduction laws
do not change the assignment.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedCandidateBaseline

open Weighted ClockedFixedParameters StructuralPhysicalTypes RootedGraphSplit
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

universe u v
variable (p : Parameters) {Data : Type u} [Fintype Data] [DecidableEq Data]

def kind (H : RGraph (p.Roots ⊕ Data) 3) (a : Data) : p.PhysicalKinds :=
  if h : ∃ k, GuardedRootCode.candidates (codePairs p.scalar.codes) H a = {k}
  then Classical.choose h else neutral (StructuralClockedMachine.terminal p.padding)

omit [Fintype Data] in
theorem kind_of_declared (H : RGraph (p.Roots ⊕ Data) 3) (a : Data) (k : p.PhysicalKinds)
    (h : GuardedRootCode.candidates (codePairs p.scalar.codes) H a = {k}) : kind p H a = k := by
  have he : ∃ k, GuardedRootCode.candidates (codePairs p.scalar.codes) H a = {k} := ⟨k,h⟩
  rw [kind,dite_eq_left he]
  exact Finset.singleton_inj.mp ((Classical.choose_spec he).symm.trans h)

omit [Fintype Data] in
theorem kind_of_ambiguous (H : RGraph (p.Roots ⊕ Data) 3) (a : Data)
    (h : (GuardedRootCode.candidates (codePairs p.scalar.codes) H a).card ≠ 1) :
    kind p H a = neutral (StructuralClockedMachine.terminal p.padding) := by
  apply dite_eq_right
  rintro ⟨k,hk⟩
  exact h (hk ▸ Finset.card_singleton k)

omit [Fintype Data] in
theorem kind_congr {Data' : Type v} [DecidableEq Data']
    (H : RGraph (p.Roots ⊕ Data) 3) (H' : RGraph (p.Roots ⊕ Data') 3)
    (a : Data) (a' : Data')
    (h : GuardedRootCode.candidates (codePairs p.scalar.codes) H a =
      GuardedRootCode.candidates (codePairs p.scalar.codes) H' a') : kind p H a = kind p H' a' := by
  unfold kind
  simp only [h]

omit [Fintype Data] in
theorem kind_outer (H : RGraph (p.Roots ⊕ Data) 3) : kind p (outer H) = kind p H := by
  funext a
  exact kind_congr p _ _ a a (RootedDataRestriction.candidates_outer _ _ _)

theorem kind_normalized (H : RGraph (p.Roots ⊕ Data) 3) :
    kind p (ClockedRawLaw.outerGraph p H) = kind p H := by
  funext a
  apply kind_congr
  simp only [ClockedRawLaw.outerGraph,DecodedPatternOperations.candidates_normalize,
    RootedDataRestriction.candidates_outer]

def role (H : RGraph (p.Roots ⊕ Data) 3) : p.Roots ⊕ Data → p.Roots ⊕ p.PhysicalKinds :=
  Sum.map id (kind p H)

def graph (H : RGraph (p.Roots ⊕ Data) 3) : RGraph (p.Roots ⊕ Data) 3 :=
  (SaturatedReservoirEdit.presentation p.scalar (kind p H)).graph

theorem graph_eq_pattern (H : RGraph (p.Roots ⊕ Data) 3) :
    graph p H = p.baselinePattern.graph (role p H) :=
  SaturatedReservoirEdit.graph_eq_pattern p.scalar (kind p H)

theorem graph_outer (H : RGraph (p.Roots ⊕ Data) 3) : graph p (outer H) = graph p H := by
  simp only [graph,kind_outer]

theorem graph_normalized (H : RGraph (p.Roots ⊕ Data) 3) :
    graph p (ClockedRawLaw.outerGraph p H) = graph p H := by
  simp only [graph,kind_normalized]

theorem graph_of_declared (H : RGraph (p.Roots ⊕ Data) 3) (k : Data → p.PhysicalKinds)
    (h : ∀ a,GuardedRootCode.candidates (codePairs p.scalar.codes) H a = {k a}) :
    graph p H = (SaturatedReservoirEdit.presentation p.scalar k).graph := by
  have he : kind p H = k := funext fun a => kind_of_declared p H a (k a) (h a)
  rw [graph,he]

theorem graph_restrict (H : RGraph (p.Roots ⊕ Data) 3) (S : Finset Data) :
    (graph p H).pullback (RootedDataRestriction.embedding S) =
      graph p (RootedDataRestriction.graph H S) := by
  have hk : ∀ a : S,kind p H a.val = kind p (RootedDataRestriction.graph H S) a := by
    intro a
    exact kind_congr p _ _ _ _ (RootedDataRestriction.candidates _ _ _ _).symm
  have hh := SaturatedReservoirEdit.graph_eq_inverseImage p.scalar
    (kind p (RootedDataRestriction.graph H S)) (kind p H) (Subtype.val : S → Data)
    hk Subtype.val_injective
  change (graph p H).inverseImage (Sum.map id Subtype.val) =
    graph p (RootedDataRestriction.graph H S) at hh
  rw [← hh]
  ext e
  simp only [RGraph.mem_pullback,RGraph.mem_inverseImage,Finset.map_eq_image,
    RootedDataRestriction.embedding]
  rfl

end TuranUniversality.StructuralThree.ClockedCandidateBaseline
