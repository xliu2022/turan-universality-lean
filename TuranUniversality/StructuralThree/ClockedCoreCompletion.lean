module

public import TuranUniversality.StructuralThree.ClockedPhysicalCompletion
public import TuranUniversality.StructuralThree.PolynomialEdgeIdentification

/-!
# The completed actual core has exactly its canonical edge palette

The signed exterior identity determines all core edges, including every
one-root link bit.  No separate induced-embedding or palette assumption
is imposed on the original comparison.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.PhysicalSubcoreExterior

open scoped BigOperators
open Weighted

universe u v w
variable {Core : Type u} {Data : Type v} {Kinds : Type w}
  [Fintype Core] [DecidableEq Core] [Fintype Data] [DecidableEq Data]
  [Fintype Kinds] [DecidableEq Kinds]

omit [DecidableEq Core] [Fintype Data] [Fintype Kinds] [DecidableEq Kinds] in
theorem outside_pushWeights (f : Core ↪ Data) (x : Core → ℝ) :
    outsideWeight (Finset.univ.image f) (pushWeights f x) = 0 := by
  funext a
  by_cases ha : a ∈ Finset.univ.image f
  · simp [ha]
  · rw [outsideWeight_of_notMem _ _ ha]
    exact pushWeights_eq_zero_of_not_range f x a (by simpa using ha)

theorem type_mass_pushWeights (kind : Data → Kinds) (coreKind : Core → Kinds)
    (f : Core ↪ Data) (hk : ∀ i, kind (f i) = coreKind i) (x : Core → ℝ) :
    (typePartition kind).mass (pushWeights f x) = (typePartition coreKind).mass x := by
  funext A
  have he := type_mass_eq kind coreKind f f.injective hk (pushWeights f x) A
  have hc : pushWeights f x ∘ f = x := funext (pushWeights_apply f f.injective x)
  rw [outside_pushWeights, hc] at he
  have hz : (typePartition kind).mass (0 : Data → ℝ) A = 0 := by
    simp [TypePartition.mass]
  rw [hz] at he
  linarith

end TuranUniversality.StructuralThree.PhysicalSubcoreExterior

namespace TuranUniversality.StructuralThree.ClockedCoreCompletion

open scoped BigOperators
open TuranUniversality.Computation Effective Weighted ClockedFixedParameters ClockedCompletedUpper
  ClockedClosedCore CompletedProfile StructuralPhysicalTypes RootedGraphSplit PhysicalSubcoreExterior

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32000

universe u
variable (p : Parameters) (β : BinaryWord)
  {Data : Type u} [Fintype Data] [DecidableEq Data]
  (G : RGraph (p.Roots ⊕ Data) 3)
  (hG : RootedGraphPatterns.Free (p.rootedFamily β) G)
  (hcover : DecodedMatchingExtraction.Covered (outer G) Finset.univ)
  (kind : Data → p.PhysicalKinds)
  (hdecl : ∀ a, GuardedRootCode.candidates (codePairs p.scalar.codes) (outer G) a = {kind a})

local notation "term" => StructuralClockedMachine.terminal p.padding
local notation "init" => StructuralClockedMachine.initial p.padding
local notation "seed" => StructuralClockedMachine.seed p.padding
local notation "P" => decodeGraph (forbiddenCompiler β)
local notation "E" => codePairs p.scalar.codes
local notation "rules" => StructuralClockedMachine.rules p.padding β
local notation "hC" => StructuralWindowCompiler.causal_avoidance term init seed P E p.scalar.rootBlock rules G hG
local notation "hL" => StructuralCausalRules.local_avoidance term init seed P E p.scalar.rootBlock G hC

theorem moduleDefect_zero (e : Module) :
    ClockedClosedCore.moduleDefect p β G hG hcover (0 : Data → ℝ) e = 0 := by
  unfold ClockedClosedCore.moduleDefect StructuralPhysicalDefect.moduleDefect
  fin_cases e <;> simp [PartialMatching.defect, StarForest.defect, TypePartition.mass]

variable (houter : RootShadow.IsOuter G) (A : History p β) (phase : Bool)
  (z : p.Roots → ℝ) (x : Data → ℝ) (a : Data) (κ : ℝ)
  (Q : Comparison p β G hG hcover A phase kind z x a κ)
  (hclosed : Q.ExactExterior (ClockedClosedCore.moduleDefect p β G hG hcover))

def embedding : p.Roots ⊕ Core A ↪ p.Roots ⊕ Data where
  toFun := Sum.map id Q.embedding
  inj' := by
    intro v w h
    cases v <;> cases w <;> simp_all only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq,
      Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, id_eq]
    exact Q.embedding.injective h

include houter hclosed in
/-- Every edge of the completed actual core is identified, rather than
only its seven positive incidences or its total score. -/
theorem graph_eq :
    (ClockedPhysicalCompletion.graph p β G hG hcover kind hdecl).pullback
      (embedding p β G hG hcover kind A phase z x a κ Q) =
        (presentation p A phase).graph := by
  apply RGraph.eq_of_all_edgePolynomial_eq
  intro w
  let zr : p.Roots → ℝ := fun r => w (.inl r)
  let xc : Core A → ℝ := fun i => w (.inr i)
  let xd : Data → ℝ := pushWeights Q.embedding xc
  have hw : Sum.elim zr xc = w := by funext v; cases v <;> rfl
  have hc : xd ∘ Q.embedding = xc := funext (pushWeights_apply Q.embedding Q.embedding.injective xc)
  have hemb : (Sum.elim zr xd) ∘ embedding p β G hG hcover kind A phase z x a κ Q =
      Sum.elim zr xc := by
    funext v
    cases v with
    | inl r => rfl
    | inr i => exact congrFun hc i
  have hzero : ∀ v, v ∉ Set.range (embedding p β G hG hcover kind A phase z x a κ Q) →
      Sum.elim zr xd v = 0 := by
    intro v hv
    cases v with
    | inl r => exact (hv ⟨.inl r,rfl⟩).elim
    | inr d =>
      apply pushWeights_eq_zero_of_not_range Q.embedding xc d
      rintro ⟨i,hi⟩
      exact hv ⟨.inr i,congrArg Sum.inr hi⟩
  have hD : ∀ e, ClockedClosedCore.moduleDefect p β G hG hcover xd e =
      ((presentation p A phase).relation e).defect xc := by
    intro e
    have hh := hclosed xd e
    rw [hc, outside_pushWeights Q.embedding xc, moduleDefect_zero p β G hG hcover,
      add_zero] at hh
    exact hh
  have hm := type_mass_pushWeights kind (presentation p A phase).kind Q.embedding Q.kind_eq xc
  have hi : (presentation p A phase).inner.edgePolynomial xc = 0 := by
    change (∑ e ∈ (∅ : Finset (Finset (Core A))), ∏ i ∈ e, xc i) = 0
    exact Finset.sum_empty
  rw [← hw]
  calc
    _ = (ClockedPhysicalCompletion.graph p β G hG hcover kind hdecl).edgePolynomial
        (Sum.elim zr xd) := by
      have hh := (ClockedPhysicalCompletion.graph p β G hG hcover kind hdecl).edgePolynomial_pullback
        (embedding p β G hG hcover kind A phase z x a κ Q) (Sum.elim zr xd) hzero
      rwa [hemb] at hh
    _ = (presentation p A phase).graph.edgePolynomial (Sum.elim zr xc) := by
      rw [ClockedPhysicalCompletion.graph,
        ActualPhysicalCompletion.outer_edgePolynomial term init seed P p.scalar G hL
          hcover kind hdecl p.modules houter,
        SaturatedPresentation.graph, SaturatedPresentation.edgePolynomial, hi, add_zero]
      change p.scalar.phi zr ((typePartition kind).mass xd) -
        (∑ e, p.scalar.moduleWeight zr e * ClockedClosedCore.moduleDefect p β G hG hcover xd e) / 2 = _
      rw [hm]
      simp only [hD, SaturatedPresentation.weightedDefect]

include houter hclosed hdecl in
theorem original_edges_subset :
    (G.pullback (embedding p β G hG hcover kind A phase z x a κ Q)).edges ⊆
      (presentation p A phase).graph.edges := by
  rw [← graph_eq p β G hG hcover kind hdecl houter A phase z x a κ Q hclosed]
  intro e he
  obtain ⟨hcard,he⟩ := (G.mem_pullback _ e).mp he
  exact RGraph.mem_pullback _ _ _ |>.mpr
    ⟨hcard, ClockedPhysicalCompletion.edges_subset p β G hG hcover kind hdecl he⟩

end TuranUniversality.StructuralThree.ClockedCoreCompletion
