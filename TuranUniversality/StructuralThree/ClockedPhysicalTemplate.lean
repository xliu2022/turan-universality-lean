module

public import TuranUniversality.StructuralThree.ActualPhysicalPatchPolynomial
public import TuranUniversality.StructuralThree.ClockedCoreCompletion
public import TuranUniversality.StructuralThree.CoreExteriorEquiv

/-!
# All edge bits of the actual retained-core template

The proved signed exterior identity forces the physical patch to equal
the canonical core with genuinely isolated exterior relation components.
The equality concerns the whole simple graph, including all palette bits.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedPhysicalTemplate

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

variable (A : History p β) (phase : Bool) (z : p.Roots → ℝ) (x : Data → ℝ)
  (a : Data) (κ : ℝ) (Q : Comparison p β G hG hcover A phase kind z x a κ)

noncomputable def patch : RGraph (p.Roots ⊕ Data) 3 :=
  ActualPhysicalPatch.graph term init seed P p.scalar G hL hcover kind hdecl
    (Finset.univ.image Q.embedding)

abbrev Exterior := CoreExteriorEquiv.Exterior Q.embedding

noncomputable def dataEquiv : Core A ⊕ Exterior p β G hG hcover kind A phase z x a κ Q ≃ Data :=
  CoreExteriorEquiv.equiv Q.embedding

noncomputable def rootEquiv :
    p.Roots ⊕ (Core A ⊕ Exterior p β G hG hcover kind A phase z x a κ Q) ≃ p.Roots ⊕ Data :=
  Equiv.sumCongr (Equiv.refl p.Roots) (dataEquiv p β G hG hcover kind A phase z x a κ Q)

noncomputable def template := SaturatedReservoirExtension.presentation (presentation p A phase)
  (fun d : Exterior p β G hG hcover kind A phase z x a κ Q => kind d.val)

variable (houter : RootShadow.IsOuter G)
  (hclosed : Q.ExactExterior (ClockedClosedCore.moduleDefect p β G hG hcover))

include houter hclosed in
theorem patch_edgePolynomial (zr : p.Roots → ℝ) (y : Data → ℝ) :
    (patch p β G hG hcover kind hdecl A phase z x a κ Q).edgePolynomial (Sum.elim zr y) =
      p.scalar.phi zr ((typePartition kind).mass y) -
        (presentation p A phase).weightedDefect zr (y ∘ Q.embedding) -
        (SaturatedReservoirEdit.presentation p.scalar kind).weightedDefect zr
          (outsideWeight (Finset.univ.image Q.embedding) y) := by
  have hb : (SaturatedReservoirEdit.presentation p.scalar kind).graph.edgePolynomial
      (Sum.elim zr (outsideWeight (Finset.univ.image Q.embedding) y)) =
      p.scalar.phi zr ((typePartition kind).mass (outsideWeight (Finset.univ.image Q.embedding) y)) -
        (SaturatedReservoirEdit.presentation p.scalar kind).weightedDefect zr
          (outsideWeight (Finset.univ.image Q.embedding) y) := by
    rw [SaturatedPresentation.graph,SaturatedPresentation.edgePolynomial]
    simp [SaturatedReservoirEdit.presentation,RGraph.edgePolynomial]
  rw [patch,ActualPhysicalPatch.edgePolynomial_eq term init seed P p.scalar G hL hcover kind hdecl
    (Finset.univ.image Q.embedding) p.modules houter,
    ActualPhysicalCompletion.outer_edgePolynomial term init seed P p.scalar G hL hcover kind hdecl
      p.modules houter,
    ActualPhysicalCompletion.outer_edgePolynomial term init seed P p.scalar G hL hcover kind hdecl
      p.modules houter,hb]
  change p.scalar.phi zr ((typePartition kind).mass y) -
    (∑ e,p.scalar.moduleWeight zr e * ClockedClosedCore.moduleDefect p β G hG hcover y e)/2 -
    (p.scalar.phi zr ((typePartition kind).mass (outsideWeight (Finset.univ.image Q.embedding) y)) -
      (∑ e,p.scalar.moduleWeight zr e * ClockedClosedCore.moduleDefect p β G hG hcover
        (outsideWeight (Finset.univ.image Q.embedding) y) e)/2) + _ = _
  simp_rw [hclosed y,mul_add,Finset.sum_add_distrib]
  unfold SaturatedPresentation.weightedDefect
  ring

theorem baseline_defect_eq (zr : p.Roots → ℝ) (y : Data → ℝ) :
    (SaturatedReservoirEdit.presentation p.scalar kind).weightedDefect zr
      (outsideWeight (Finset.univ.image Q.embedding) y) =
    SaturatedReservoirExtension.extraDefect (S := p.scalar)
      (fun d : Exterior p β G hG hcover kind A phase z x a κ Q => kind d.val)
      zr (fun d => y d.val) := by
  unfold SaturatedPresentation.weightedDefect SaturatedReservoirExtension.extraDefect
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  simp only [SaturatedReservoirEdit.presentation,ModuleRelation.defect,PartialMatching.defect,
    FiniteReservoirModel.emptyMatching,PartialMatching.leftMatched,PartialMatching.rightMatched,
    Finset.image_empty,Finset.sdiff_empty,Finset.sum_empty,zero_add]
  rw [ModuleData.leftVertices,ModuleData.rightVertices,
    CoreExteriorEquiv.outside_square_sum,CoreExteriorEquiv.outside_square_sum]
  rfl

include houter hclosed in
/-- Reindexing uses the actual core injection and every remaining
original vertex.  The resulting graph is the full canonical extension. -/
theorem patch_pullback_eq :
    (patch p β G hG hcover kind hdecl A phase z x a κ Q).pullback
      (rootEquiv p β G hG hcover kind A phase z x a κ Q).toEmbedding =
        (template p β G hG hcover kind A phase z x a κ Q).graph := by
  apply RGraph.eq_of_all_edgePolynomial_eq
  intro w
  let e := rootEquiv p β G hG hcover kind A phase z x a κ Q
  let wd : p.Roots ⊕ Data → ℝ := w ∘ e.symm
  let zr : p.Roots → ℝ := fun r => wd (.inl r)
  let yd : Data → ℝ := fun d => wd (.inr d)
  have hw : Sum.elim zr yd = wd := by funext v; cases v <;> rfl
  have hc : (Sum.elim zr yd) ∘ e = w := by
    rw [hw]
    funext v
    exact congrArg w (e.symm_apply_apply v)
  have hs : Sum.elim zr (Sum.elim (yd ∘ Q.embedding)
      (fun d : Exterior p β G hG hcover kind A phase z x a κ Q => yd d.val)) = w := by
    rw [← hc]
    funext v
    rcases v with r | (i | d) <;> rfl
  have hp := (patch p β G hG hcover kind hdecl A phase z x a κ Q).edgePolynomial_pullback
    e.toEmbedding (Sum.elim zr yd) (by
      intro v hv
      exact (hv ⟨e.symm v,e.apply_symm_apply v⟩).elim)
  have hc' : (Sum.elim zr yd) ∘ e.toEmbedding = w := hc
  rw [hc'] at hp
  rw [hp,patch_edgePolynomial p β G hG hcover kind hdecl A phase z x a κ Q houter hclosed,
    ← hs]
  rw [template,SaturatedReservoirExtension.edgePolynomial,
    CoreExteriorEquiv.mass_eq Q.embedding kind (presentation p A phase).kind Q.kind_eq,
    baseline_defect_eq]

end TuranUniversality.StructuralThree.ClockedPhysicalTemplate
