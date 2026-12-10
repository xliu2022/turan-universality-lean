module

public import TuranUniversality.StructuralThree.ClockedRoleProfiles
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

/-! # Exact readback and topological embeddings of actual phase maps

Every ordinary inner test is recovered from one explicitly constructed
ordinary outer test.  This gives a continuous inverse on the actual image,
for the whole inner free space and hence for its full extremal subspace.
-/

namespace TuranUniversality.StructuralThree.ClockedFixedParameters

open Weighted Density CompletedProfile CylinderPhysicalModel CylinderPhysicalTyping
  TuranUniversality.Computation Effective Filter
open scoped BigOperators Topology

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

attribute [local irreducible] forbiddenCompiler

theorem Parameters.phaseMap_readback (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (hw : ProbabilityWeights w) (W : SetFamily.Profile 3)
    (hW : W ∈ SetFamily.freeLimitProfiles (innerFamily β : Set (FiniteGraph 3)))
    (K : FiniteGraph 3) :
    p.phaseMap β A phase w W (p.finiteReadback phase K) =
      p.readbackFactor β A phase w K.1 * W K := by
  obtain ⟨G,hpos,hfree,_,hlim,houter⟩ := p.phaseMap_has_approximants β A phase w hw W hW
  let a : (n : ℕ) → Fin (G n).1 → ℝ := fun n _ => ((G n).1 : ℝ)⁻¹
  have ha (n : ℕ) : ProbabilityWeights (a n) := by
    refine ⟨fun _ => inv_nonneg.mpr (Nat.cast_nonneg _),?_⟩
    simp [a,ne_of_gt (hpos n)]
  have hweighted : Tendsto (fun n => SetFamily.weightedProfile (G n).2 (a n)) atTop (𝓝 W) := by
    simpa only [a,SetFamily.weightedProfile_uniform] using hlim
  exact p.readback_of_tendsto β A phase w hw (fun n => (G n).2) a ha
    (fun n => ⟨0,hpos n⟩) hfree (fun n => (G n).1) hpos atTop
    (p.phaseMap β A phase w W) W houter hweighted K

theorem Parameters.phaseMap_opposite_readback (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (hw : ProbabilityWeights w) (W : SetFamily.Profile 3)
    (hW : W ∈ SetFamily.freeLimitProfiles (innerFamily β : Set (FiniteGraph 3)))
    (K : FiniteGraph 3) : p.phaseMap β A phase w W (p.finiteReadback (!phase) K) = 0 := by
  obtain ⟨G,hpos,hfree,_,_,houter⟩ := p.phaseMap_has_approximants β A phase w hw W hW
  let a : (n : ℕ) → Fin (G n).1 → ℝ := fun n _ => ((G n).1 : ℝ)⁻¹
  have ha (n : ℕ) : ProbabilityWeights (a n) := by
    refine ⟨fun _ => inv_nonneg.mpr (Nat.cast_nonneg _),?_⟩
    simp [a,ne_of_gt (hpos n)]
  exact p.opposite_readback_of_tendsto β A phase w hw (fun n => (G n).2) a ha
    (fun n => ⟨0,hpos n⟩) hfree (fun n => (G n).1) hpos atTop
    (p.phaseMap β A phase w W) houter K

/-- The inverse is the previously constructed continuous ordinary-coordinate
operator, not a chosen inverse of an assumed injective parameterization. -/
theorem Parameters.phaseMap_recovery (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool) (κ : ℝ) (hκ : κ ≤ ConcreteInnerGap.uniformUpper)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (hw : ProbabilityWeights w)
    (hgain : p.scalar.macroMaximum < score (p.historyCore β A phase) payload κ w)
    (W : SetFamily.Profile 3)
    (hW : W ∈ SetFamily.freeLimitProfiles (innerFamily β : Set (FiniteGraph 3))) :
    p.readbackRecovery β A phase w (p.phaseMap β A phase w W) = W := by
  funext K
  unfold Parameters.readbackRecovery
  rw [p.phaseMap_readback β A phase w hw W hW K]
  exact mul_div_cancel_left₀ _ (ne_of_gt (p.readbackFactor_pos_of_gain β A phase κ hκ w hw hgain K.1))

theorem Parameters.phaseMap_injOn (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool) (κ : ℝ) (hκ : κ ≤ ConcreteInnerGap.uniformUpper)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (hw : ProbabilityWeights w)
    (hgain : p.scalar.macroMaximum < score (p.historyCore β A phase) payload κ w) :
    Set.InjOn (p.phaseMap β A phase w)
      (SetFamily.freeLimitProfiles (innerFamily β : Set (FiniteGraph 3))) := by
  intro X hX Y hY he
  have hh := congrArg (p.readbackRecovery β A phase w) he
  rwa [p.phaseMap_recovery β A phase κ hκ w hw hgain X hX,
    p.phaseMap_recovery β A phase κ hκ w hw hgain Y hY] at hh

theorem Parameters.phaseMap_isEmbedding_on (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool) (κ : ℝ) (hκ : κ ≤ ConcreteInnerGap.uniformUpper)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (hw : ProbabilityWeights w)
    (hgain : p.scalar.macroMaximum < score (p.historyCore β A phase) payload κ w)
    (s : Set (SetFamily.Profile 3))
    (hs : s ⊆ SetFamily.freeLimitProfiles (innerFamily β : Set (FiniteGraph 3))) :
    Topology.IsEmbedding (fun W : s => p.phaseMap β A phase w W.val) := by
  have he : p.readbackRecovery β A phase w ∘ (fun W : s => p.phaseMap β A phase w W.val) =
      (Subtype.val : s → SetFamily.Profile 3) := by
    funext W
    exact p.phaseMap_recovery β A phase κ hκ w hw hgain W.val (hs W.property)
  apply Topology.IsEmbedding.of_comp
    ((p.continuous_phaseMap β A phase w).comp continuous_subtype_val)
    (p.continuous_readbackRecovery β A phase w)
  change Topology.IsEmbedding
    (p.readbackRecovery β A phase w ∘ (fun W : s => p.phaseMap β A phase w W.val))
  rw [he]
  exact Topology.IsEmbedding.subtypeVal

/-- In particular this applies to the full ordinary inner extremal space.
It identifies the actual image; classifying all outer extremizers is a
separate assertion. -/
noncomputable def Parameters.phaseHomeomorphImage (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool) (κ : ℝ) (hκ : κ ≤ ConcreteInnerGap.uniformUpper)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (hw : ProbabilityWeights w)
    (hgain : p.scalar.macroMaximum < score (p.historyCore β A phase) payload κ w)
    (s : Set (SetFamily.Profile 3))
    (hs : s ⊆ SetFamily.freeLimitProfiles (innerFamily β : Set (FiniteGraph 3))) :
    s ≃ₜ (p.phaseMap β A phase w '' s) :=
  (p.phaseMap_isEmbedding_on β A phase κ hκ w hw hgain s hs).toHomeomorph.trans
    (Homeomorph.setCongr (by
      ext X
      constructor
      · rintro ⟨W,rfl⟩
        exact ⟨W.val,W.property,rfl⟩
      · rintro ⟨W,hW,rfl⟩
        exact ⟨⟨W,hW⟩,rfl⟩))

noncomputable def Parameters.innerExtremalPhaseHomeomorph (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool) (κ : ℝ) (hκ : κ ≤ ConcreteInnerGap.uniformUpper)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (hw : ProbabilityWeights w)
    (hgain : p.scalar.macroMaximum < score (p.historyCore β A phase) payload κ w) :
    SetFamily.extremalProfiles (innerFamily β) ≃ₜ
      (p.phaseMap β A phase w '' SetFamily.extremalProfiles (innerFamily β)) :=
  p.phaseHomeomorphImage β A phase κ hκ w hw hgain
    (SetFamily.extremalProfiles (innerFamily β)) (fun _ h => h.1)

end TuranUniversality.StructuralThree.ClockedFixedParameters
