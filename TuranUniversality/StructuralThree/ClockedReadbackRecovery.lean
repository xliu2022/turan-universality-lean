module

public import TuranUniversality.StructuralThree.ClockedReadbackLimits

@[expose] public section

/-! # A continuous ordinary-coordinate recovery operator

The operator divides each augmented-test coordinate by its proved
positive factor.  It recovers the entire inner profile from every actual
finite phase model, and from every limit of those models.
-/

namespace TuranUniversality.StructuralThree.ClockedFixedParameters

open Weighted Density CompletedProfile CylinderPhysicalModel CylinderPhysicalTyping
  TuranUniversality.Computation Effective Filter
open scoped BigOperators Topology

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

noncomputable def Parameters.readbackRecovery (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (X : SetFamily.Profile 3) : SetFamily.Profile 3 :=
  fun K => X (p.finiteReadback phase K) / p.readbackFactor β A phase w K.1

theorem Parameters.continuous_readbackRecovery (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ) :
    Continuous (p.readbackRecovery β A phase w) := by
  apply continuous_pi
  intro K
  exact (continuous_apply (p.finiteReadback phase K)).div_const _

universe u v t
variable {Inner : Type u} [Fintype Inner] [DecidableEq Inner]

theorem Parameters.readbackRecovery_approx (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool) (κ : ℝ) (hκ : κ ≤ ConcreteInnerGap.uniformUpper)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (hw : ProbabilityWeights w)
    (hgain : p.scalar.macroMaximum < score (p.historyCore β A phase) payload κ w)
    (n : ℕ) (hn : 0 < n) (J : RGraph Inner 3) (i : Inner)
    (hJ : (decodeGraph (forbiddenCompiler β)).HomFree J)
    (a : Inner → ℝ) (ha : ProbabilityWeights a) :
    p.readbackRecovery β A phase w (p.readbackApproxProfile β A phase n J w a) =
      SetFamily.weightedProfile J a := by
  funext K
  unfold Parameters.readbackRecovery
  rw [p.readbackApproxProfile_coordinate β A phase n hn J i hJ w hw a ha K]
  exact mul_div_cancel_left₀ _ (ne_of_gt (p.readbackFactor_pos_of_gain β A phase κ hκ w hw hgain K.1))

theorem Parameters.readbackRecovery_of_tendsto (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool) (κ : ℝ) (hκ : κ ≤ ConcreteInnerGap.uniformUpper)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (hw : ProbabilityWeights w)
    (hgain : p.scalar.macroMaximum < score (p.historyCore β A phase) payload κ w)
    {I : Type v} {V : I → Type t} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (J : ∀ i, RGraph (V i) 3) (a : ∀ i, V i → ℝ) (ha : ∀ i, ProbabilityWeights (a i))
    (chosen : ∀ i, V i) (hJ : ∀ i, (decodeGraph (forbiddenCompiler β)).HomFree (J i))
    (n : I → ℕ) (hn : ∀ i, 0 < n i) (l : Filter I) [NeBot l]
    (X W : SetFamily.Profile 3)
    (hX : Tendsto (fun i => p.readbackApproxProfile β A phase (n i) (J i) w (a i)) l (𝓝 X))
    (hW : Tendsto (fun i => SetFamily.weightedProfile (J i) (a i)) l (𝓝 W)) :
    p.readbackRecovery β A phase w X = W := by
  have ht := (p.continuous_readbackRecovery β A phase w).continuousAt.tendsto.comp hX
  have he (i) := p.readbackRecovery_approx β A phase κ hκ w hw hgain
    (n i) (hn i) (J i) (chosen i) (hJ i) (a i) (ha i)
  exact tendsto_nhds_unique (ht.congr' (Eventually.of_forall he)) hW

end TuranUniversality.StructuralThree.ClockedFixedParameters
