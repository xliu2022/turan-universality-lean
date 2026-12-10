module

public import TuranUniversality.StructuralThree.ClockedPhaseReadback
public import TuranUniversality.Structural.ProfileSupport

@[expose] public section

/-! # Readback coordinates of limits of the actual clocked finite models

The finite identity is exact at every reservoir size.  Consequently every
convergent sequence of these actual models carries the full inner profile,
with the same positive coefficient in each coordinate.
-/

namespace TuranUniversality.StructuralThree.ClockedFixedParameters

open Weighted Density CompletedProfile CylinderPhysicalModel CylinderPhysicalTyping
  TuranUniversality.Computation Effective Filter
open scoped BigOperators Topology

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

universe u v t
variable {Inner : Type u} [Fintype Inner] [DecidableEq Inner]

noncomputable def Parameters.readbackApproxProfile (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool) (n : ℕ) (J : RGraph Inner 3)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (a : Inner → ℝ) : SetFamily.Profile 3 :=
  SetFamily.weightedProfile
    (PayloadSubstitution.graph (p.historyReservoir β A phase n).graph (.inl payload) J)
    (PayloadSubstitution.weights (.inl payload) (root w)
      (Sum.elim (core w) (FiniteReservoirModel.weights n (reservoir w))) a)

theorem Parameters.readbackApproxProfile_coordinate (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool) (n : ℕ) (hn : 0 < n)
    (J : RGraph Inner 3) (i : Inner) (hJ : (decodeGraph (forbiddenCompiler β)).HomFree J)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (hw : ProbabilityWeights w) (a : Inner → ℝ) (ha : ProbabilityWeights a)
    (K : FiniteGraph 3) :
    p.readbackApproxProfile β A phase n J w a (p.finiteReadback phase K) =
      p.readbackFactor β A phase w K.1 * SetFamily.weightedProfile J a K := by
  have hp := PayloadSubstitution.probability (.inl payload) (root w)
    (Sum.elim (core w) (FiniteReservoirModel.weights n (reservoir w))) a
    (FiniteCompletedScore.probability n hn w hw) ha
  unfold Parameters.readbackApproxProfile Parameters.finiteReadback SetFamily.weightedProfile
  rw [RGraph.weightedHomDensity_source_ofRGraph _ _ _ hp.2]
  simpa only [Fintype.card_fin] using
    p.historySubstitution_readback_density β A phase n hn J i hJ w a ha.2 K.2

theorem Parameters.readbackApproxProfile_opposite (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool) (n : ℕ) (hn : 0 < n)
    (J : RGraph Inner 3) (i : Inner) (hJ : (decodeGraph (forbiddenCompiler β)).HomFree J)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (hw : ProbabilityWeights w) (a : Inner → ℝ) (ha : ProbabilityWeights a)
    (K : FiniteGraph 3) :
    p.readbackApproxProfile β A phase n J w a (p.finiteReadback (!phase) K) = 0 := by
  have hp := PayloadSubstitution.probability (.inl payload) (root w)
    (Sum.elim (core w) (FiniteReservoirModel.weights n (reservoir w))) a
    (FiniteCompletedScore.probability n hn w hw) ha
  unfold Parameters.readbackApproxProfile Parameters.finiteReadback SetFamily.weightedProfile
  rw [RGraph.weightedHomDensity_source_ofRGraph _ _ _ hp.2]
  exact p.historySubstitution_readback_opposite β A phase n J i hJ _ K.2

theorem Parameters.readback_of_tendsto (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (hw : ProbabilityWeights w)
    {I : Type v} {V : I → Type t} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (J : ∀ i, RGraph (V i) 3) (a : ∀ i, V i → ℝ) (ha : ∀ i, ProbabilityWeights (a i))
    (chosen : ∀ i, V i) (hJ : ∀ i, (decodeGraph (forbiddenCompiler β)).HomFree (J i))
    (n : I → ℕ) (hn : ∀ i, 0 < n i) (l : Filter I) [NeBot l]
    (X W : SetFamily.Profile 3)
    (hX : Tendsto (fun i => p.readbackApproxProfile β A phase (n i) (J i) w (a i)) l (𝓝 X))
    (hW : Tendsto (fun i => SetFamily.weightedProfile (J i) (a i)) l (𝓝 W))
    (K : FiniteGraph 3) :
    X (p.finiteReadback phase K) = p.readbackFactor β A phase w K.1 * W K := by
  have ht := ((tendsto_pi_nhds.mp hW) K).const_mul (p.readbackFactor β A phase w K.1)
  have he (i) := p.readbackApproxProfile_coordinate β A phase (n i) (hn i)
    (J i) (chosen i) (hJ i) w hw (a i) (ha i) K
  exact tendsto_nhds_unique ((tendsto_pi_nhds.mp hX) (p.finiteReadback phase K))
    (ht.congr' (Eventually.of_forall (fun i => (he i).symm)))

theorem Parameters.opposite_readback_of_tendsto (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (hw : ProbabilityWeights w)
    {I : Type v} {V : I → Type t} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (J : ∀ i, RGraph (V i) 3) (a : ∀ i, V i → ℝ) (ha : ∀ i, ProbabilityWeights (a i))
    (chosen : ∀ i, V i) (hJ : ∀ i, (decodeGraph (forbiddenCompiler β)).HomFree (J i))
    (n : I → ℕ) (hn : ∀ i, 0 < n i) (l : Filter I) [NeBot l]
    (X : SetFamily.Profile 3)
    (hX : Tendsto (fun i => p.readbackApproxProfile β A phase (n i) (J i) w (a i)) l (𝓝 X))
    (K : FiniteGraph 3) : X (p.finiteReadback (!phase) K) = 0 := by
  have he (i) := p.readbackApproxProfile_opposite β A phase (n i) (hn i)
    (J i) (chosen i) (hJ i) w hw (a i) (ha i) K
  exact tendsto_nhds_unique ((tendsto_pi_nhds.mp hX) (p.finiteReadback (!phase) K))
    ((tendsto_const_nhds : Tendsto (fun _ : I => (0 : ℝ)) l (𝓝 0)).congr'
      (Eventually.of_forall (fun i => (he i).symm)))

end TuranUniversality.StructuralThree.ClockedFixedParameters
