module

public import TuranUniversality.StructuralThree.StructuralTimeEnergy

@[expose] public section

/-! # Positive gain produces actual phase and terminal certificates

The seven physical defects are the ones extracted from the given compiled
graph. Their proved global eight-times bound supplies the forward gate;
no separate vertical, formal or causal energy comparison is a premise.
The score version keeps its macro upper bound, block coefficient bounds
and raw score comparison explicit, and derives positive payload mass.
-/

namespace TuranUniversality.StructuralThree.StructuralPositiveGain

open scoped BigOperators
open StructuralPhysicalTypes DecodedMatchingExtraction RootedGraphSplit
  StructuralLocalCompiler StructuralPhysicalDefect StructuralTimeEnergy EffectiveEnergy

universe u v w
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  {Data : Type w} [DecidableEq Data]
  {n : ℕ} (P : RGraph (Fin n) 3)
  (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
  (H : RGraph (Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block) H)
  (S : Finset Data) (hcover : Covered (outer H) S)

/-- The manuscript's single size condition supplies the forward-gate
coefficient once the actual data mass is at most m/q. -/
theorem paper_gate_coefficient (u m q L v : ℝ) (hu : 0 ≤ u)
    (hq : 0 < q) (hv : v ≤ m/q) (hL : 512*u*m < L) :
    128*u*v < L/(4*q) := by
  have hvq : v*q ≤ m := (le_div_iff₀ hq).mp hv
  have hmul := mul_le_mul_of_nonneg_left hvq (show 0 ≤ 512*u by positivity)
  apply (lt_div_iff₀ (show 0 < 4*q by positivity)).mpr
  nlinarith

theorem phase_small_of_budget (x : Data → ℝ) (p : Data) (u v γ : ℝ)
    (ha : 0 < x p) (hu : 0 ≤ u) (hv : 0 < v) (hγ : 128*u*v < γ)
    (hD : totalDefect terminal initial seed P E block H hH S hcover x < u*(x p)^3/γ) :
    (phaseSystem terminal initial seed P E block H hH S hcover).defect x <
      (x p)^3/(8*v) := by
  apply positive_gain_budget (x p) u v γ
    (totalDefect terminal initial seed P E block H hH S hcover x) _ ha hu hv hγ
  · have hp := phaseDefect_le_total terminal initial seed P E block H hH S hcover x
    have hn := totalDefect_nonneg terminal initial seed P E block H hH S hcover x
    linarith
  · exact hD

theorem fullNetwork_small_of_budget (x : Data → ℝ) (p : Data) (u v γ : ℝ)
    (ha : 0 < x p) (hu : 0 ≤ u) (hv : 0 < v) (hγ : 128*u*v < γ)
    (hD : totalDefect terminal initial seed P E block H hH S hcover x < u*(x p)^3/γ) :
    (fullNetwork terminal initial seed P E block H hH S hcover).energy x <
      (x p)^3/(8*v) :=
  positive_gain_budget (x p) u v γ _ _ ha hu hv hγ
    (fullNetwork_energy_le_eight terminal initial seed P E block H hH S hcover x) hD

theorem payload_pos_of_budget (x : Data → ℝ) (p : Data) (u γ : ℝ)
    (hx : 0 ≤ x p)
    (hD : totalDefect terminal initial seed P E block H hH S hcover x < u*(x p)^3/γ) :
    0 < x p := by
  by_contra hp
  have hz : x p = 0 := le_antisymm (le_of_not_gt hp) hx
  have hn := totalDefect_nonneg terminal initial seed P E block H hH S hcover x
  rw [hz] at hD
  simp only [zero_pow (by decide : 3 ≠ 0), mul_zero, zero_div] at hD
  exact (not_lt_of_ge hn) hD

variable [Fintype Data]

theorem causalNetwork_small_of_budget (x : Data → ℝ) (p : Data) (u v γ : ℝ)
    (hsupport : ∀ a, a ∉ S → x a = 0)
    (ha : 0 < x p) (hu : 0 ≤ u) (hv : 0 < v) (hγ : 128*u*v < γ)
    (hD : totalDefect terminal initial seed P E block H hH S hcover x < u*(x p)^3/γ) :
    (StructuralCausalTermination.arrows terminal initial seed P E block H hH S hcover).network.energy x <
      (x p)^3/(8*v) :=
  positive_gain_budget (x p) u v γ _ _ ha hu hv hγ
    (causalNetwork_energy_le_eight terminal initial seed P E block H hH S hcover x hsupport) hD

/-- The seed and terminal endpoint are actual declared vertices. Every
time step is the original four-incidence certificate in the input graph. -/
def SeedTerminalCertificate (x : Data → ℝ) (p : Data) : Prop :=
  ∃ c b₀ b₁, StructuralPhaseCompletion.Witness terminal initial seed E block H S p c b₀ b₁ ∧
    ∃ b t, terminal t = true ∧
      GuardedRootCode.candidates E (outer H) b = {master terminal t} ∧
      ∃ path : (⊤ : SimpleGraph Data).Walk c b, path.IsPath ∧
        path.length < Fintype.card Data ∧
        (∀ i : Fin path.length, ComputationalArrows.Vertical E block (outer H)
          (schema terminal initial) S (path.getVert i) (path.getVert (i+1))) ∧
        ∀ i : ℕ, x p / 2 < x (path.getVert i)

/-- A physical cubic budget now suffices by itself for the two energy
premises of the actual phase-to-terminal theorem. -/
theorem phase_and_terminal_of_budget (x : Data → ℝ) (hx : ∀ d, 0 ≤ x d)
    (hsupport : ∀ a, a ∉ S → x a = 0) (p : Data) (hpS : p ∈ S)
    (hp : GuardedRootCode.candidates E (outer H) p = {payload terminal})
    (u v γ : ℝ) (hu : 0 ≤ u) (hmass : (∑ d, x d) ≤ v)
    (hγ : 128*u*v < γ)
    (hD : totalDefect terminal initial seed P E block H hH S hcover x < u*(x p)^3/γ) :
    SeedTerminalCertificate terminal initial seed E block H S x p := by
  have ha := payload_pos_of_budget terminal initial seed P E block H hH S hcover x p u γ (hx p) hD
  have hv : 0 < v := ha.trans_le
    ((Finset.single_le_sum (fun d _ => hx d) (Finset.mem_univ p)).trans hmass)
  exact StructuralCausalTermination.phase_and_terminal_of_small_defect
    terminal initial seed P E block H hH S hcover x hx p hpS hp ha v hmass
    (phase_small_of_budget terminal initial seed P E block H hH S hcover x p u v γ ha hu hv hγ hD)
    (causalNetwork_small_of_budget terminal initial seed P E block H hH S hcover x p u v γ
      hsupport ha hu hv hγ hD)

/-- Score gain yields the actual terminal certificate, with every
remaining macro/score premise visible in the statement. -/
theorem phase_and_terminal_of_score_bound (Z : Module → ℝ)
    (x : Data → ℝ) (hx : ∀ d, 0 ≤ x d) (hsupport : ∀ a, a ∉ S → x a = 0)
    (p : Data) (hpS : p ∈ S)
    (hp : GuardedRootCode.candidates E (outer H) p = {payload terminal})
    (score Φ B κ u v γ : ℝ) (hu : 0 ≤ u) (hv : 0 < v)
    (hmass : (∑ d, x d) ≤ v) (hγ : 128*u*v < γ)
    (hZ : ∀ e, 2*γ ≤ Z e) (hmacro : Φ ≤ B) (hκ : κ ≤ u)
    (hscore : score ≤ Φ - weightedPenalty terminal initial seed P E block H hH S hcover Z x +
      κ*(x p)^3) (hgain : B < score) :
    SeedTerminalCertificate terminal initial seed E block H S x p ∧
      (fullNetwork terminal initial seed P E block H hH S hcover).energy x <
        (x p)^3/(8*v) := by
  have hγpos : 0 < γ := lt_of_le_of_lt (by positivity) hγ
  have hD := budget_of_score_bound terminal initial seed P E block H hH S hcover Z x p
    score Φ B κ u γ (hx p) hγpos hZ hmacro hκ hscore hgain
  have ha := payload_pos_of_budget terminal initial seed P E block H hH S hcover x p u γ (hx p) hD
  exact ⟨phase_and_terminal_of_budget terminal initial seed P E block H hH S hcover
    x hx hsupport p hpS hp u v γ hu hmass hγ hD,
    fullNetwork_small_of_budget terminal initial seed P E block H hH S hcover x p u v γ ha hu hv hγ hD⟩

/-- The actual phase-to-terminal conclusion with the paper's stated
parameter choice γ=L/(4q), without a separate gate-coefficient premise. -/
theorem phase_and_terminal_of_paper_budget (x : Data → ℝ) (hx : ∀ d, 0 ≤ x d)
    (hsupport : ∀ a, a ∉ S → x a = 0) (p : Data) (hpS : p ∈ S)
    (hp : GuardedRootCode.candidates E (outer H) p = {payload terminal})
    (u m q L v : ℝ) (hu : 0 ≤ u) (hq : 0 < q) (hL : 512*u*m < L)
    (hmass : (∑ d, x d) ≤ v) (hvmax : v ≤ m/q)
    (hD : totalDefect terminal initial seed P E block H hH S hcover x <
      u*(x p)^3/(L/(4*q))) :
    SeedTerminalCertificate terminal initial seed E block H S x p :=
  phase_and_terminal_of_budget terminal initial seed P E block H hH S hcover
    x hx hsupport p hpS hp u v (L/(4*q)) hu hmass
    (paper_gate_coefficient u m q L v hu hq hvmax hL) hD

end TuranUniversality.StructuralThree.StructuralPositiveGain
