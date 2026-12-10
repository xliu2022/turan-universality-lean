module

public import TuranUniversality.StructuralThree.StructuralBudgetCompletion

/-!
# The actual single anchor forces a unique reachable seed

Every eligible reachable seed has an incoming derived attachment because
the physical defect budget completes its required incidence.  The literal
anchor prohibition gives at most one derived attachment in the entire
graph.  Thus seed uniqueness is a proved consequence of the actual rules
and budget, rather than a machine or geometry assumption.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.StructuralSeedUniqueness

open scoped BigOperators
open StructuralPhysicalTypes DecodedMatchingExtraction RootedGraphSplit
  StructuralLocalCompiler StructuralEffectiveCompletion StructuralBudgetCompletion
  StructuralTimeEnergy StructuralPhysicalDefect

universe u v w
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  {Data : Type w} [DecidableEq Data]
  {q : ℕ} (P : RGraph (Fin q) 3)
  (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
  (H : RGraph (Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block) H)
  (S : Finset Data) (hcover : Covered (outer H) S)

local notation "PS" => phaseSystem terminal initial seed P E block H hH S hcover
local notation "AM" => PhaseAttachment.attachment PS
local notation "N" => fullNetwork terminal initial seed P E block H hH S hcover
local notation "D" => totalDefect terminal initial seed P E block H hH S hcover

/-- A singleton-declared eligible master is an actual phase seed. -/
theorem seed_mem_of_declared {a : Data} {s : State} (ha : a ∈ S)
    (hdecl : GuardedRootCode.candidates E (outer H) a = {master terminal s})
    (hi : initial s = true) (hs : seed s = true) : a ∈ (PS).seeds := by
  apply Finset.mem_sdiff.mpr
  constructor
  · apply (mem_vertices E (outer H)
      (StructuralPhaseRules.leftTypes (payload terminal) (seeds terminal initial seed)) S a).mpr
    refine ⟨ha, master terminal s, ?_, hdecl⟩
    exact (StructuralPhaseRules.mem_leftTypes _ _ _).mpr
      (Or.inr ((master_mem_seeds terminal initial seed s).mpr ⟨hi, hs⟩))
  · intro hp
    have hpay := ((mem_phase_payload terminal initial seed P E block H hH S hcover a).mp hp).2
    have heq := Finset.singleton_inj.mp (hdecl.symm.trans hpay)
    cases heq

/-- Two seeds with their required actual incoming attachment coincide. -/
theorem seeds_equal_of_complete {a b : Data}
    (ha : a ∈ (PS).seeds) (hb : b ∈ (PS).seeds)
    (hca : IncidenceComplete terminal initial seed P E block H hH S hcover a)
    (hcb : IncidenceComplete terminal initial seed P E block H hH S hcover b) : a = b := by
  obtain ⟨p, hp⟩ := hca.attachment_target ha
  obtain ⟨q, hq⟩ := hcb.attachment_target hb
  exact congrArg Prod.snd ((Finset.card_le_one.mp (PhaseAttachment.card_pairs_le_one PS)) _ hp _ hq)

variable [Fintype Data]

/-- All hypotheses are the actual forbidden-pattern avoidance, the
physical mass budget, and graph reachability.  Seed completion and
uniqueness are conclusions. -/
theorem seeds_equal_of_budget (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a)
    (p : Data) (u v γ : ℝ) (hu : 0 ≤ u) (hmass : ∑ a, x a ≤ v)
    (hγ : 128 * u * v < γ) (hD : D x < u * (x p)^3 / γ)
    {a b : Data} (ha : a ∈ (PS).seeds) (hb : b ∈ (PS).seeds)
    (hra : (N).Reachable p a) (hrb : (N).Reachable p b) : a = b :=
  seeds_equal_of_complete terminal initial seed P E block H hH S hcover ha hb
    (reachable_of_budget terminal initial seed P E block H hH S hcover
      x hx p u v γ hu hmass hγ hD a hra).1
    (reachable_of_budget terminal initial seed P E block H hH S hcover
      x hx p u v γ hu hmass hγ hD b hrb).1

end TuranUniversality.StructuralThree.StructuralSeedUniqueness
