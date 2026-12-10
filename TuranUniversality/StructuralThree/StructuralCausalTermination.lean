module

public import TuranUniversality.StructuralThree.StructuralPhaseCompletion
public import TuranUniversality.StructuralThree.PhysicalComputationalArrows
public import TuranUniversality.StructuralThree.PhaseAttachment
public import TuranUniversality.StructuralThree.CausalTermination

@[expose] public section

/-! # Actual compiled graph arrows reach a terminal state

The network is extracted from the source three-graph: complete horizontal
arrows and the derived payload--seed attachment are unit edges, while
complete time arrows are doubling edges. Only declared nonterminal masters
require an outgoing time arrow. In particular, phase ports and payloads are
not accidentally charged as missing time sources.

Below the actual effective-energy threshold, a declared master reaches an
actual terminal state along a simple path of actual time certificates. The
last theorem starts at a payload and derives its seed from small physical
phase defect. Causal transition tables, cylinder closure, and the global
physical-to-effective energy comparison remain separate tasks.
-/

namespace TuranUniversality.StructuralThree.StructuralCausalTermination

open scoped BigOperators
open StructuralPhysicalTypes DecodedGuardedPatterns DecodedMatchingExtraction
  RootedGraphSplit StructuralLocalCompiler CausalTermination

universe u v w
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  {Data : Type w} [DecidableEq Data]

/-- Nonmasters are exempt from required time incidences. For a declared
master this flag is exactly its supplied terminal-state predicate. -/
noncomputable def timeExempt
    (E : Kind State terminal → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (a : Data) : Bool := by
  classical
  exact decide (∀ s : State,
    GuardedRootCode.candidates E G a = {master terminal s} → terminal s = true)

omit [Fintype Roots] in
theorem timeExempt_declared
    (E : Kind State terminal → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) {a : Data} {s : State}
    (hs : GuardedRootCode.candidates E G a = {master terminal s}) :
    timeExempt terminal E G a = terminal s := by
  classical
  have hi : (∀ t : State,
      GuardedRootCode.candidates E G a = {master terminal t} → terminal t = true) ↔
      terminal s = true := by
    constructor
    · intro h
      exact h s hs
    · intro h t ht
      have hst : s = t := Sum.inl.inj (Finset.singleton_inj.mp (hs.symm.trans ht))
      exact hst ▸ h
  simp only [timeExempt, hi]
  cases terminal s <;> simp

omit [Fintype Roots] in
theorem timeExempt_false_iff
    (E : Kind State terminal → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (a : Data) :
    timeExempt terminal E G a = false ↔
      ∃ s : State, terminal s = false ∧
        GuardedRootCode.candidates E G a = {master terminal s} := by
  classical
  constructor
  · intro h
    have hn : ¬ ∀ s : State,
        GuardedRootCode.candidates E G a = {master terminal s} → terminal s = true :=
      of_decide_eq_false h
    push Not at hn
    obtain ⟨s, hs, ht⟩ := hn
    exact ⟨s, Bool.eq_false_iff.mpr ht, hs⟩
  · rintro ⟨s, ht, hs⟩
    rw [timeExempt_declared terminal E G hs, ht]

/-- All pair sets here are computed from actual root-block relations. -/
noncomputable def arrows {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block) H)
    (S : Finset Data) (hcover : Covered (outer H) S) : ArrowSystem Data where
  horizontal := (horizontalMatching terminal initial seed P E block H hH S hcover).pairs ∪
    (PhaseAttachment.attachment (phaseSystem terminal initial seed P E block H hH S hcover)).pairs
  vertical := (verticalMatching terminal initial seed P E block H hH S hcover).pairs
  terminal := timeExempt terminal E (outer H)

theorem mem_vertical {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block) H)
    (S : Finset Data) (hcover : Covered (outer H) S) (c d : Data) :
    (c, d) ∈ (arrows terminal initial seed P E block H hH S hcover).vertical ↔
      ComputationalArrows.Vertical E block (outer H) (schema terminal initial) S c d :=
  ComputationalArrows.mem_verticalMatching E block (outer H) (inner H)
    (schema terminal initial) S
    (computational_free terminal initial seed P E block H hH) hcover c d

/-- Every nontrivial actual time chain ends at a master; the trivial
chain retains the supplied starting master. -/
theorem time_reachable_master {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block) H)
    (S : Finset Data) (hcover : Covered (outer H) S) {a b : Data} {s : State}
    (hs : GuardedRootCode.candidates E (outer H) a = {master terminal s})
    (h : (arrows terminal initial seed P E block H hH S hcover).TimeReachable a b) :
    ∃ t : State, GuardedRootCode.candidates E (outer H) b = {master terminal t} := by
  rcases h.cases_tail with rfl | ⟨c, _, hcb⟩
  · exact ⟨s, hs⟩
  · obtain ⟨t, _, ht⟩ := PhysicalComputationalArrows.vertical_target_noninitial
      terminal initial E block (outer H) S
      ((mem_vertical terminal initial seed P E block H hH S hcover c b).mp hcb)
    exact ⟨t, ht⟩

variable [Fintype Data]

theorem missingTime_iff {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block) H)
    (S : Finset Data) (hcover : Covered (outer H) S) (a : Data) :
    a ∈ (arrows terminal initial seed P E block H hH S hcover).missingTime ↔
      (∃ s : State, terminal s = false ∧
        GuardedRootCode.candidates E (outer H) a = {master terminal s}) ∧
      ¬ ∃ b, ComputationalArrows.Vertical E block (outer H) (schema terminal initial) S a b := by
  rw [ArrowSystem.mem_missingTime]
  change (timeExempt terminal E (outer H) a = false ∧ _) ↔ _
  rw [timeExempt_false_iff]
  simp only [mem_vertical terminal initial seed P E block H hH S hcover]

/-- The endpoint is a genuine terminal master state, not merely an
exempt nonmaster. Every path step is an actual four-incidence V certificate. -/
theorem terminal_path_of_reachable {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block) H)
    (S : Finset Data) (hcover : Covered (outer H) S)
    (x : Data → ℝ) (hx : ∀ d, 0 ≤ x d) (root : Data) (v : ℝ)
    (hroot : 0 < x root) (hv : 0 < v) (hmass : (∑ d, x d) ≤ v)
    (henergy : (arrows terminal initial seed P E block H hH S hcover).network.energy x <
      (x root)^3 / (8*v))
    {a : Data} {s : State}
    (hs : GuardedRootCode.candidates E (outer H) a = {master terminal s})
    (hreach : (arrows terminal initial seed P E block H hH S hcover).network.Reachable root a) :
    ∃ b t, terminal t = true ∧
      GuardedRootCode.candidates E (outer H) b = {master terminal t} ∧
      ∃ path : (⊤ : SimpleGraph Data).Walk a b, path.IsPath ∧
        path.length < Fintype.card Data ∧
        (∀ i : Fin path.length, ComputationalArrows.Vertical E block (outer H)
          (schema terminal initial) S (path.getVert i) (path.getVert (i+1))) ∧
        ∀ i : ℕ, x root / 2 < x (path.getVert i) := by
  let A := arrows terminal initial seed P E block H hH S hcover
  obtain ⟨b, hab, hb⟩ := A.exists_terminal_of_reachable x hx root v hroot hv hmass henergy hreach
  obtain ⟨t, ht⟩ := time_reachable_master terminal initial seed P E block H hH S hcover hs hab
  have hterm : terminal t = true := by
    change timeExempt terminal E (outer H) b = true at hb
    rwa [timeExempt_declared terminal E (outer H) ht] at hb
  obtain ⟨path, hp, hlen, hsteps, hf⟩ := hab.exists_path
  refine ⟨b, t, hterm, ht, path, hp, hlen, ?_, ?_⟩
  · intro i
    exact (mem_vertical terminal initial seed P E block H hH S hcover _ _).mp (hsteps i)
  · intro i
    exact A.network.reachable_weight_gt_half x hx root v hroot hv hmass henergy
      (hreach.trans (hf.reachable_getVert i))

/-- Starting from the payload, small phase defect supplies the actual
seed and attachment edge; the effective gate then supplies a genuine
terminal-state path. Both quantitative premises are explicit. -/
theorem phase_and_terminal_of_small_defect {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block) H)
    (S : Finset Data) (hcover : Covered (outer H) S)
    (x : Data → ℝ) (hx : ∀ d, 0 ≤ x d) (p : Data) (hpS : p ∈ S)
    (hp : GuardedRootCode.candidates E (outer H) p = {payload terminal})
    (hxp : 0 < x p) (v : ℝ) (hmass : (∑ d, x d) ≤ v)
    (hphase : (phaseSystem terminal initial seed P E block H hH S hcover).defect x <
      (x p)^3 / (8*v))
    (henergy : (arrows terminal initial seed P E block H hH S hcover).network.energy x <
      (x p)^3 / (8*v)) :
    ∃ c b₀ b₁, StructuralPhaseCompletion.Witness terminal initial seed E block H S p c b₀ b₁ ∧
      ∃ b t, terminal t = true ∧
        GuardedRootCode.candidates E (outer H) b = {master terminal t} ∧
        ∃ path : (⊤ : SimpleGraph Data).Walk c b, path.IsPath ∧
          path.length < Fintype.card Data ∧
          (∀ i : Fin path.length, ComputationalArrows.Vertical E block (outer H)
            (schema terminal initial) S (path.getVert i) (path.getVert (i+1))) ∧
          ∀ i : ℕ, x p / 2 < x (path.getVert i) := by
  let A := phaseSystem terminal initial seed P E block H hH S hcover
  let T := arrows terminal initial seed P E block H hH S hcover
  have hpA : p ∈ A.payload :=
    (mem_phase_payload terminal initial seed P E block H hH S hcover p).mpr ⟨hpS, hp⟩
  obtain ⟨c, b₀, b₁, C, _⟩ := PhaseEnergy.completion_of_small_defect A x hx p hpA hxp v hmass hphase
  have W := StructuralPhaseCompletion.witness_of_completion terminal initial seed
    P E block H hH S hcover p c b₀ b₁ C
  obtain ⟨s, _, _, hcs⟩ := W.seed_declared
  have hpc : (p, c) ∈ (PhaseAttachment.attachment A).pairs := by
    rw [PhaseAttachment.pairs_eq_singleton_of_completion A C]
    exact Finset.mem_singleton_self _
  have hreach : T.network.Reachable p c :=
    .single (T.horizontal_step (Finset.mem_union_right _ hpc))
  have hv : 0 < v := hxp.trans_le
    ((Finset.single_le_sum (fun d _ => hx d) (Finset.mem_univ p)).trans hmass)
  exact ⟨c, b₀, b₁, W, terminal_path_of_reachable terminal initial seed
    P E block H hH S hcover x hx p v hxp hv hmass henergy hcs hreach⟩

end TuranUniversality.StructuralThree.StructuralCausalTermination
