module

public import TuranUniversality.StructuralThree.StructuralTimeEnergy
public import TuranUniversality.StructuralThree.FiniteHorizontalCycles

@[expose] public section

/-! # Actual local completion below the full effective energy threshold

Every typed H/V/attachment edge and every missing required incidence is
read from the compiled graph's actual full network. Its forward gate
therefore supplies actual incidences throughout the reachable part. The
finite horizontal matching then yields a genuine periodic row through
each reachable master, with all its masses above half the starting mass.
-/

namespace TuranUniversality.StructuralThree.StructuralEffectiveCompletion

open scoped BigOperators
open StructuralPhysicalTypes DecodedMatchingExtraction RootedGraphSplit
  StructuralHorizontalEnergy StructuralTimeExtraction StructuralLocalCompiler
  StructuralTimeEnergy Weighted EffectiveEnergy HorizontalEffectiveEnergy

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

set_option backward.isDefEq.respectTransparency false

local notation "HM" => typedHorizontal terminal initial seed P E block H hH S hcover
local notation "VM" => typedVertical terminal initial seed P E block H hH S hcover
local notation "PS" => phaseSystem terminal initial seed P E block H hH S hcover
local notation "AM" => PhaseAttachment.attachment (PS)
local notation "N" => fullNetwork terminal initial seed P E block H hH S hcover

theorem horizontal_step {a b : Data} (hab : (a,b) ∈ (HM).pairs) : (N).Step a b :=
  Network.append_step_left _ _
    (Network.append_step_left _ _ (unitNetwork_forward (HM) hab))

theorem horizontal_step_reverse {a b : Data} (hab : (a,b) ∈ (HM).pairs) : (N).Step b a :=
  Network.append_step_left _ _
    (Network.append_step_left _ _ (unitNetwork_reverse (HM) hab))

theorem vertical_step {a b : Data} (hab : (a,b) ∈ (VM).pairs) : (N).Step a b :=
  Network.append_step_left _ _
    (Network.append_step_right _ _ (GainMatchingDefect.doublingNetwork_step (VM) hab))

theorem attachment_step {a b : Data} (hab : (a,b) ∈ (AM).pairs) : (N).Step a b :=
  Network.append_step_right _ _ (unitNetwork_forward (AM) hab)

theorem attachment_step_reverse {a b : Data} (hab : (a,b) ∈ (AM).pairs) : (N).Step b a :=
  Network.append_step_right _ _ (unitNetwork_reverse (AM) hab)

theorem horizontal_missing_source_grounded (a : Data)
    (ha : a ∈ vertices E (outer H) (masters terminal) S)
    (hmissing : ¬ ∃ b, (a,b) ∈ (HM).pairs) : a ∈ (N).grounded :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (missing_left_grounded (HM) ha hmissing))

theorem horizontal_missing_target_grounded (a : Data)
    (ha : a ∈ vertices E (outer H) (masters terminal) S)
    (hmissing : ¬ ∃ b, (b,a) ∈ (HM).pairs) : a ∈ (N).grounded :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (missing_right_grounded (HM) ha hmissing))

/-- Only nonterminal source roles require an outgoing time incidence. -/
theorem vertical_missing_source_grounded (a : Data)
    (ha : a ∈ vertices E (outer H) (nonterminalMasters terminal) S)
    (hmissing : ¬ ∃ b, (a,b) ∈ (VM).pairs) : a ∈ (N).grounded :=
  Finset.mem_union_left _ (Finset.mem_union_right _
    (GainMatchingDefect.missing_source_grounded (VM) ha hmissing))

/-- Only noninitial target roles require an incoming time incidence.
The actual gain network retains this missing-target ground as well. -/
theorem vertical_missing_target_grounded (a : Data)
    (ha : a ∈ vertices E (outer H) (timeCenters terminal initial) S)
    (hmissing : ¬ ∃ b, (b,a) ∈ (VM).pairs) : a ∈ (N).grounded :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (missing_right_grounded (VM) ha hmissing))

theorem attachment_missing_source_grounded (a : Data) (ha : a ∈ (PS).payload)
    (hmissing : ¬ ∃ b, (a,b) ∈ (AM).pairs) : a ∈ (N).grounded :=
  Finset.mem_union_right _ (missing_left_grounded (AM) ha hmissing)

theorem attachment_missing_target_grounded (a : Data) (ha : a ∈ (PS).seeds)
    (hmissing : ¬ ∃ b, (b,a) ∈ (AM).pairs) : a ∈ (N).grounded :=
  Finset.mem_union_right _ (missing_right_grounded (AM) ha hmissing)

/-- Six literal incidence requirements at a position, each conditional
on its actual declared physical domain. This is a conclusion below. -/
structure IncidenceComplete (a : Data) : Prop where
  horizontal_source : a ∈ vertices E (outer H) (masters terminal) S →
    ∃ b, (a,b) ∈ (HM).pairs
  horizontal_target : a ∈ vertices E (outer H) (masters terminal) S →
    ∃ b, (b,a) ∈ (HM).pairs
  vertical_source : a ∈ vertices E (outer H) (nonterminalMasters terminal) S →
    ∃ b, (a,b) ∈ (VM).pairs
  vertical_target : a ∈ vertices E (outer H) (timeCenters terminal initial) S →
    ∃ b, (b,a) ∈ (VM).pairs
  attachment_source : a ∈ (PS).payload → ∃ b, (a,b) ∈ (AM).pairs
  attachment_target : a ∈ (PS).seeds → ∃ b, (b,a) ∈ (AM).pairs

variable [Fintype Data]

/-- Small full energy excludes every actual missing role at a reachable
position. Completeness is proved from its real ground, not assumed. -/
theorem reachable_completion (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a)
    (root : Data) (v : ℝ) (hroot : 0 < x root) (hv : 0 < v)
    (hmass : ∑ a, x a ≤ v) (henergy : (N).energy x < (x root)^3 / (8*v))
    (a : Data) (hreach : (N).Reachable root a) :
    IncidenceComplete terminal initial seed P E block H hH S hcover a ∧ x root / 2 < x a := by
  classical
  have hnot := (N).reachable_not_grounded x hx root v hroot hv hmass henergy hreach
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,
    (N).reachable_weight_gt_half x hx root v hroot hv hmass henergy hreach⟩
  · intro ha
    by_contra hmissing
    exact hnot (horizontal_missing_source_grounded terminal initial seed P E block H hH S hcover
      a ha hmissing)
  · intro ha
    by_contra hmissing
    exact hnot (horizontal_missing_target_grounded terminal initial seed P E block H hH S hcover
      a ha hmissing)
  · intro ha
    by_contra hmissing
    exact hnot (vertical_missing_source_grounded terminal initial seed P E block H hH S hcover
      a ha hmissing)
  · intro ha
    by_contra hmissing
    exact hnot (vertical_missing_target_grounded terminal initial seed P E block H hH S hcover
      a ha hmissing)
  · intro ha
    by_contra hmissing
    exact hnot (attachment_missing_source_grounded terminal initial seed P E block H hH S hcover
      a ha hmissing)
  · intro ha
    by_contra hmissing
    exact hnot (attachment_missing_target_grounded terminal initial seed P E block H hH S hcover
      a ha hmissing)

/-- The actual finite horizontal cycle through every reachable master.
Every cycle edge is a complete typed horizontal certificate. -/
theorem horizontal_cycle_of_small_energy (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a)
    (root : Data) (v : ℝ) (hroot : 0 < x root) (hv : 0 < v)
    (hmass : ∑ a, x a ≤ v) (henergy : (N).energy x < (x root)^3 / (8*v))
    (a : Data) (ha : a ∈ vertices E (outer H) (masters terminal) S)
    (hreach : (N).Reachable root a) :
    ∃ C : FiniteHorizontalCycles.Cycle (HM) ((N).Reachable root) a,
      ∀ i, x root / 2 < x (C.vertex i) :=
  FiniteHorizontalCycles.cycle_of_small_energy (HM) (N)
    (fun _ _ h => horizontal_step terminal initial seed P E block H hH S hcover h)
    (fun a ha h => horizontal_missing_source_grounded terminal initial seed P E block H hH S hcover
      a ha h) x hx root v hroot hv hmass henergy a ha hreach

omit [Fintype Data] in
theorem cycle_edge_certificate {root a : Data}
    (C : FiniteHorizontalCycles.Cycle (HM) ((N).Reachable root) a) (i : ℕ) :
    ComputationalArrows.Horizontal E block (outer H) (schema terminal initial) S
      (C.vertex i) (C.vertex (i+1)) :=
  (mem_typedHorizontal terminal initial seed P E block H hH S hcover _ _).mp (C.edge i)

omit [Fintype Data] in
theorem cycle_vertex_mem_support {root a : Data}
    (C : FiniteHorizontalCycles.Cycle (HM) ((N).Reachable root) a) (i : ℕ) : C.vertex i ∈ S :=
  vertices_subset E (outer H) (masters terminal) S (C.mem i)

omit [Fintype Data] in
theorem cycle_length_le_support {root a : Data}
    (C : FiniteHorizontalCycles.Cycle (HM) ((N).Reachable root) a) : C.length ≤ S.card :=
  C.length_le.trans (Finset.card_le_card (vertices_subset E (outer H) (masters terminal) S))

/-- A reachable nonterminal master has an actual complete time successor,
which is itself forward reachable and remains above half the root mass. -/
theorem reachable_vertical_successor (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a)
    (root : Data) (v : ℝ) (hroot : 0 < x root) (hv : 0 < v)
    (hmass : ∑ a, x a ≤ v) (henergy : (N).energy x < (x root)^3 / (8*v))
    (a : Data) (ha : a ∈ vertices E (outer H) (nonterminalMasters terminal) S)
    (hreach : (N).Reachable root a) :
    ∃ b, (a,b) ∈ (VM).pairs ∧ (N).Reachable root b ∧ x root / 2 < x b := by
  have hc := (reachable_completion terminal initial seed P E block H hH S hcover
    x hx root v hroot hv hmass henergy a hreach).1
  obtain ⟨b,hab⟩ := hc.vertical_source ha
  have hreachb := hreach.tail (vertical_step terminal initial seed P E block H hH S hcover hab)
  exact ⟨b,hab,hreachb,
    (N).reachable_weight_gt_half x hx root v hroot hv hmass henergy hreachb⟩

/-- A reachable payload is attached to an actual reachable seed. -/
theorem reachable_payload_seed (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a)
    (root : Data) (v : ℝ) (hroot : 0 < x root) (hv : 0 < v)
    (hmass : ∑ a, x a ≤ v) (henergy : (N).energy x < (x root)^3 / (8*v))
    (a : Data) (ha : a ∈ (PS).payload) (hreach : (N).Reachable root a) :
    ∃ c, (a,c) ∈ (AM).pairs ∧ c ∈ (PS).seeds ∧
      (N).Reachable root c ∧ x root / 2 < x c := by
  have hc := (reachable_completion terminal initial seed P E block H hH S hcover
    x hx root v hroot hv hmass henergy a hreach).1
  obtain ⟨c,hac⟩ := hc.attachment_source ha
  have hreachc := hreach.tail (attachment_step terminal initial seed P E block H hH S hcover hac)
  exact ⟨c,hac,(AM).right_mem _ hac,hreachc,
    (N).reachable_weight_gt_half x hx root v hroot hv hmass henergy hreachc⟩

/-- One energy premise supplies both local incidence completion and
actual finite horizontal rows throughout the reachable master domain. -/
theorem of_small_energy (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a)
    (root : Data) (v : ℝ) (hroot : 0 < x root) (hv : 0 < v)
    (hmass : ∑ a, x a ≤ v) (henergy : (N).energy x < (x root)^3 / (8*v)) :
    (∀ a, (N).Reachable root a →
      IncidenceComplete terminal initial seed P E block H hH S hcover a ∧ x root / 2 < x a) ∧
    (∀ a ∈ vertices E (outer H) (masters terminal) S, (N).Reachable root a →
      ∃ C : FiniteHorizontalCycles.Cycle (HM) ((N).Reachable root) a,
        ∀ i, x root / 2 < x (C.vertex i)) :=
  ⟨fun a ha => reachable_completion terminal initial seed P E block H hH S hcover
      x hx root v hroot hv hmass henergy a ha,
    fun a ha hr => horizontal_cycle_of_small_energy terminal initial seed P E block H hH S hcover
      x hx root v hroot hv hmass henergy a ha hr⟩

end TuranUniversality.StructuralThree.StructuralEffectiveCompletion
