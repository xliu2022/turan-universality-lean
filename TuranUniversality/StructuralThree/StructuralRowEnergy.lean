module

public import TuranUniversality.StructuralThree.StructuralCausalCylinder
public import TuranUniversality.StructuralThree.StructuralZeroMasterComponents

/-!
# Quantitative complete rows and genuine predecessors

The estimates start at any actual master, with no payload hypothesis.
The fixed cubic threshold gives its whole horizontal row and the incoming
time edge at every noninitial starting master.  The actual predecessor
retains more than one third of the starting mass.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.FiniteHorizontalCycles

open Weighted
universe u
variable {Data : Type u} [DecidableEq Data] {U : Finset Data}

def Cycle.eraseReach {H : PartialMatching U U} {Reach : Data → Prop} {a : Data}
    (C : Cycle H Reach a) : Cycle H (fun _ => True) a where
  length := C.length
  positive := C.positive
  length_le_reachable := by simpa [reachableVertices] using C.length_le
  vertex := C.vertex
  start_eq := C.start_eq
  periodic := C.periodic
  distinct := C.distinct
  mem := C.mem
  reachable := fun _ => trivial
  edge := C.edge

omit [DecidableEq Data] in
theorem Cycle.vertex_unique {H : PartialMatching U U} {Reach Reach' : Data → Prop} {a : Data}
    (C : Cycle H Reach a) (D : Cycle H Reach' a) (i : ℕ) : C.vertex i = D.vertex i := by
  induction i with
  | zero => exact C.start_eq.trans D.start_eq.symm
  | succ i ih => exact congrArg Prod.snd (H.left_injective (C.edge i) (D.edge i) ih)

omit [DecidableEq Data] in
theorem Cycle.length_unique {H : PartialMatching U U} {Reach Reach' : Data → Prop} {a : Data}
    (C : Cycle H Reach a) (D : Cycle H Reach' a) : C.length = D.length := by
  apply Nat.le_antisymm
  · exact CommutingHorizontalRows.length_le_of_return C D.positive
      ((C.vertex_unique D D.length).trans D.closes)
  · exact CommutingHorizontalRows.length_le_of_return D C.positive
      ((D.vertex_unique C C.length).trans C.closes)

end TuranUniversality.StructuralThree.FiniteHorizontalCycles

namespace TuranUniversality.StructuralThree.StructuralRowEnergy

open scoped BigOperators
open StructuralPhysicalTypes DecodedMatchingExtraction RootedGraphSplit
  StructuralLocalCompiler StructuralHorizontalEnergy StructuralTimeExtraction
  StructuralPhysicalDefect StructuralTimeEnergy StructuralCausalCylinder
  StructuralEffectiveCompletion FiniteHorizontalCycles EffectiveEnergy

universe u v w
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  {Data : Type w} [Fintype Data] [DecidableEq Data]
  {n : ℕ} (P : RGraph (Fin n) 3)
  (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
  (H : RGraph (Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free
    (StructuralCausalRules.rootedFamily terminal initial seed P E block) H)
  (S : Finset Data) (hcover : Covered (outer H) S)

set_option backward.isDefEq.respectTransparency false

local notation "hL" => StructuralCausalRules.local_avoidance terminal initial seed P E block H hH
local notation "D" => totalDefect terminal initial seed P E block H hL S hcover
local notation "N" => fullNetwork terminal initial seed P E block H hL S hcover
local notation "HM" => typedHorizontal terminal initial seed P E block H hL S hcover
local notation "VM" => typedVertical terminal initial seed P E block H hL S hcover
local notation "Masters" => vertices E (outer H) (masters terminal) S

omit [Fintype Data] in
theorem network_small (x : Data → ℝ) (a : Data) (ha : 0 < x a)
    (hD : D x < (x a)^3 / 256) : (N).energy x < (x a)^3 / 8 := by
  have h := fullNetwork_energy_le_eight terminal initial seed P E block H hL S hcover x
  nlinarith [pow_pos ha 3]

omit [Fintype Data] in
theorem cycle_reachable {Reach : Data → Prop} {a : Data} (C : Cycle HM Reach a) (i : ℕ) :
    (N).Reachable a (C.vertex i) := by
  induction i with
  | zero => rw [C.start_eq]; exact .refl
  | succ i ih =>
    exact ih.tail (horizontal_step terminal initial seed P E block H hL S hcover (C.edge i))

theorem cycle_of_small_defect (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a)
    (hmass : ∑ a, x a ≤ 1) (a : Data) (ha : a ∈ Masters) (hxa : 0 < x a)
    (hD : D x < (x a)^3 / 256) :
    ∃ C : Cycle HM (fun _ => True) a, ∀ i, x a / 2 < x (C.vertex i) := by
  obtain ⟨C, hc⟩ := horizontal_cycle_of_small_energy terminal initial seed P E block H hL S hcover
    x hx a 1 hxa (by norm_num) hmass
    (by simpa using network_small terminal initial seed P E block H hH S hcover x a hxa hD)
    a ha (.refl)
  exact ⟨C.eraseReach, hc⟩

theorem outgoing_of_small_defect (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a)
    (hmass : ∑ a, x a ≤ 1) {a : Data} {Reach : Data → Prop} (C : Cycle HM Reach a)
    (hxa : 0 < x a) (hD : D x < (x a)^3 / 256)
    (ha : masterFlag terminal E H terminal a = false) :
    ∀ i, ∃ b, (C.vertex i, b) ∈ (VM).pairs := by
  intro i
  have hf := (CommutingHorizontalRows.label_constant C (masterFlag terminal E H terminal)
    (actual_flag_preservation terminal initial seed P E block H hH S hcover).1 i).trans ha
  have hc := (reachable_completion terminal initial seed P E block H hL S hcover x hx a 1
    hxa (by norm_num) hmass
    (by simpa using network_small terminal initial seed P E block H hH S hcover x a hxa hD)
    (C.vertex i) (cycle_reachable terminal initial seed P E block H hH S hcover C i)).1
  exact hc.vertical_source (nonterminal_mem_of_flag terminal E H S (C.mem i) hf)

theorem transport_of_small_defect (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a)
    (hmass : ∑ a, x a ≤ 1) {a b : Data}
    (C : Cycle HM (fun _ => True) a) (Q : Cycle HM (fun _ => True) b)
    (hxa : 0 < x a) (hD : D x < (x a)^3 / 256) (hab : (a, b) ∈ (VM).pairs) :
    C.length = Q.length ∧ ∀ i, (C.vertex i, Q.vertex i) ∈ (VM).pairs := by
  have hout := outgoing_of_small_defect terminal initial seed P E block H hH S hcover
    x hx hmass C hxa hD (vertical_source_flag terminal initial seed P E block H hH S hcover hab)
  have hcomm := actual_commutes terminal initial seed P E block H hH S hcover
  exact ⟨CommutingHorizontalRows.length_eq C Q hcomm hout hab,
    CommutingHorizontalRows.vertical_at_every_position C Q hcomm hout hab⟩

omit [Fintype Data] in
theorem vertical_residual (x : Data → ℝ) {a b : Data} (hab : (a, b) ∈ (VM).pairs) :
    (2 * x a - x b)^2 ≤ 8 * D x := by
  obtain ⟨e, he, hs, ht, hd⟩ := vertical_edge_id terminal initial seed P E block H hH S hcover hab
  have h := (N).residual_sq_le_energy x he
  rw [(N).residual_doubling x hd, hs, ht] at h
  exact h.trans (fullNetwork_energy_le_eight terminal initial seed P E block H hL S hcover x)

/-- Every genuine noninitial master has an actual incoming time edge
below the fixed threshold.  The predecessor is still quantitatively heavy. -/
theorem predecessor_of_small_defect (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a)
    (hmass : ∑ a, x a ≤ 1) (a : Data) (ha : a ∈ Masters) (hxa : 0 < x a)
    (hD : D x < (x a)^3 / 256) (hinit : masterFlag terminal E H initial a = false) :
    ∃ b, (b, a) ∈ (VM).pairs ∧ b ∈ Masters ∧ x a / 3 < x b := by
  obtain ⟨s, hs⟩ := declared_of_master_mem terminal E H S ha
  have hsf : initial s = false := by rwa [masterFlag_declared terminal E H initial hs] at hinit
  have hcenter : a ∈ vertices E (outer H) (timeCenters terminal initial) S :=
    (mem_vertices E (outer H) (timeCenters terminal initial) S a).mpr
      ⟨vertices_subset E (outer H) (masters terminal) S ha, master terminal s,
        (master_mem_timeCenters terminal initial s).mpr hsf, hs⟩
  have hc := (reachable_completion terminal initial seed P E block H hL S hcover x hx a 1
    hxa (by norm_num) hmass
    (by simpa using network_small terminal initial seed P E block H hH S hcover x a hxa hD)
    a (.refl)).1
  obtain ⟨b, hb⟩ := hc.vertical_target hcenter
  refine ⟨b, hb, vertices_mono E (outer H) (nonterminalMasters terminal) (masters terminal) S
    (nonterminalMasters_subset terminal) ((VM).left_mem _ hb), ?_⟩
  have hr := vertical_residual terminal initial seed P E block H hH S hcover x hb
  have hle : x a ≤ 1 := (Finset.single_le_sum (fun b _ => hx b) (Finset.mem_univ a)).trans hmass
  have hcube : (x a)^3 ≤ (x a)^2 := by nlinarith [mul_nonneg (sq_nonneg (x a)) (sub_nonneg.mpr hle)]
  by_contra hn
  have hb' : x b ≤ x a / 3 := le_of_not_gt hn
  have hdiff : x a / 3 ≤ x a - 2 * x b := by linarith
  have hsquare := (sq_le_sq₀ (by positivity : 0 ≤ x a / 3) (by linarith)).mpr hdiff
  nlinarith only [hD, hr, hcube, hsquare, sq_nonneg (x a)]

end TuranUniversality.StructuralThree.StructuralRowEnergy
