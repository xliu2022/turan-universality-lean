module

public import TuranUniversality.StructuralThree.StructuralBudgetCompletion
public import TuranUniversality.StructuralThree.StructuralCausalRules
public import TuranUniversality.StructuralThree.FiniteCausalCylinder

@[expose] public section

/-! # Actual equal-width cylinders forced by a physical defect budget

The stronger finite forbidden family supplies commuting squares and
horizontal boundary-flag synchronization. The actual seven-module defect
supplies all needed incidences and excludes time identifications. Therefore
the previously derived seed-to-terminal path expands into an embedded
finite array of complete horizontal rows, with real original-graph ports.
The finite state predicates are still inputs: these conclusions do not yet
identify the array with a run of the manuscript's specific machine.
-/

namespace TuranUniversality.StructuralThree.StructuralCausalCylinder

open scoped BigOperators
open StructuralPhysicalTypes DecodedMatchingExtraction RootedGraphSplit
  StructuralHorizontalEnergy StructuralTimeExtraction StructuralLocalCompiler
  StructuralPhysicalDefect StructuralTimeEnergy StructuralPositiveGain
  StructuralEffectiveCompletion StructuralBudgetCompletion ComputationalArrows
  EffectiveEnergy CommutingHorizontalRows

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
local notation "HM" => typedHorizontal terminal initial seed P E block H hL S hcover
local notation "VM" => typedVertical terminal initial seed P E block H hL S hcover
local notation "PS" => phaseSystem terminal initial seed P E block H hL S hcover
local notation "AM" => PhaseAttachment.attachment PS
local notation "N" => fullNetwork terminal initial seed P E block H hL S hcover
local notation "D" => totalDefect terminal initial seed P E block H hL S hcover
local notation "Masters" => vertices E (outer H) (masters terminal) S

/-- Read any supplied Boolean state flag at an actual declared master. -/
noncomputable def masterFlag (flag : State → Bool) (a : Data) : Bool := by
  classical
  exact decide (∃ s : State,
    GuardedRootCode.candidates E (outer H) a = {master terminal s} ∧ flag s = true)

omit [Fintype Roots] [Fintype Data] in
theorem masterFlag_declared (flag : State → Bool) {a : Data} {s : State}
    (hs : GuardedRootCode.candidates E (outer H) a = {master terminal s}) :
    masterFlag terminal E H flag a = flag s := by
  classical
  have hi : (∃ t : State,
      GuardedRootCode.candidates E (outer H) a = {master terminal t} ∧ flag t = true) ↔
      flag s = true := by
    constructor
    · rintro ⟨t, ht, hf⟩
      have hst : s = t := Sum.inl.inj (Finset.singleton_inj.mp (hs.symm.trans ht))
      exact hst ▸ hf
    · intro hf
      exact ⟨s, hs, hf⟩
  simp only [masterFlag, hi]
  cases flag s <;> simp

omit [Fintype Roots] [Fintype Data] in
theorem declared_of_master_mem {a : Data} (ha : a ∈ Masters) :
    ∃ s : State, GuardedRootCode.candidates E (outer H) a = {master terminal s} := by
  obtain ⟨_, k, hk, hdecl⟩ := (mem_vertices E (outer H) (masters terminal) S a).mp ha
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hk
  exact ⟨s, hdecl⟩

omit [Fintype Roots] [Fintype Data] in
theorem master_mem_of_declared {a : Data} {s : State} (ha : a ∈ S)
    (hs : GuardedRootCode.candidates E (outer H) a = {master terminal s}) : a ∈ Masters :=
  (mem_vertices E (outer H) (masters terminal) S a).mpr
    ⟨ha, master terminal s, master_mem terminal s, hs⟩

omit [Fintype Roots] [Fintype Data] in
theorem nonterminal_mem_of_flag {a : Data} (ha : a ∈ Masters)
    (hf : masterFlag terminal E H terminal a = false) :
    a ∈ vertices E (outer H) (nonterminalMasters terminal) S := by
  obtain ⟨s, hs⟩ := declared_of_master_mem terminal E H S ha
  have ht : terminal s = false := by rwa [masterFlag_declared terminal E H terminal hs] at hf
  refine (mem_vertices E (outer H) (nonterminalMasters terminal) S a).mpr
    ⟨vertices_subset E (outer H) (masters terminal) S ha, master terminal s, ?_, hs⟩
  exact Finset.mem_image.mpr ⟨⟨s, ht⟩, Finset.mem_univ _, rfl⟩

omit [Fintype Data] in
/-- Literal square avoidance supplies the geometric commutation law. -/
theorem actual_commutes : Commutes HM VM := by
  intro a a' b b' c haa' hab ha'b' hbc
  exact (StructuralCausalRules.commute terminal initial seed P E block H hH S hcover
    ((mem_typedHorizontal terminal initial seed P E block H hL S hcover _ _).mp haa')
    ((mem_typedVertical terminal initial seed P E block H hL S hcover _ _).mp hab)
    ((mem_typedHorizontal terminal initial seed P E block H hL S hcover _ _).mp hbc)
    ((mem_typedVertical terminal initial seed P E block H hL S hcover _ _).mp ha'b')).symm

omit [Fintype Data] in
theorem actual_flag_preservation :
    Preserves HM (masterFlag terminal E H terminal) ∧
      Preserves HM (masterFlag terminal E H initial) := by
  have hboth (a b : Data) (hab : (a, b) ∈ (HM).pairs) :
      masterFlag terminal E H terminal a = masterFlag terminal E H terminal b ∧
        masterFlag terminal E H initial a = masterFlag terminal E H initial b := by
    obtain ⟨s, hs⟩ := declared_of_master_mem terminal E H S ((HM).left_mem _ hab)
    obtain ⟨t, ht⟩ := declared_of_master_mem terminal E H S ((HM).right_mem _ hab)
    have hflags := StructuralCausalRules.horizontal_flags terminal initial seed P E block H hH
      S hcover hs ht
      ((mem_typedHorizontal terminal initial seed P E block H hL S hcover _ _).mp hab)
    simpa only [masterFlag_declared terminal E H terminal hs,
      masterFlag_declared terminal E H terminal ht, masterFlag_declared terminal E H initial hs,
      masterFlag_declared terminal E H initial ht] using hflags
  exact ⟨fun a b hab => (hboth a b hab).1, fun a b hab => (hboth a b hab).2⟩

omit [Fintype Data] in
theorem vertical_source_flag {a b : Data} (hab : (a, b) ∈ (VM).pairs) :
    masterFlag terminal E H terminal a = false := by
  obtain ⟨s, hs, hdecl⟩ := PhysicalComputationalArrows.vertical_source_nonterminal
    terminal initial E block (outer H) (inner H)
    (computational_free terminal initial seed P E block H hL) S
    ((mem_typedVertical terminal initial seed P E block H hL S hcover a b).mp hab)
  exact (masterFlag_declared terminal E H terminal hdecl).trans hs

omit [Fintype Data] in
theorem vertical_target_master {a b : Data} (hab : (a, b) ∈ (VM).pairs) : b ∈ Masters := by
  obtain ⟨hb, k, hk, hdecl⟩ :=
    (mem_vertices E (outer H) (timeCenters terminal initial) S b).mp ((VM).right_mem _ hab)
  exact (mem_vertices E (outer H) (masters terminal) S b).mpr
    ⟨hb, k, timeCenters_subset terminal initial hk, hdecl⟩

omit [Fintype Data] in
/-- A literal tagged V edge in the full physical network. -/
theorem vertical_edge_id {a b : Data} (hab : (a, b) ∈ (VM).pairs) :
    ∃ e ∈ (N).edges, (N).source e = a ∧ (N).target e = b ∧ (N).doubling e = true := by
  refine ⟨Sum.inl (Sum.inr (a,b)), ?_, rfl, rfl, rfl⟩
  exact Finset.inl_mem_disjSum.mpr (Finset.inr_mem_disjSum.mpr hab)

theorem noTimeReturn_of_budget (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a)
    (p : Data) (u v γ : ℝ) (hu : 0 ≤ u) (hmass : ∑ a, x a ≤ v)
    (hγ : 128*u*v < γ) (hD : D x < u*(x p)^3/γ) :
    FiniteCausalCylinder.NoTimeReturn HM VM ((N).Reachable p) := by
  have ha := payload_pos_of_budget terminal initial seed P E block H hL S hcover
    x p u γ (hx p) hD
  have hv : 0 < v := ha.trans_le
    ((Finset.single_le_sum (fun a _ => hx a) (Finset.mem_univ p)).trans hmass)
  apply FiniteCausalCylinder.noTimeReturn_of_small_energy N
    (fun a b hab => ⟨horizontal_step terminal initial seed P E block H hL S hcover hab,
      horizontal_step_reverse terminal initial seed P E block H hL S hcover hab⟩)
    (fun a b hab => vertical_edge_id terminal initial seed P E block H hH S hcover hab)
    x hx p v ha hv hmass
  exact fullNetwork_small_of_budget terminal initial seed P E block H hL S hcover
    x p u v γ ha hu hv hγ hD

/-- All geometric and quantitative conclusions are recorded on the
original finite vertex set. Each port below is an actual original-graph
incidence; the data table has not been replaced by an abstract model. -/
structure Certificate (x : Data → ℝ) (p c b : Data) where
  cylinder : FiniteCausalCylinder.Cylinder HM VM ((N).Reachable p) c b
  embedded : Function.Injective cylinder.cell
  size_le_support : (cylinder.height + 1) * cylinder.width ≤ S.card
  initial_row : ∀ i, ∃ s : State, initial s = true ∧
    GuardedRootCode.candidates E (outer H) ((cylinder.row 0).vertex i) = {master terminal s}
  terminal_row : ∀ i, ∃ s : State, terminal s = true ∧
    GuardedRootCode.candidates E (outer H)
      ((cylinder.row (Fin.last cylinder.height)).vertex i) = {master terminal s}
  master_mass : ∀ t i, x p/2 < x ((cylinder.row t).vertex i)
  horizontal_ports : ∀ t i, ∃ h ∈ S,
    UnitJ E block (outer H) (schema terminal initial) ((cylinder.row t).vertex i) h ∧
      x p/4 < x h
  output_ports : ∀ t : Fin cylinder.height, ∀ i, ∃ o ∈ S,
    UnitK E block (outer H) (schema terminal initial) ((cylinder.row t.castSucc).vertex i) o ∧
      x p/4 < x o

/-- An actual time path from an initial master to a terminal master
expands to the whole embedded equal-width cylinder. Local rule avoidance
and the physical budget discharge all geometry and incidence premises. -/
theorem cylinder_of_path (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a)
    (p : Data) (u v γ : ℝ) (hu : 0 ≤ u) (hmass : ∑ a, x a ≤ v)
    (hγ : 128*u*v < γ) (hD : D x < u*(x p)^3/γ)
    {c b : Data} (hc : c ∈ Masters) (hreach : (N).Reachable p c)
    (hci : masterFlag terminal E H initial c = true)
    (hbt : masterFlag terminal E H terminal b = true)
    (path : (⊤ : SimpleGraph Data).Walk c b)
    (hsteps : ∀ i : Fin path.length,
      Vertical E block (outer H) (schema terminal initial) S
        (path.getVert i) (path.getVert (i+1))) :
    Nonempty (Certificate terminal initial seed P E block H hH S hcover x p c b) := by
  classical
  let spine : Fin (path.length + 1) → Data := fun i => path.getVert i
  have hfirst : spine 0 = c := by simp [spine]
  have hlast : spine (Fin.last path.length) = b := by simp [spine]
  have hspine (i : Fin path.length) : (spine i.castSucc, spine i.succ) ∈ (VM).pairs :=
    (mem_typedVertical terminal initial seed P E block H hL S hcover _ _).mpr (hsteps i)
  have hmaster (i : Fin (path.length + 1)) : spine i ∈ Masters := by
    induction i using Fin.induction with
    | zero => simpa only [hfirst] using hc
    | succ i _ => exact vertical_target_master terminal initial seed P E block H hH S hcover (hspine i)
  have hreachable (i : Fin (path.length + 1)) : (N).Reachable p (spine i) := by
    have hchain := FiniteCausalCylinder.fin_chain_reachable spine
      (fun i => vertical_step terminal initial seed P E block H hL S hcover (hspine i))
      0 i (Fin.zero_le i)
    exact hreach.trans (by simpa only [hfirst] using hchain)
  have hcycles (i : Fin (path.length + 1)) :
      ∃ C : FiniteHorizontalCycles.Cycle HM ((N).Reachable p) (spine i),
        C.length ≤ S.card ∧ ∀ j, x p/2 < x (C.vertex j) :=
    cycle_of_budget terminal initial seed P E block H hL S hcover
      x hx p u v γ hu hmass hγ hD (spine i) (hmaster i) (hreachable i)
  choose row hrowlength hrowmass using hcycles
  have hout (a : Data) (ha : a ∈ Masters) (hpa : (N).Reachable p a)
      (hterm : masterFlag terminal E H terminal a = false) : ∃ b, (a,b) ∈ (VM).pairs :=
    (reachable_of_budget terminal initial seed P E block H hL S hcover
      x hx p u v γ hu hmass hγ hD a hpa).1.vertical_source
      (nonterminal_mem_of_flag terminal E H S ha hterm)
  let C : FiniteCausalCylinder.Cylinder HM VM ((N).Reachable p) c b := by
    simpa only [hfirst, hlast] using FiniteCausalCylinder.of_rows
      (masterFlag terminal E H terminal)
      (actual_commutes terminal initial seed P E block H hH S hcover)
      (actual_flag_preservation terminal initial seed P E block H hH S hcover).1
      hout (fun a b hab => vertical_source_flag terminal initial seed P E block H hH S hcover hab)
      spine row hspine
  have hno := noTimeReturn_of_budget terminal initial seed P E block H hH S hcover
    x hx p u v γ hu hmass hγ hD
  refine ⟨{
    cylinder := C
    embedded := C.cell_injective hno
    size_le_support := (C.size_le hno).trans
      (Finset.card_le_card (vertices_subset E (outer H) (masters terminal) S))
    initial_row := ?_
    terminal_row := ?_
    master_mass := ?_
    horizontal_ports := ?_
    output_ports := ?_ }⟩
  · intro i
    obtain ⟨s, hs⟩ := declared_of_master_mem terminal E H S ((C.row 0).mem i)
    have hflag := (C.first_row_label (masterFlag terminal E H initial)
      (actual_flag_preservation terminal initial seed P E block H hH S hcover).2 i).trans hci
    rw [masterFlag_declared terminal E H initial hs] at hflag
    exact ⟨s, hflag, hs⟩
  · intro i
    obtain ⟨s, hs⟩ := declared_of_master_mem terminal E H S ((C.row (Fin.last C.height)).mem i)
    have hflag := (C.last_row_label (masterFlag terminal E H terminal)
      (actual_flag_preservation terminal initial seed P E block H hH S hcover).1 i).trans hbt
    rw [masterFlag_declared terminal E H terminal hs] at hflag
    exact ⟨s, hflag, hs⟩
  · intro t i
    exact (reachable_of_budget terminal initial seed P E block H hL S hcover
      x hx p u v γ hu hmass hγ hD _ ((C.row t).reachable i)).2
  · intro t i
    exact horizontal_port_of_budget terminal initial seed P E block H hL S hcover
      x hx p u v γ hu hmass hγ hD _ ((C.row t).mem i) ((C.row t).reachable i)
  · intro t i
    apply output_port_of_budget terminal initial seed P E block H hL S hcover
      x hx p u v γ hu hmass hγ hD _ _ ((C.row t.castSucc).reachable i)
    exact nonterminal_mem_of_flag terminal E H S ((C.row t.castSucc).mem i)
      (vertical_source_flag terminal initial seed P E block H hH S hcover (C.vertical t i))

/-- End-to-end geometric completion in the actual graph: the payload
creates its phase, the phase supplies its seed, and the physical budget
forces an embedded initial-to-terminal cylinder containing that seed.
No separate phase threshold, effective-energy threshold, commuting law,
row synchronization or row-completion assumption remains. -/
theorem phase_and_cylinder_of_budget (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a)
    (hsupport : ∀ a, a ∉ S → x a = 0) (p : Data) (hpS : p ∈ S)
    (hp : GuardedRootCode.candidates E (outer H) p = {payload terminal})
    (u v γ : ℝ) (hu : 0 ≤ u) (hmass : ∑ a, x a ≤ v)
    (hγ : 128*u*v < γ) (hD : D x < u*(x p)^3/γ) :
    ∃ c b₀ b₁, StructuralPhaseCompletion.Witness terminal initial seed E block H S p c b₀ b₁ ∧
      ∃ b t, terminal t = true ∧
        GuardedRootCode.candidates E (outer H) b = {master terminal t} ∧
        Nonempty (Certificate terminal initial seed P E block H hH S hcover x p c b) := by
  classical
  have ha := payload_pos_of_budget terminal initial seed P E block H hL S hcover
    x p u γ (hx p) hD
  have hv : 0 < v := ha.trans_le
    ((Finset.single_le_sum (fun a _ => hx a) (Finset.mem_univ p)).trans hmass)
  have hphase := phase_small_of_budget terminal initial seed P E block H hL S hcover
    x p u v γ ha hu hv hγ hD
  have hpA : p ∈ (PS).payload :=
    (mem_phase_payload terminal initial seed P E block H hL S hcover p).mpr ⟨hpS,hp⟩
  obtain ⟨c,b₀,b₁,F,_⟩ := PhaseEnergy.completion_of_small_defect PS x hx p hpA ha v hmass hphase
  have W := StructuralPhaseCompletion.witness_of_completion terminal initial seed
    P E block H hL S hcover p c b₀ b₁ F
  obtain ⟨s, hsi, _, hcs⟩ := W.seed_declared
  have hpc : (p,c) ∈ (AM).pairs := by
    rw [PhaseAttachment.pairs_eq_singleton_of_completion PS F]
    exact Finset.mem_singleton_self _
  have hreachFull : (N).Reachable p c :=
    .single (attachment_step terminal initial seed P E block H hL S hcover hpc)
  let T := StructuralCausalTermination.arrows terminal initial seed P E block H hL S hcover
  have hreachCausal : T.network.Reachable p c :=
    .single (T.horizontal_step (Finset.mem_union_right _ hpc))
  obtain ⟨b,t,ht,hbs,path,_,_,hsteps,_⟩ :=
    StructuralCausalTermination.terminal_path_of_reachable terminal initial seed
      P E block H hL S hcover x hx p v ha hv hmass
      (causalNetwork_small_of_budget terminal initial seed P E block H hL S hcover
        x p u v γ hsupport ha hu hv hγ hD) hcs hreachCausal
  refine ⟨c,b₀,b₁,W,b,t,ht,hbs,?_⟩
  apply cylinder_of_path terminal initial seed P E block H hH S hcover
    x hx p u v γ hu hmass hγ hD
    (master_mem_of_declared terminal E H S W.members.2.1 hcs) hreachFull
    ((masterFlag_declared terminal E H initial hcs).trans hsi)
    ((masterFlag_declared terminal E H terminal hbs).trans ht) path hsteps

end TuranUniversality.StructuralThree.StructuralCausalCylinder
