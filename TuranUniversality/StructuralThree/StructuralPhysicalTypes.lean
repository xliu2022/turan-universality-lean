module

public import TuranUniversality.StructuralThree.ComputationalGrammar
public import TuranUniversality.StructuralThree.RootScalar

@[expose] public section

/-! # The seven physical modules and their concrete type domains

There is one master and one horizontal port for every state, one output
port for every nonterminal state, and the payload, phase-port and neutral
types. Initial and terminal roles are encoded by the actual finite state
predicates. This instantiates the computational catalogue and the scalar
module domains; a causal transition table is a separate input.
-/

namespace TuranUniversality.StructuralThree.StructuralPhysicalTypes

universe u

abbrev Nonterminal (State : Type u) (terminal : State → Bool) :=
  {s : State // terminal s = false}

/-- Disjoint physical sorts, with no output type for terminal states. -/
abbrev Kind (State : Type u) (terminal : State → Bool) :=
  State ⊕ (State ⊕ (Nonterminal State terminal ⊕ Fin 3))

abbrev Module := Fin 7
abbrev Block := Option Module

variable {State : Type u} (terminal : State → Bool)

abbrev master (s : State) : Kind State terminal := .inl s
abbrev horizontal (s : State) : Kind State terminal := .inr (.inl s)
abbrev output (s : Nonterminal State terminal) : Kind State terminal := .inr (.inr (.inl s))
abbrev payload : Kind State terminal := .inr (.inr (.inr 0))
abbrev phase : Kind State terminal := .inr (.inr (.inr 1))
abbrev neutral : Kind State terminal := .inr (.inr (.inr 2))

variable [Fintype State] [DecidableEq State]

omit [DecidableEq State] in
theorem kind_card : Fintype.card (Kind State terminal) =
    2 * Fintype.card State + Fintype.card (Nonterminal State terminal) + 3 := by
  simp only [Kind, Fintype.card_sum, Fintype.card_fin]
  omega

omit [DecidableEq State] in
theorem kind_card_ge_three : 3 ≤ Fintype.card (Kind State terminal) := by
  rw [kind_card]
  omega

def masters : Finset (Kind State terminal) := Finset.univ.image (master terminal)
def horizontals : Finset (Kind State terminal) := Finset.univ.image (horizontal terminal)
def outputs : Finset (Kind State terminal) := Finset.univ.image (output terminal)

def nonterminalMasters : Finset (Kind State terminal) :=
  Finset.univ.image (fun s : Nonterminal State terminal => master terminal s.val)

def timeHorizontals : Finset (Kind State terminal) :=
  Finset.univ.image (fun s : Nonterminal State terminal => horizontal terminal s.val)

def timeCenters (initial : State → Bool) : Finset (Kind State terminal) :=
  (Finset.univ.filter fun s => initial s = false).image (master terminal)

/-- Only initial states explicitly carrying a seed flag are eligible seeds. -/
def seeds (initial seed : State → Bool) : Finset (Kind State terminal) :=
  (Finset.univ.filter fun s => initial s = true ∧ seed s = true).image (master terminal)

@[simp] theorem master_mem (s : State) : master terminal s ∈ masters terminal := by
  simp [masters]

@[simp] theorem horizontal_mem (s : State) : horizontal terminal s ∈ horizontals terminal := by
  simp [horizontals]

@[simp] theorem output_mem (s : Nonterminal State terminal) : output terminal s ∈ outputs terminal := by
  simp [outputs]

@[simp] theorem master_mem_timeCenters (initial : State → Bool) (s : State) :
    master terminal s ∈ timeCenters terminal initial ↔ initial s = false := by
  simp [timeCenters]

@[simp] theorem horizontal_mem_timeHorizontals (s : State) :
    horizontal terminal s ∈ timeHorizontals terminal ↔ terminal s = false := by
  simp [timeHorizontals]

@[simp] theorem master_mem_seeds (initial seed : State → Bool) (s : State) :
    master terminal s ∈ seeds terminal initial seed ↔ initial s = true ∧ seed s = true := by
  simp [seeds]

@[simp] theorem payload_not_seeds (initial seed : State → Bool) :
    payload terminal ∉ seeds terminal initial seed := by
  simp [seeds, payload, master]

@[simp] theorem phase_not_seed_side (initial seed : State → Bool) :
    phase terminal ∉ insert (payload terminal) (seeds terminal initial seed) := by
  simp [seeds, phase, payload, master]

theorem nonterminalMasters_subset : nonterminalMasters terminal ⊆ masters terminal := by
  intro k hk
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hk
  exact master_mem terminal s.val

theorem timeCenters_subset (initial : State → Bool) :
    timeCenters terminal initial ⊆ masters terminal := by
  intro k hk
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hk
  exact master_mem terminal s

theorem timeHorizontals_subset : timeHorizontals terminal ⊆ horizontals terminal := by
  intro k hk
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hk
  exact horizontal_mem terminal s.val

theorem seeds_subset (initial seed : State → Bool) :
    seeds terminal initial seed ⊆ masters terminal := by
  intro k hk
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hk
  exact master_mem terminal s

theorem masters_horizontals_disjoint : Disjoint (masters terminal) (horizontals terminal) := by
  apply Finset.disjoint_left.mpr
  intro k hk hl
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hk
  simp [horizontals, master, horizontal] at hl

theorem masters_outputs_disjoint : Disjoint (masters terminal) (outputs terminal) := by
  apply Finset.disjoint_left.mpr
  intro k hk hl
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hk
  simp [outputs, master, output] at hl

theorem phase_sides_disjoint (initial seed : State → Bool) :
    Disjoint (insert (payload terminal) (seeds terminal initial seed)) {phase terminal} := by
  exact Finset.disjoint_singleton_right.mpr (phase_not_seed_side terminal initial seed)

/-- The exact copied-state pairs, rather than arbitrary compatibility relations. -/
def jCopies : Finset (Kind State terminal × Kind State terminal) :=
  Finset.univ.image (fun s : State => (master terminal s, horizontal terminal s))

def kCopies : Finset (Kind State terminal × Kind State terminal) :=
  Finset.univ.image (fun s : Nonterminal State terminal => (master terminal s.val, output terminal s))

@[simp] theorem mem_jCopies (s t : State) :
    (master terminal s, horizontal terminal t) ∈ jCopies terminal ↔ s = t := by
  simp [jCopies]

@[simp] theorem mem_kCopies (s : State) (t : Nonterminal State terminal) :
    (master terminal s, output terminal t) ∈ kCopies terminal ↔ s = t.val := by
  simp only [kCopies, Finset.mem_image, Finset.mem_univ, true_and,
    master, output, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq]
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact hr.symm
  · intro h
    exact ⟨t,h.symm,rfl⟩

/-- A concrete schema for the computational capacity, copying and coherence rules. -/
def schema (initial : State → Bool) : ComputationalGrammar.Schema (Kind State terminal) Block where
  masters := masters terminal
  horizontals := horizontals terminal
  kSources := nonterminalMasters terminal
  outputs := outputs terminal
  timeCenters := timeCenters terminal initial
  timeHorizontals := timeHorizontals terminal
  jCopies := jCopies terminal
  kCopies := kCopies terminal
  jc := some 0
  rc := some 1
  kc := some 2
  time := some 3

/-- The actual scalar domains of Jc, Rc, Kc, time, J, F and G. -/
def modules (initial seed : State → Bool) : Module → ModuleData (Kind State terminal) :=
  fun e => if e = 0 then
    ⟨masters terminal, horizontals terminal, masters_horizontals_disjoint terminal⟩
  else if e = 1 then
    ⟨horizontals terminal, masters terminal, (masters_horizontals_disjoint terminal).symm⟩
  else if e = 2 then
    ⟨nonterminalMasters terminal, outputs terminal,
      (masters_outputs_disjoint terminal).mono_left (nonterminalMasters_subset terminal)⟩
  else if e = 3 then
    ⟨timeCenters terminal initial, timeHorizontals terminal ∪ outputs terminal,
      Finset.disjoint_union_right.mpr
        ⟨((masters_horizontals_disjoint terminal).mono_left
          (timeCenters_subset terminal initial)).mono_right (timeHorizontals_subset terminal),
         (masters_outputs_disjoint terminal).mono_left (timeCenters_subset terminal initial)⟩⟩
  else
    ⟨insert (payload terminal) (seeds terminal initial seed), {phase terminal},
      phase_sides_disjoint terminal initial seed⟩

theorem phase_modules_equal (initial seed : State → Bool) :
    modules terminal initial seed 4 = modules terminal initial seed 5 ∧
      modules terminal initial seed 5 = modules terminal initial seed 6 := by
  simp [modules]

theorem terminal_no_output (s : State) (hs : terminal s = true) :
    master terminal s ∉ nonterminalMasters terminal := by
  simp [nonterminalMasters, hs]

theorem initial_no_time_center (initial : State → Bool) (s : State) (hs : initial s = true) :
    master terminal s ∉ timeCenters terminal initial := by
  simp [hs]

end TuranUniversality.StructuralThree.StructuralPhysicalTypes
