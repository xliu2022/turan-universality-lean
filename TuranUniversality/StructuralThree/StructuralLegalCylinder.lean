module

public import TuranUniversality.StructuralThree.StructuralCausalCylinder
public import TuranUniversality.StructuralThree.CausalWindowSemantics
public import TuranUniversality.StructuralThree.StructuralWindowCompiler
public import Mathlib.Data.Nat.Periodic

@[expose] public section

/-! # Finite transition tables read on actual cylinder coordinates

The labels here are the actual singleton master declarations in the source
hypergraph. Horizontal coordinates wrap modulo the proved row width, so
short cycles and windows crossing a seam are included. Every coordinate
copy of a compiled present-arrow window obeys its supplied finite table.
Correctness of any particular machine table remains a separate obligation.
-/

namespace TuranUniversality.StructuralThree.StructuralLegalCylinder

open StructuralPhysicalTypes RootedGraphSplit StructuralCausalCylinder
  StructuralHorizontalEnergy StructuralTimeExtraction ComputationalArrows
  CausalWindowGrammar DecodedGuardedPatterns

universe u v w
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  {Data : Type w} [DecidableEq Data]
  {n : ℕ} (P : RGraph (Fin n) 3)
  (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
  (H : RGraph (Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free
    (StructuralCausalRules.rootedFamily terminal initial seed P E block) H)
  (S : Finset Data) (hcover : DecodedMatchingExtraction.Covered (outer H) S)

set_option backward.isDefEq.respectTransparency false

local notation "hL" => StructuralCausalRules.local_avoidance terminal initial seed P E block H hH
local notation "HM" => typedHorizontal terminal initial seed P E block H hL S hcover
local notation "VM" => typedVertical terminal initial seed P E block H hL S hcover
local notation "Cert" => Certificate terminal initial seed P E block H hH S hcover

variable {x : Data → ℝ} {p c b : Data}
  (C : Certificate terminal initial seed P E block H hH S hcover x p c b)

abbrev Cell (C0 : Cert x p c b) :=
  Fin (C0.cylinder.height + 1) × Fin C0.cylinder.width

/-- The actual declared state at a numbered cylinder cell. -/
noncomputable def state (z : Cell terminal initial seed P E block H hH S hcover C) : State :=
  Classical.choose (declared_of_master_mem terminal E H S (C.cylinder.cell_mem z))

theorem state_declared (z : Cell terminal initial seed P E block H hH S hcover C) :
    GuardedRootCode.candidates E (outer H) (C.cylinder.cell z) =
      {master terminal (state terminal initial seed P E block H hH S hcover C z)} :=
  Classical.choose_spec (declared_of_master_mem terminal E H S (C.cylinder.cell_mem z))

/-- The oriented horizontal neighbor, including the cyclic seam. -/
def HorizontalCoordinates
    (z z' : Cell terminal initial seed P E block H hH S hcover C) : Prop :=
  z.1 = z'.1 ∧ z'.2.val = (z.2.val + 1) % C.cylinder.width

/-- Corresponding positions in two successive time rows. -/
def VerticalCoordinates
    (z z' : Cell terminal initial seed P E block H hH S hcover C) : Prop :=
  z'.1.val = z.1.val + 1 ∧ z.2 = z'.2

theorem row_vertex_mod (t : Fin (C.cylinder.height + 1)) (i : ℕ) :
    (C.cylinder.row t).vertex (i % C.cylinder.width) = (C.cylinder.row t).vertex i := by
  have hp : Function.Periodic (C.cylinder.row t).vertex C.cylinder.width := by
    intro j
    simpa only [C.cylinder.width_eq] using (C.cylinder.row t).periodic j
  exact hp.map_mod_nat i

theorem horizontal_coordinates_arrow
    {z z' : Cell terminal initial seed P E block H hH S hcover C}
    (hz : HorizontalCoordinates terminal initial seed P E block H hH S hcover C z z') :
    Horizontal E block (outer H) (schema terminal initial) S
      (C.cylinder.cell z) (C.cylinder.cell z') := by
  rcases z with ⟨t,i⟩
  rcases z' with ⟨s,j⟩
  obtain ⟨ht,hj⟩ := hz
  change t = s at ht
  subst s
  apply (mem_typedHorizontal terminal initial seed P E block H hL S hcover _ _).mp
  change ((C.cylinder.row t).vertex i, (C.cylinder.row t).vertex j) ∈ (HM).pairs
  change j.val = (i.val+1) % C.cylinder.width at hj
  rw [hj, row_vertex_mod]
  exact (C.cylinder.row t).edge i

theorem vertical_coordinates_arrow
    {z z' : Cell terminal initial seed P E block H hH S hcover C}
    (hz : VerticalCoordinates terminal initial seed P E block H hH S hcover C z z') :
    Vertical E block (outer H) (schema terminal initial) S
      (C.cylinder.cell z) (C.cylinder.cell z') := by
  rcases z with ⟨t,i⟩
  rcases z' with ⟨s,j⟩
  obtain ⟨ht,hj⟩ := hz
  change s.val = t.val + 1 at ht
  change i = j at hj
  subst j
  have hlt : t.val < C.cylinder.height := by have := s.isLt; omega
  let q : Fin C.cylinder.height := ⟨t.val, hlt⟩
  have hqt : q.castSucc = t := rfl
  have hqs : q.succ = s := Fin.ext ht.symm
  apply (mem_typedVertical terminal initial seed P E block H hL S hcover _ _).mp
  change ((C.cylinder.row t).vertex i, (C.cylinder.row s).vertex i) ∈ (VM).pairs
  have hv := C.cylinder.vertical q i
  rw [hqt, hqs] at hv
  exact hv

/-- A coordinate realization of a finite diagram uses only the concrete
cyclic horizontal and forward-time neighbor operations. -/
def Realizes {k h v : ℕ} (W : Window k h v)
    (f : Fin k → Cell terminal initial seed P E block H hH S hcover C) : Prop :=
  (∀ i, HorizontalCoordinates terminal initial seed P E block H hH S hcover C
    (f (W.hSource i)) (f (W.hTarget i))) ∧
  (∀ i, VerticalCoordinates terminal initial seed P E block H hH S hcover C
    (f (W.vSource i)) (f (W.vTarget i)))

/-- Legality in every coordinate copy, allowing repeated or overlapping
positions. A width smaller than the window length is included. -/
def WindowLegal {k h v : ℕ} (W : Window k h v)
    (allowed : Finset (Fin k → Kind State terminal)) : Prop :=
  ∀ f : Fin k → Cell terminal initial seed P E block H hH S hcover C,
    Realizes terminal initial seed P E block H hH S hcover C W f →
    (fun i => master terminal (state terminal initial seed P E block H hH S hcover C (f i))) ∈ allowed

/-- Actual positive-pattern avoidance proves the supplied local table
on every fully present coordinate window of the completed cylinder. -/
theorem window_legal_of_free {k h v : ℕ} (W : Window k h v)
    (allowed : Finset (Fin k → Kind State terminal))
    (hfree : Free E block (CausalWindowGrammar.family (schema terminal initial) W allowed)
      (outer H) (inner H)) :
    WindowLegal terminal initial seed P E block H hH S hcover C W allowed := by
  intro f hf
  apply CausalWindowSemantics.actual_window_legal E block (outer H) (inner H)
    (schema terminal initial) W allowed hfree S hcover
    (fun i => C.cylinder.cell (f i))
    (fun i => master terminal (state terminal initial seed P E block H hH S hcover C (f i)))
  · intro i
    exact DecodedMatchingExtraction.vertices_subset E (outer H) (masters terminal) S
      (C.cylinder.cell_mem (f i))
  · intro i
    exact master_mem terminal _
  · intro i
    exact state_declared terminal initial seed P E block H hH S hcover C (f i)
  · intro i
    exact horizontal_coordinates_arrow terminal initial seed P E block H hH S hcover C (hf.1 i)
  · intro i
    exact vertical_coordinates_arrow terminal initial seed P E block H hH S hcover C (hf.2 i)

/-- A coordinate with its natural-number column wrapped around the
proved finite horizontal period. -/
def coordinate (t : Fin (C.cylinder.height + 1)) (i : ℕ) :
    Cell terminal initial seed P E block H hH S hcover C :=
  (t, ⟨i % C.cylinder.width, Nat.mod_lt _ C.cylinder.width_pos⟩)

theorem coordinate_horizontal (t : Fin (C.cylinder.height + 1)) (i : ℕ) :
    HorizontalCoordinates terminal initial seed P E block H hH S hcover C
      (coordinate terminal initial seed P E block H hH S hcover C t i)
      (coordinate terminal initial seed P E block H hH S hcover C t (i+1)) := by
  refine ⟨rfl, ?_⟩
  change (i+1) % C.cylinder.width = (i % C.cylinder.width + 1) % C.cylinder.width
  exact (Nat.add_mod _ _ _).trans (by rw [Nat.add_mod]; simp)

theorem coordinate_vertical (t : Fin C.cylinder.height) (i : ℕ) :
    VerticalCoordinates terminal initial seed P E block H hH S hcover C
      (coordinate terminal initial seed P E block H hH S hcover C t.castSucc i)
      (coordinate terminal initial seed P E block H hH S hcover C t.succ i) := ⟨rfl,rfl⟩

/-- Every cyclic horizontal prefix, including prefixes longer than a
row and those crossing its seam, satisfies its compiled supplied table. -/
theorem prefix_legal (k : ℕ) (allowed : Finset (Fin (k+1) → Kind State terminal))
    (hfree : Free E block
      (CausalWindowGrammar.family (schema terminal initial) (prefixWindow k) allowed)
      (outer H) (inner H)) (t : Fin (C.cylinder.height + 1)) (offset : ℕ) :
    (fun i : Fin (k+1) => master terminal
      (state terminal initial seed P E block H hH S hcover C
        (coordinate terminal initial seed P E block H hH S hcover C t (offset+i.val)))) ∈ allowed := by
  apply window_legal_of_free terminal initial seed P E block H hH S hcover C
    (prefixWindow k) allowed hfree
    (fun i => coordinate terminal initial seed P E block H hH S hcover C t (offset+i.val))
  constructor
  · intro i
    simpa only [prefixWindow, Fin.val_castSucc, Fin.val_succ, Nat.add_assoc] using
      coordinate_horizontal terminal initial seed P E block H hH S hcover C t (offset+i.val)
  · intro i
    exact Fin.elim0 i

/-- Every adjacent pair of rows obeys the supplied radius-one update at
every cyclic position. In particular, the whole finite sequence of row
words is a genuine trace for that supplied table. -/
theorem radiusOne_legal (allowed : Finset (Fin 4 → Kind State terminal))
    (hfree : Free E block
      (CausalWindowGrammar.family (schema terminal initial) radiusOne allowed)
      (outer H) (inner H)) (t : Fin C.cylinder.height) (offset : ℕ) :
    (fun i : Fin 4 => master terminal
      (state terminal initial seed P E block H hH S hcover C
        (![coordinate terminal initial seed P E block H hH S hcover C t.castSucc offset,
           coordinate terminal initial seed P E block H hH S hcover C t.castSucc (offset+1),
           coordinate terminal initial seed P E block H hH S hcover C t.castSucc (offset+2),
           coordinate terminal initial seed P E block H hH S hcover C t.succ (offset+1)] i))) ∈ allowed := by
  let f : Fin 4 → Cell terminal initial seed P E block H hH S hcover C :=
    ![coordinate terminal initial seed P E block H hH S hcover C t.castSucc offset,
      coordinate terminal initial seed P E block H hH S hcover C t.castSucc (offset+1),
      coordinate terminal initial seed P E block H hH S hcover C t.castSucc (offset+2),
      coordinate terminal initial seed P E block H hH S hcover C t.succ (offset+1)]
  apply window_legal_of_free terminal initial seed P E block H hH S hcover C
    radiusOne allowed hfree f
  constructor
  · intro i
    fin_cases i
    · exact coordinate_horizontal terminal initial seed P E block H hH S hcover C t.castSucc offset
    · simpa [f, radiusOne, Nat.add_assoc] using
        coordinate_horizontal terminal initial seed P E block H hH S hcover C t.castSucc (offset+1)
  · intro i
    fin_cases i
    exact coordinate_vertical terminal initial seed P E block H hH S hcover C t (offset+1)

section Compiled

open scoped BigOperators

variable [Fintype Data]

variable (rules : List (StructuralWindowCompiler.Rule (Kind State terminal)))
  (hFull : RootedGraphPatterns.Free
    (StructuralWindowCompiler.rootedFamily terminal initial seed P E block rules) H)

local notation "hC" => StructuralWindowCompiler.causal_avoidance terminal initial seed P E block rules H hFull
local notation "hCL" => StructuralCausalRules.local_avoidance terminal initial seed P E block H hC

/-- The complete compiled-family interface: its actual positive budget
produces an embedded cylinder legal for every supplied finite table.
All window laws follow from avoidance of the same ordinary rooted
family, rather than being separately assumed of the extracted rows. -/
theorem phase_and_legal_cylinder_of_budget (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a)
    (hsupport : ∀ a, a ∉ S → x a = 0) (p : Data) (hpS : p ∈ S)
    (hp : GuardedRootCode.candidates E (outer H) p = {payload terminal})
    (u v γ : ℝ) (hu : 0 ≤ u) (hmass : ∑ a, x a ≤ v)
    (hγ : 128*u*v < γ)
    (hD : StructuralPhysicalDefect.totalDefect terminal initial seed P E block H hCL S hcover x <
      u*(x p)^3/γ) :
    ∃ c b₀ b₁, StructuralPhaseCompletion.Witness terminal initial seed E block H S p c b₀ b₁ ∧
      ∃ b t, terminal t = true ∧
        GuardedRootCode.candidates E (outer H) b = {master terminal t} ∧
        ∃ C : Certificate terminal initial seed P E block H hC S hcover x p c b,
          ∀ R ∈ rules, WindowLegal terminal initial seed P E block H hC S hcover C R.shape R.allowed := by
  obtain ⟨c,b₀,b₁,W,b,t,ht,hbs,⟨C⟩⟩ :=
    phase_and_cylinder_of_budget terminal initial seed P E block H hC S hcover
      x hx hsupport p hpS hp u v γ hu hmass hγ hD
  refine ⟨c,b₀,b₁,W,b,t,ht,hbs,C,?_⟩
  intro R hR
  exact window_legal_of_free terminal initial seed P E block H hC S hcover C R.shape R.allowed
    (StructuralWindowCompiler.window_free terminal initial seed P E block rules H hFull R hR)

end Compiled

end TuranUniversality.StructuralThree.StructuralLegalCylinder
