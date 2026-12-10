module

public import TuranUniversality.StructuralThree.FiniteZeroGainPaths
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-! # Summable zero-gain row components and the finite-label R1 argument

The row carrier may be infinite. Summability makes each positive
superlevel set finite, so exact gain-two transfers reach a terminal row.
A finite row-label graph satisfying R1 then supplies an initial row by a
minimal-label argument. Actual predecessor/successor uniqueness identifies
the whole row component with the resulting finite directed interval.

R1 is an explicit property of the supplied finite label graph; this file
does not assert it for a universal machine. Local transfer and required
incidence laws are pointwise laws, suitable for a countable zero-energy
limit once its physical-to-effective extraction has been established.
-/

namespace TuranUniversality.StructuralThree.SummableCausalComponents

open Relation

universe u v
variable {Row : Type u} {Label : Type v}

def Connected (next : Row → Row → Prop) : Row → Row → Prop :=
  ReflTransGen fun a b => next a b ∨ next b a

theorem connected_symm {next : Row → Row → Prop} {a b : Row} (h : Connected next a b) :
    Connected next b a := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.head h.symm

/-- Summable real weights have finite positive superlevel sets, with
no countability or global sign assumption on the ambient type. -/
theorem finite_superlevel (x : Row → ℝ) (hsum : Summable x) (ε : ℝ) (hε : 0 < ε) :
    {a | ε ≤ x a}.Finite := by
  have hevent : ∀ᶠ a in Filter.cofinite, x a < ε :=
    hsum.tendsto_cofinite_zero.eventually (eventually_lt_nhds hε)
  have hf := Filter.mem_cofinite.mp hevent
  simpa only [Set.compl_ofPred, not_lt] using hf

theorem horizontal_component_finite (horizontal : Row → Row → Prop)
    (x : Row → ℝ) (hsum : Summable x)
    (hunit : ∀ a b, horizontal a b → x a = x b) (a : Row) (ha : 0 < x a) :
    {z | Connected horizontal a z}.Finite := by
  apply (finite_superlevel x hsum (x a) ha).subset
  intro z hz
  have heq : x a = x z := by
    induction hz with
    | refl => rfl
    | tail _ h ih => exact ih.trans (h.elim (hunit _ _) (fun h => (hunit _ _ h).symm))
  exact heq.le

theorem positive_iff (next : Row → Row → Prop) (x : Row → ℝ)
    (hgain : ∀ a b, next a b → x b = 2*x a)
    {a b : Row} (h : ReflTransGen next a b) : 0 < x a ↔ 0 < x b := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    rw [hgain _ _ h]
    constructor
    · intro hp
      have := ih.mp hp
      linarith
    · intro hp
      apply ih.mpr
      linarith

theorem forward_weight_le (next : Row → Row → Prop) (x : Row → ℝ)
    (hgain : ∀ a b, next a b → x b = 2*x a)
    {a b : Row} (ha : 0 < x a) (h : ReflTransGen next a b) : x a ≤ x b := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    rw [hgain _ _ h]
    linarith

theorem forward_finite (next : Row → Row → Prop) (x : Row → ℝ)
    (hsum : Summable x) (hgain : ∀ a b, next a b → x b = 2*x a)
    (a : Row) (ha : 0 < x a) : {z | ReflTransGen next a z}.Finite :=
  (finite_superlevel x hsum (x a) ha).subset fun _ hz => forward_weight_le next x hgain ha hz

/-- Finite total mass excludes an infinite positive forward gain chain.
Every required outgoing incidence is local data, not a termination input. -/
theorem exists_terminal (next : Row → Row → Prop) (terminal : Row → Bool)
    (x : Row → ℝ) (hsum : Summable x)
    (hgain : ∀ a b, next a b → x b = 2*x a)
    (hout : ∀ a, 0 < x a → terminal a = false → ∃ b, next a b)
    (a : Row) (ha : 0 < x a) : ∃ b, ReflTransGen next a b ∧ terminal b = true := by
  classical
  let s := (forward_finite next x hsum hgain a ha).toFinset
  have haS : a ∈ s := (Set.Finite.mem_toFinset _).mpr (ReflTransGen.refl (r := next) (a := a))
  obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image s x ⟨a,haS⟩
  have hab : ReflTransGen next a b := (Set.Finite.mem_toFinset _).mp hb
  have hxb : 0 < x b := (positive_iff next x hgain hab).mp ha
  refine ⟨b,hab,?_⟩
  by_contra hn
  obtain ⟨c,hbc⟩ := hout b hxb (Bool.eq_false_iff.mpr hn)
  have hcS : c ∈ s := (Set.Finite.mem_toFinset _).mpr (hab.tail hbc)
  have hc := hmax c hcS
  have heq := hgain _ _ hbc
  linarith

/-- R1 on the finite labeled-row graph: no nonempty cycle can reach a
terminal labeled row. The actual row carrier need not be finite. -/
def NoCycleToTerminal (step : Label → Label → Prop) (terminal : Label → Prop) : Prop :=
  ∀ a b, terminal b → ReflTransGen step a b → ¬ TransGen step a a

/-- Finite labels plus R1 forbid an infinite actual backward history
ending at a terminal row, even when its masses could decrease to zero. -/
theorem exists_source_before [Fintype Label]
    (next : Row → Row → Prop) (label : Row → Label)
    (step : Label → Label → Prop) (terminal : Label → Prop)
    (hsound : ∀ a b, next a b → step (label a) (label b))
    (hR1 : NoCycleToTerminal step terminal)
    (a b : Row) (hab : ReflTransGen next a b) (hb : terminal (label b)) :
    ∃ c, ReflTransGen next c a ∧ ¬ ∃ d, next d c := by
  classical
  let : Preorder Label :=
    { le := fun l m => ReflTransGen step m l
      le_refl := fun _ => .refl
      le_trans := fun _ _ _ h₁ h₂ => h₂.trans h₁ }
  let s : Finset Label := Finset.univ.filter fun l => ∃ c, label c = l ∧ ReflTransGen next c a
  have haS : label a ∈ s := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,rfl,.refl⟩
  obtain ⟨l,_,hl⟩ := Finset.exists_le_maximal s haS
  obtain ⟨c,hcl,hca⟩ := (Finset.mem_filter.mp hl.1).2
  refine ⟨c,hca,?_⟩
  rintro ⟨d,hdc⟩
  have hdS : label d ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,d,rfl,hca.head hdc⟩
  have hdcL : ReflTransGen step (label d) l := by
    rw [← hcl]
    exact .single (hsound _ _ hdc)
  have hreturn : ReflTransGen step l (label d) := hl.2 hdS hdcL
  have hcycle : TransGen step (label c) (label c) := by
    rw [← hcl] at hreturn
    exact TransGen.tail' hreturn (hsound _ _ hdc)
  exact hR1 (label c) (label b) hb ((hca.trans hab).lift label hsound) hcycle

theorem component_from_source (next : Row → Row → Prop)
    (hleft : Relator.LeftUnique next) (c : Row) (hsource : ¬ ∃ d, next d c)
    (z : Row) : Connected next c z ↔ ReflTransGen next c z := by
  constructor
  · intro hz
    induction hz with
    | refl => exact .refl
    | @tail z y _ hzy ih =>
      rcases hzy with hf | hr
      · exact ih.tail hf
      · rcases ih.cases_tail with heq | ⟨d,hcd,hdz⟩
        · exact False.elim (hsource ⟨y,heq ▸ hr⟩)
        · have hyd : y = d := hleft hr hdz
          exact hyd ▸ hcd
  · exact ReflTransGen.mono (fun _ _ h => Or.inl h) c z

/-- Every vertex in a complete matching component lies between its
actual source and sink. This identifies the whole component, including
all actual reverse incidences. -/
theorem component_interval (next : Row → Row → Prop)
    (hleft : Relator.LeftUnique next) (hright : Relator.RightUnique next)
    (c a b : Row) (hca : ReflTransGen next c a) (hab : ReflTransGen next a b)
    (hsource : ¬ ∃ d, next d c) (hsink : ¬ ∃ d, next b d) (z : Row) :
    Connected next a z ↔ ReflTransGen next c z ∧ ReflTransGen next z b := by
  have hcaC : Connected next c a := (component_from_source next hleft c hsource a).mpr hca
  constructor
  · intro haz
    have hcz := (component_from_source next hleft c hsource z).mp (hcaC.trans haz)
    refine ⟨hcz,?_⟩
    rcases ReflTransGen.total_of_right_unique hright hcz (hca.trans hab) with hzb | hbz
    · exact hzb
    · have hzb : z = b := (reflTransGen_iff_eq (fun d hd => hsink ⟨d,hd⟩)).mp hbz
      exact hzb ▸ ReflTransGen.refl
  · rintro ⟨hcz,_⟩
    exact (connected_symm hcaC).trans ((component_from_source next hleft c hsource z).mpr hcz)

/-- The countable-limit row conclusion: local zero-transfer laws,
summable mass, finite labels and R1 force a finite entire component
between an actual initial and an actual terminal row. -/
theorem finite_initial_terminal_component [Fintype Label]
    (next : Row → Row → Prop) (initial terminal : Row → Bool)
    (label : Row → Label) (step : Label → Label → Prop) (terminalLabel : Label → Prop)
    (x : Row → ℝ) (hsum : Summable x)
    (hgain : ∀ a b, next a b → x b = 2*x a)
    (hleft : Relator.LeftUnique next) (hright : Relator.RightUnique next)
    (hin : ∀ a, 0 < x a → initial a = false → ∃ b, next b a)
    (hout : ∀ a, 0 < x a → terminal a = false → ∃ b, next a b)
    (hboundary : ∀ a b, next a b → terminal a = false)
    (hsound : ∀ a b, next a b → step (label a) (label b))
    (hterminalLabel : ∀ b, terminal b = true → terminalLabel (label b))
    (hR1 : NoCycleToTerminal step terminalLabel)
    (a : Row) (ha : 0 < x a) :
    ∃ c b, initial c = true ∧ terminal b = true ∧
      ReflTransGen next c a ∧ ReflTransGen next a b ∧
      {z | Connected next a z}.Finite ∧
      ∀ z, Connected next a z ↔ ReflTransGen next c z ∧ ReflTransGen next z b := by
  obtain ⟨b,hab,hbt⟩ := exists_terminal next terminal x hsum hgain hout a ha
  obtain ⟨c,hca,hsource⟩ := exists_source_before next label step terminalLabel hsound hR1
    a b hab (hterminalLabel b hbt)
  have hxc : 0 < x c := (positive_iff next x hgain hca).mpr ha
  have hci : initial c = true := by
    by_contra hn
    exact hsource (hin c hxc (Bool.eq_false_iff.mpr hn))
  have hsink : ¬ ∃ d, next b d := by
    rintro ⟨d,hbd⟩
    have hf := hboundary _ _ hbd
    simp only [hbt, Bool.true_eq_false] at hf
  have hinterval := component_interval next hleft hright c a b hca hab hsource hsink
  refine ⟨c,b,hci,hbt,hca,hab,?_,hinterval⟩
  exact (forward_finite next x hsum hgain c hxc).subset fun z hz => (hinterval z).mp hz |>.1

end TuranUniversality.StructuralThree.SummableCausalComponents
