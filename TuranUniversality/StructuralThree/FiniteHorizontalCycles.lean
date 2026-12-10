module

public import TuranUniversality.StructuralThree.ForwardGate
public import TuranUniversality.Weighted.Matching
public import Mathlib.Dynamics.PeriodicPts.Lemmas

@[expose] public section

/-! # Finite horizontal rows from actual matching incidences

An actual partial matching on one finite domain has a unique successor
at every reachable position whose required outgoing incidence is present.
Forward closure makes this an injective self-map of the finite reachable
domain, hence a permutation. Its orbits give actual finite horizontal
cycles, with period bounded by the size of that domain. No cycle or
termination conclusion is assumed.
-/

namespace TuranUniversality.StructuralThree.FiniteHorizontalCycles

open Weighted

universe u v
variable {Data : Type u} [DecidableEq Data] {U : Finset Data}

set_option backward.isDefEq.respectTransparency false

noncomputable def reachableVertices (U : Finset Data) (Reach : Data → Prop) : Finset Data := by
  classical
  exact U.filter Reach

omit [DecidableEq Data] in
theorem mem_reachableVertices (U : Finset Data) (Reach : Data → Prop) (a : Data) :
    a ∈ reachableVertices U Reach ↔ a ∈ U ∧ Reach a := by
  classical
  simp [reachableVertices]

omit [DecidableEq Data] in
theorem reachableVertices_card_le (U : Finset Data) (Reach : Data → Prop) :
    (reachableVertices U Reach).card ≤ U.card := by
  classical
  exact Finset.card_filter_le _ _

/-- Each actual required outgoing incidence exists. -/
def Outgoing (H : PartialMatching U U) (Reach : Data → Prop) : Prop :=
  ∀ a ∈ U, Reach a → ∃ b, (a, b) ∈ H.pairs

/-- Reachability is preserved by the actual oriented horizontal arrows. -/
def ForwardClosed (H : PartialMatching U U) (Reach : Data → Prop) : Prop :=
  ∀ a b, (a, b) ∈ H.pairs → Reach a → Reach b

noncomputable def successor (H : PartialMatching U U) (Reach : Data → Prop)
    (hout : Outgoing H Reach) (hclosed : ForwardClosed H Reach) :
    reachableVertices U Reach → reachableVertices U Reach := fun a =>
  let ha := (mem_reachableVertices U Reach a).mp a.property
  let hb := hout a ha.1 ha.2
  ⟨Classical.choose hb, (mem_reachableVertices U Reach _).mpr
    ⟨H.right_mem _ (Classical.choose_spec hb), hclosed _ _ (Classical.choose_spec hb) ha.2⟩⟩

omit [DecidableEq Data] in
theorem successor_edge (H : PartialMatching U U) (Reach : Data → Prop)
    (hout : Outgoing H Reach) (hclosed : ForwardClosed H Reach)
    (a : reachableVertices U Reach) :
    (a.val, (successor H Reach hout hclosed a).val) ∈ H.pairs :=
  Classical.choose_spec (hout a ((mem_reachableVertices U Reach a).mp a.property).1
    ((mem_reachableVertices U Reach a).mp a.property).2)

omit [DecidableEq Data] in
theorem successor_injective (H : PartialMatching U U) (Reach : Data → Prop)
    (hout : Outgoing H Reach) (hclosed : ForwardClosed H Reach) :
    Function.Injective (successor H Reach hout hclosed) := by
  intro a b hab
  apply Subtype.ext
  exact congrArg Prod.fst (H.right_injective (successor_edge H Reach hout hclosed a)
    (successor_edge H Reach hout hclosed b) (congrArg Subtype.val hab))

/-- The permutation is proved from the actual matching and finiteness;
its inverse is not an assumed predecessor or an assumed closed row. -/
noncomputable def permutation (H : PartialMatching U U) (Reach : Data → Prop)
    (hout : Outgoing H Reach) (hclosed : ForwardClosed H Reach) :
    Equiv.Perm (reachableVertices U Reach) :=
  Equiv.ofBijective (successor H Reach hout hclosed)
    ⟨successor_injective H Reach hout hclosed,
      Finite.surjective_of_injective (successor_injective H Reach hout hclosed)⟩

omit [DecidableEq Data] in
theorem permutation_edge (H : PartialMatching U U) (Reach : Data → Prop)
    (hout : Outgoing H Reach) (hclosed : ForwardClosed H Reach)
    (a : reachableVertices U Reach) :
    (a.val, (permutation H Reach hout hclosed a).val) ∈ H.pairs :=
  successor_edge H Reach hout hclosed a

omit [DecidableEq Data] in
/-- The permutation represents every actual horizontal edge on the
reachable domain, rather than merely a selected subset of such edges. -/
theorem edge_iff_permutation (H : PartialMatching U U) (Reach : Data → Prop)
    (hout : Outgoing H Reach) (hclosed : ForwardClosed H Reach)
    (a b : reachableVertices U Reach) :
    (a.val, b.val) ∈ H.pairs ↔ permutation H Reach hout hclosed a = b := by
  constructor
  · intro hab
    apply Subtype.ext
    exact congrArg Prod.snd (H.left_injective (permutation_edge H Reach hout hclosed a) hab rfl)
  · intro hab
    simpa only [hab] using permutation_edge H Reach hout hclosed a

omit [DecidableEq Data] in
/-- Even backward closure follows from the finite matching: an incoming
edge to a reachable vertex must be its permutation predecessor. -/
theorem incoming_reachable (H : PartialMatching U U) (Reach : Data → Prop)
    (hout : Outgoing H Reach) (hclosed : ForwardClosed H Reach)
    {a b : Data} (hab : (a, b) ∈ H.pairs) (hb : Reach b) : Reach a := by
  let b' : reachableVertices U Reach :=
    ⟨b, (mem_reachableVertices U Reach b).mpr ⟨H.right_mem _ hab, hb⟩⟩
  obtain ⟨c, hc⟩ := (permutation H Reach hout hclosed).surjective b'
  have hcb : (c.val, b) ∈ H.pairs := by
    simpa only [hc] using permutation_edge H Reach hout hclosed c
  have hac : a = c.val := congrArg Prod.fst (H.right_injective hab hcb rfl)
  exact hac ▸ ((mem_reachableVertices U Reach c).mp c.property).2

/-- A finite row is described by its periodic vertex sequence. Its first
`length` vertices are distinct, and every successor is an actual H pair. -/
structure Cycle (H : PartialMatching U U) (Reach : Data → Prop) (start : Data) where
  length : ℕ
  positive : 0 < length
  length_le_reachable : length ≤ (reachableVertices U Reach).card
  vertex : ℕ → Data
  start_eq : vertex 0 = start
  periodic : ∀ i, vertex (i + length) = vertex i
  distinct : Set.InjOn vertex (Set.Iio length)
  mem : ∀ i, vertex i ∈ U
  reachable : ∀ i, Reach (vertex i)
  edge : ∀ i, (vertex i, vertex (i + 1)) ∈ H.pairs

omit [DecidableEq Data] in
theorem Cycle.length_le {H : PartialMatching U U} {Reach : Data → Prop} {start : Data}
    (C : Cycle H Reach start) : C.length ≤ U.card :=
  C.length_le_reachable.trans (reachableVertices_card_le U Reach)

omit [DecidableEq Data] in
theorem Cycle.closes {H : PartialMatching U U} {Reach : Data → Prop} {start : Data}
    (C : Cycle H Reach start) : C.vertex C.length = start := by
  simpa only [Nat.zero_add, C.start_eq] using C.periodic 0

def Cycle.vertices {H : PartialMatching U U} {Reach : Data → Prop} {start : Data}
    (C : Cycle H Reach start) : Finset Data := (Finset.range C.length).image C.vertex

theorem Cycle.card_vertices {H : PartialMatching U U} {Reach : Data → Prop} {start : Data}
    (C : Cycle H Reach start) : C.vertices.card = C.length := by
  have hinj : Set.InjOn C.vertex (Finset.range C.length : Set ℕ) :=
    fun _ hi _ hj hij => C.distinct (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
  exact (Finset.card_image_iff.mpr hinj).trans (Finset.card_range _)

theorem Cycle.start_mem {H : PartialMatching U U} {Reach : Data → Prop} {start : Data}
    (C : Cycle H Reach start) : start ∈ C.vertices :=
  Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr C.positive, C.start_eq⟩

/-- No actual horizontal arrow leaves the finite row. -/
theorem Cycle.outgoing_closed {H : PartialMatching U U} {Reach : Data → Prop} {start : Data}
    (C : Cycle H Reach start) {a b : Data} (ha : a ∈ C.vertices) (hab : (a, b) ∈ H.pairs) :
    b ∈ C.vertices := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  have hb : b = C.vertex (i + 1) := congrArg Prod.snd (H.left_injective hab (C.edge i) rfl)
  rw [hb]
  have hi' := Finset.mem_range.mp hi
  by_cases hnext : i + 1 < C.length
  · exact Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr hnext, rfl⟩
  · have heq : i + 1 = C.length := by omega
    rw [heq, C.closes]
    exact C.start_mem

/-- Matching injectivity also excludes any additional incoming arrow
from outside the finite row. -/
theorem Cycle.incoming_closed {H : PartialMatching U U} {Reach : Data → Prop} {start : Data}
    (C : Cycle H Reach start) {a b : Data} (hb : b ∈ C.vertices) (hab : (a, b) ∈ H.pairs) :
    a ∈ C.vertices := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
  have hi' := Finset.mem_range.mp hi
  by_cases hi0 : i = 0
  · subst i
    have hn : C.length - 1 + 1 = C.length := by have := C.positive; omega
    have he : (C.vertex (C.length - 1), C.vertex 0) ∈ H.pairs := by
      simpa only [hn, C.closes, C.start_eq] using C.edge (C.length - 1)
    have ha : a = C.vertex (C.length - 1) := congrArg Prod.fst (H.right_injective hab he rfl)
    rw [ha]
    exact Finset.mem_image.mpr ⟨C.length - 1, Finset.mem_range.mpr (by have := C.positive; omega), rfl⟩
  · have hn : i - 1 + 1 = i := by omega
    have he : (C.vertex (i - 1), C.vertex i) ∈ H.pairs := by simpa only [hn] using C.edge (i - 1)
    have ha : a = C.vertex (i - 1) := congrArg Prod.fst (H.right_injective hab he rfl)
    rw [ha]
    exact Finset.mem_image.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), rfl⟩

/-- The row is the entire actual undirected horizontal component of its
starting vertex, not just some cycle contained in a larger component. -/
theorem Cycle.component_iff {H : PartialMatching U U} {Reach : Data → Prop} {start : Data}
    (C : Cycle H Reach start) (a : Data) :
    Relation.ReflTransGen (fun b c => (b, c) ∈ H.pairs ∨ (c, b) ∈ H.pairs) start a ↔
      a ∈ C.vertices := by
  constructor
  · intro h
    induction h with
    | refl => exact C.start_mem
    | tail _ hstep ih =>
      rcases hstep with h | h
      · exact C.outgoing_closed ih h
      · exact C.incoming_closed ih h
  · intro ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    have hseq (n : ℕ) :
        Relation.ReflTransGen (fun b c => (b, c) ∈ H.pairs ∨ (c, b) ∈ H.pairs) start (C.vertex n) := by
      induction n with
      | zero => rw [C.start_eq]
      | succ n ih => exact ih.tail (Or.inl (C.edge n))
    exact hseq i

/-- The concrete finite cycle through any reachable vertex. Its period
is the positive minimal period of the derived finite permutation. -/
noncomputable def cycle (H : PartialMatching U U) (Reach : Data → Prop)
    (hout : Outgoing H Reach) (hclosed : ForwardClosed H Reach)
    (a : Data) (ha : a ∈ U) (hReach : Reach a) : Cycle H Reach a := by
  let a' : reachableVertices U Reach := ⟨a, (mem_reachableVertices U Reach a).mpr ⟨ha, hReach⟩⟩
  let p := permutation H Reach hout hclosed
  let f : reachableVertices U Reach → reachableVertices U Reach := p
  let n := Function.minimalPeriod f a'
  refine
    { length := n
      positive := Function.minimalPeriod_pos_of_mem_periodicPts (p.injective.mem_periodicPts a')
      length_le_reachable := ?_
      vertex := fun i => (f^[i] a').val
      start_eq := rfl
      periodic := ?_
      distinct := ?_
      mem := fun i => ((mem_reachableVertices U Reach _).mp (f^[i] a').property).1
      reachable := fun i => ((mem_reachableVertices U Reach _).mp (f^[i] a').property).2
      edge := ?_ }
  · simpa using (Function.minimalPeriod_le_card (f := f) (x := a'))
  · intro i
    exact congrArg Subtype.val Function.iterate_add_minimalPeriod_eq
  · intro i hi j hj hij
    exact Function.iterate_injOn_Iio_minimalPeriod hi hj (Subtype.ext hij)
  · intro i
    have he := permutation_edge H Reach hout hclosed (f^[i] a')
    simpa only [Function.iterate_succ_apply'] using he

omit [DecidableEq Data] in
theorem exists_cycle (H : PartialMatching U U) (Reach : Data → Prop)
    (hout : Outgoing H Reach) (hclosed : ForwardClosed H Reach)
    (a : Data) (ha : a ∈ U) (hReach : Reach a) : Nonempty (Cycle H Reach a) :=
  ⟨cycle H Reach hout hclosed a ha hReach⟩

omit [DecidableEq Data] in
/-- A numerical period statement independent of the cycle structure. -/
theorem exists_positive_period (H : PartialMatching U U) (Reach : Data → Prop)
    (hout : Outgoing H Reach) (hclosed : ForwardClosed H Reach)
    (a : reachableVertices U Reach) :
    ∃ n, 0 < n ∧ n ≤ (reachableVertices U Reach).card ∧
      (permutation H Reach hout hclosed : reachableVertices U Reach → reachableVertices U Reach)^[n] a = a := by
  let p := permutation H Reach hout hclosed
  refine ⟨Function.minimalPeriod p a,
    Function.minimalPeriod_pos_of_mem_periodicPts (p.injective.mem_periodicPts a), ?_,
    Function.isPeriodicPt_minimalPeriod p a⟩
  simpa using (Function.minimalPeriod_le_card (f := p) (x := a))

section Energy

open EffectiveEnergy
open scoped BigOperators

variable [Fintype Data] {Edge : Type v} [DecidableEq Edge]

/-- The forward gate supplies the outgoing hypothesis from actual missing
incidence grounds. Every H step is supplied by the effective network. -/
theorem outgoing_of_small_energy (H : PartialMatching U U) (N : Network Data Edge)
    (hground : ∀ a ∈ U, (¬ ∃ b, (a, b) ∈ H.pairs) → a ∈ N.grounded)
    (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) (root : Data) (v : ℝ)
    (ha : 0 < x root) (hv : 0 < v) (hmass : ∑ a, x a ≤ v)
    (henergy : N.energy x < (x root) ^ 3 / (8 * v)) :
    Outgoing H (N.Reachable root) := by
  intro a haU hreach
  by_contra hmiss
  exact N.reachable_not_grounded x hx root v ha hv hmass henergy hreach
    (hground a haU hmiss)

/-- Small actual effective energy produces an actual horizontal cycle
through a reachable master. Every point of that cycle stays above half
the marked starting mass. -/
theorem cycle_of_small_energy (H : PartialMatching U U) (N : Network Data Edge)
    (hstep : ∀ a b, (a, b) ∈ H.pairs → N.Step a b)
    (hground : ∀ a ∈ U, (¬ ∃ b, (a, b) ∈ H.pairs) → a ∈ N.grounded)
    (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) (root : Data) (v : ℝ)
    (ha : 0 < x root) (hv : 0 < v) (hmass : ∑ a, x a ≤ v)
    (henergy : N.energy x < (x root) ^ 3 / (8 * v))
    (a : Data) (haU : a ∈ U) (hreach : N.Reachable root a) :
    ∃ C : Cycle H (N.Reachable root) a, ∀ i, x root / 2 < x (C.vertex i) := by
  have hout := outgoing_of_small_energy H N hground x hx root v ha hv hmass henergy
  have hclosed : ForwardClosed H (N.Reachable root) :=
    fun _ _ hab hreach => hreach.tail (hstep _ _ hab)
  let C := cycle H (N.Reachable root) hout hclosed a haU hreach
  exact ⟨C, fun i => N.reachable_weight_gt_half x hx root v ha hv hmass henergy (C.reachable i)⟩

end Energy

end TuranUniversality.StructuralThree.FiniteHorizontalCycles
