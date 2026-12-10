module

public import TuranUniversality.StructuralThree.FiniteHorizontalCycles

@[expose] public section

/-! # Transport of actual horizontal rows along actual time matchings

The only commutation assumption is the local equality of two fully present
length-two paths. Together with incidence completion on a nonterminal row,
it transports every horizontal position. Injectivity in both directions of
the actual vertical matching then proves equality of the two row periods.
No row bijection or equality of periods is supplied as a hypothesis.
-/

namespace TuranUniversality.StructuralThree.CommutingHorizontalRows

open Weighted FiniteHorizontalCycles

universe u v
variable {Data : Type u} [DecidableEq Data] {U A B : Finset Data}

/-- Equality of the endpoints of the two present H/V length-two paths. -/
def Commutes (H : PartialMatching U U) (V : PartialMatching A B) : Prop :=
  ∀ a a' b b' c, (a, a') ∈ H.pairs → (a, b) ∈ V.pairs →
    (a', b') ∈ V.pairs → (b, c) ∈ H.pairs → b' = c

/-- A label is constant along every actual horizontal arrow. -/
def Preserves {Label : Type v} (H : PartialMatching U U) (label : Data → Label) : Prop :=
  ∀ a b, (a, b) ∈ H.pairs → label a = label b

omit [DecidableEq Data] in
theorem label_constant {Label : Type v} {H : PartialMatching U U}
    {Reach : Data → Prop} {a : Data} (C : Cycle H Reach a)
    (label : Data → Label) (hlabel : Preserves H label) (i : ℕ) :
    label (C.vertex i) = label a := by
  induction i with
  | zero => rw [C.start_eq]
  | succ i ih => exact (hlabel _ _ (C.edge i)).symm.trans ih

omit [DecidableEq Data] in
/-- A return at a positive time cannot occur strictly before the row's
recorded period, by the already proved distinctness of its positions. -/
theorem length_le_of_return {H : PartialMatching U U}
    {Reach : Data → Prop} {a : Data} (C : Cycle H Reach a)
    {n : ℕ} (hn : 0 < n) (hreturn : C.vertex n = a) : C.length ≤ n := by
  by_contra h
  have hlt : n < C.length := Nat.lt_of_not_ge h
  have heq := C.distinct hlt C.positive (hreturn.trans C.start_eq.symm)
  omega

omit [DecidableEq Data] in
/-- The selected vertical arrow forces the corresponding vertical arrow
at every horizontal position, using only local commutation and outgoing
incidence completion on the source row. -/
theorem vertical_at_every_position {H : PartialMatching U U}
    {V : PartialMatching A B} {Reach : Data → Prop} {a b : Data}
    (C : Cycle H Reach a) (D : Cycle H Reach b) (hcomm : Commutes H V)
    (hout : ∀ i, ∃ d, (C.vertex i, d) ∈ V.pairs) (hab : (a, b) ∈ V.pairs)
    (i : ℕ) : (C.vertex i, D.vertex i) ∈ V.pairs := by
  induction i with
  | zero => simpa only [C.start_eq, D.start_eq] using hab
  | succ i ih =>
    obtain ⟨d, hd⟩ := hout (i + 1)
    have heq := hcomm _ _ _ _ _ (C.edge i) ih hd (D.edge i)
    simpa only [heq] using hd

omit [DecidableEq Data] in
/-- Vertical injectivity prevents both a shorter and a longer target
cycle. Consequently actual complete neighboring rows have equal periods. -/
theorem length_eq {H : PartialMatching U U} {V : PartialMatching A B}
    {Reach : Data → Prop} {a b : Data} (C : Cycle H Reach a) (D : Cycle H Reach b)
    (hcomm : Commutes H V) (hout : ∀ i, ∃ d, (C.vertex i, d) ∈ V.pairs)
    (hab : (a, b) ∈ V.pairs) : C.length = D.length := by
  have hpair := vertical_at_every_position C D hcomm hout hab
  apply Nat.le_antisymm
  · apply length_le_of_return C D.positive
    have hi := hpair D.length
    rw [D.closes] at hi
    exact congrArg Prod.fst (V.right_injective hi hab rfl)
  · apply length_le_of_return D C.positive
    have hi := hpair C.length
    rw [C.closes] at hi
    exact congrArg Prod.snd (V.left_injective hi hab rfl)

/-- Every actual time arrow from a point in the source row lands in the
target row. This also rules out any extra time edge leaving that row. -/
theorem target_mem_of_source_mem {H : PartialMatching U U}
    {V : PartialMatching A B} {Reach : Data → Prop} {a b : Data}
    (C : Cycle H Reach a) (D : Cycle H Reach b) (hcomm : Commutes H V)
    (hout : ∀ i, ∃ d, (C.vertex i, d) ∈ V.pairs) (hab : (a, b) ∈ V.pairs)
    {c d : Data} (hc : c ∈ C.vertices) (hcd : (c, d) ∈ V.pairs) : d ∈ D.vertices := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
  have hp := vertical_at_every_position C D hcomm hout hab i
  have heq : d = D.vertex i := congrArg Prod.snd (V.left_injective hcd hp rfl)
  have hlen := length_eq C D hcomm hout hab
  rw [heq]
  exact Finset.mem_image.mpr ⟨i, by simpa only [hlen] using hi, rfl⟩

/-- Every actual time arrow entering the target row starts in the source
row. Right uniqueness excludes extra incoming branches. -/
theorem source_mem_of_target_mem {H : PartialMatching U U}
    {V : PartialMatching A B} {Reach : Data → Prop} {a b : Data}
    (C : Cycle H Reach a) (D : Cycle H Reach b) (hcomm : Commutes H V)
    (hout : ∀ i, ∃ d, (C.vertex i, d) ∈ V.pairs) (hab : (a, b) ∈ V.pairs)
    {c d : Data} (hd : d ∈ D.vertices) (hcd : (c, d) ∈ V.pairs) : c ∈ C.vertices := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
  have hp := vertical_at_every_position C D hcomm hout hab i
  have heq : c = C.vertex i := congrArg Prod.fst (V.right_injective hcd hp rfl)
  have hlen := length_eq C D hcomm hout hab
  rw [heq]
  exact Finset.mem_image.mpr ⟨i, by simpa only [hlen] using hi, rfl⟩

omit [DecidableEq Data] in
/-- A single nonterminal distinguished position makes the whole row
nonterminal. Thus local completion suffices at every row position. -/
theorem outgoing_on_nonterminal_row {H : PartialMatching U U}
    {V : PartialMatching A B} {Reach : Data → Prop} {a : Data}
    (C : Cycle H Reach a) (terminal : Data → Bool)
    (hsync : Preserves H terminal)
    (hout : ∀ c ∈ U, Reach c → terminal c = false → ∃ d, (c, d) ∈ V.pairs)
    (ha : terminal a = false) : ∀ i, ∃ d, (C.vertex i, d) ∈ V.pairs := by
  intro i
  exact hout _ (C.mem i) (C.reachable i) ((label_constant C terminal hsync i).trans ha)

omit [DecidableEq Data] in
/-- Complete row transport in the form needed by a reachable time path. -/
theorem transport_of_nonterminal {H : PartialMatching U U}
    {V : PartialMatching A B} {Reach : Data → Prop} {a b : Data}
    (C : Cycle H Reach a) (D : Cycle H Reach b) (terminal : Data → Bool)
    (hcomm : Commutes H V) (hsync : Preserves H terminal)
    (hout : ∀ c ∈ U, Reach c → terminal c = false → ∃ d, (c, d) ∈ V.pairs)
    (ha : terminal a = false) (hab : (a, b) ∈ V.pairs) :
    C.length = D.length ∧ ∀ i, (C.vertex i, D.vertex i) ∈ V.pairs := by
  have hrow := outgoing_on_nonterminal_row C terminal hsync hout ha
  exact ⟨length_eq C D hcomm hrow hab, vertical_at_every_position C D hcomm hrow hab⟩

end TuranUniversality.StructuralThree.CommutingHorizontalRows
