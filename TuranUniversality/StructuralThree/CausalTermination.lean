module

public import TuranUniversality.StructuralThree.ForwardGate

@[expose] public section

/-! # Actual finite time arrows force a terminal position

The effective network is computed from two finite sets of pairs. Horizontal
and vertical incidences have different edge identifiers even when their
endpoints coincide. Every nonterminal position lacking an outgoing time
arrow contributes its actual squared mass to the energy. Below the forward
gate, finiteness forces a terminal position along actual time arrows; no
termination assumption is part of the input.
-/

open scoped BigOperators

namespace TuranUniversality.StructuralThree.CausalTermination

open EffectiveEnergy

universe u

structure ArrowSystem (V : Type u) [DecidableEq V] where
  horizontal : Finset (V × V)
  vertical : Finset (V × V)
  terminal : V → Bool

variable {V : Type u} [DecidableEq V]

/-- Actual matchings may be supplied directly; their pair sets, rather
than any assumed causal closure, determine the arrows. -/
def ArrowSystem.ofMatchings {A B C D : Finset V}
    (H : Weighted.PartialMatching A B) (T : Weighted.PartialMatching C D)
    (terminal : V → Bool) : ArrowSystem V :=
  ⟨H.pairs, T.pairs, terminal⟩

/-- Precisely the missing required forward-time incidences. -/
def ArrowSystem.missingTime [Fintype V] (P : ArrowSystem V) : Finset V :=
  Finset.univ.filter fun a => P.terminal a = false ∧ ¬ ∃ b, (a, b) ∈ P.vertical

def ArrowSystem.network [Fintype V] (P : ArrowSystem V) :
    Network V ((V × V) ⊕ (V × V)) where
  edges := P.horizontal.disjSum P.vertical
  source := Sum.elim Prod.fst Prod.fst
  target := Sum.elim Prod.snd Prod.snd
  doubling := Sum.elim (fun _ => false) (fun _ => true)
  grounded := P.missingTime

/-- A chain containing only actual forward time arrows. -/
def ArrowSystem.TimeReachable (P : ArrowSystem V) (a b : V) : Prop :=
  Relation.ReflTransGen (fun a b => (a, b) ∈ P.vertical) a b

theorem ArrowSystem.mem_missingTime [Fintype V] (P : ArrowSystem V) (a : V) :
    a ∈ P.missingTime ↔ P.terminal a = false ∧ ¬ ∃ b, (a, b) ∈ P.vertical := by
  simp [ArrowSystem.missingTime]

theorem ArrowSystem.network_energy [Fintype V] (P : ArrowSystem V) (x : V → ℝ) :
    P.network.energy x =
      (∑ p ∈ P.horizontal, (x p.1 - x p.2) ^ 2) +
      (∑ p ∈ P.vertical, (2 * x p.1 - x p.2) ^ 2) +
      ∑ a ∈ P.missingTime, (x a) ^ 2 := by
  simp [Network.energy, Network.residual, Network.gain, ArrowSystem.network,
    Finset.sum_disjSum]

theorem ArrowSystem.horizontal_step [Fintype V] (P : ArrowSystem V) {a b : V}
    (h : (a, b) ∈ P.horizontal) : P.network.Step a b := by
  exact P.network.forward_step (e := Sum.inl (a, b)) (Finset.inl_mem_disjSum.mpr h)

theorem ArrowSystem.horizontal_reverse_step [Fintype V] (P : ArrowSystem V) {a b : V}
    (h : (a, b) ∈ P.horizontal) : P.network.Step b a := by
  exact P.network.reverse_unit_step (e := Sum.inl (a, b))
    (Finset.inl_mem_disjSum.mpr h) rfl

theorem ArrowSystem.vertical_step [Fintype V] (P : ArrowSystem V) {a b : V}
    (h : (a, b) ∈ P.vertical) : P.network.Step a b := by
  exact P.network.forward_step (e := Sum.inr (a, b)) (Finset.inr_mem_disjSum.mpr h)

theorem ArrowSystem.TimeReachable.reachable [Fintype V] {P : ArrowSystem V} {a b : V}
    (h : P.TimeReachable a b) : P.network.Reachable a b :=
  Relation.ReflTransGen.mono (fun _ _ hp => P.vertical_step hp) a b h

/-- Erasing the horizontal pair set leaves exactly the actual forward
time relation, including any supplied self-arrows. -/
theorem ArrowSystem.verticalOnly_step_iff [Fintype V] (P : ArrowSystem V) (a b : V) :
    ({ P with horizontal := ∅ }.network.Step a b) ↔ (a, b) ∈ P.vertical := by
  constructor
  · rintro ⟨e, he, hdir⟩
    cases e with
    | inl p => simp [ArrowSystem.network] at he
    | inr p =>
      have hp : p ∈ P.vertical := Finset.inr_mem_disjSum.mp he
      rcases hdir with ⟨hs, ht⟩ | ⟨hfalse, _⟩
      · change p.1 = a at hs
        change p.2 = b at ht
        simpa [← hs, ← ht] using hp
      · contradiction
  · intro h
    exact ({ P with horizontal := ∅ } : ArrowSystem V).vertical_step h

/-- Every actual finite time chain has a simple time path with fewer
arrows than there are vertices. The simplification preserves directions. -/
theorem ArrowSystem.TimeReachable.exists_path [Fintype V] {P : ArrowSystem V} {a b : V}
    (h : P.TimeReachable a b) :
    ∃ p : (⊤ : SimpleGraph V).Walk a b, p.IsPath ∧
      p.length < Fintype.card V ∧
      (∀ i : Fin p.length, (p.getVert i, p.getVert (i + 1)) ∈ P.vertical) ∧
      P.network.Follows p := by
  let Q : ArrowSystem V := { P with horizontal := ∅ }
  have hQ : Q.TimeReachable a b := h
  obtain ⟨p, hp, hf⟩ := Q.network.exists_following_path hQ.reachable
  refine ⟨p, hp, hp.length_lt, ?_, ?_⟩
  · intro i
    exact (P.verticalOnly_step_iff _ _).mp (hf.get_step i)
  · intro d hd
    exact P.vertical_step ((P.verticalOnly_step_iff _ _).mp (hf d hd))

/-- No nonterminal position reachable from the marked mass can lack an
actual outgoing time pair. -/
theorem ArrowSystem.outgoing_of_reachable [Fintype V] (P : ArrowSystem V)
    (x : V → ℝ) (hx : ∀ a, 0 ≤ x a) (root : V) (v : ℝ)
    (ha : 0 < x root) (hvpos : 0 < v) (hv : ∑ a, x a ≤ v)
    (henergy : P.network.energy x < (x root) ^ 3 / (8 * v))
    {a : V} (hreach : P.network.Reachable root a) (hnonterminal : P.terminal a = false) :
    ∃ b, (a, b) ∈ P.vertical := by
  by_contra hmissing
  exact P.network.reachable_not_grounded x hx root v ha hvpos hv henergy hreach
    ((P.mem_missingTime a).mpr ⟨hnonterminal, hmissing⟩)

/-- The maximal-element proof uses only finiteness and actual time
reachability. Its reverse reachability would give a forbidden doubling
cycle if the maximal vertex were nonterminal. -/
theorem ArrowSystem.exists_terminal_of_reachable [Fintype V] (P : ArrowSystem V)
    (x : V → ℝ) (hx : ∀ a, 0 ≤ x a) (root : V) (v : ℝ)
    (ha : 0 < x root) (hvpos : 0 < v) (hv : ∑ a, x a ≤ v)
    (henergy : P.network.energy x < (x root) ^ 3 / (8 * v))
    {a : V} (hreach : P.network.Reachable root a) :
    ∃ b, P.TimeReachable a b ∧ P.terminal b = true := by
  classical
  let : Preorder V :=
    { le := P.TimeReachable
      le_refl := fun _ => .refl
      le_trans := fun _ _ _ h₁ h₂ => h₁.trans h₂ }
  obtain ⟨b, hab, hb⟩ := Finset.exists_le_maximal (Finset.univ : Finset V)
    (Finset.mem_univ a)
  have hab' : P.TimeReachable a b := hab
  have hrootb : P.network.Reachable root b := hreach.trans hab'.reachable
  refine ⟨b, hab', ?_⟩
  by_contra hterm
  have hnon : P.terminal b = false := Bool.eq_false_iff.mpr hterm
  obtain ⟨c, hbc⟩ := P.outgoing_of_reachable x hx root v ha hvpos hv henergy hrootb hnon
  have hcb : P.TimeReachable c b := hb.2 (Finset.mem_univ c) (.single hbc)
  exact P.network.no_reachable_doubling_cycle x hx root v ha hvpos hv henergy
    (e := Sum.inr (b, c)) (Finset.inr_mem_disjSum.mpr hbc) rfl hrootb hcb.reachable

/-- In particular the marked master itself reaches a terminal position. -/
theorem ArrowSystem.exists_terminal [Fintype V] (P : ArrowSystem V)
    (x : V → ℝ) (hx : ∀ a, 0 ≤ x a) (root : V) (v : ℝ)
    (ha : 0 < x root) (hvpos : 0 < v) (hv : ∑ a, x a ≤ v)
    (henergy : P.network.energy x < (x root) ^ 3 / (8 * v)) :
    ∃ b, P.TimeReachable root b ∧ P.terminal b = true :=
  P.exists_terminal_of_reachable x hx root v ha hvpos hv henergy .refl

/-- A concrete terminal time path is obtained from every reachable
master. Its vertices all retain the forward-gate lower mass bound. -/
theorem ArrowSystem.exists_terminal_path [Fintype V] (P : ArrowSystem V)
    (x : V → ℝ) (hx : ∀ a, 0 ≤ x a) (root : V) (v : ℝ)
    (ha : 0 < x root) (hvpos : 0 < v) (hv : ∑ a, x a ≤ v)
    (henergy : P.network.energy x < (x root) ^ 3 / (8 * v))
    {a : V} (hreach : P.network.Reachable root a) :
    ∃ b, P.terminal b = true ∧
      ∃ p : (⊤ : SimpleGraph V).Walk a b, p.IsPath ∧
        p.length < Fintype.card V ∧
        (∀ i : Fin p.length, (p.getVert i, p.getVert (i + 1)) ∈ P.vertical) ∧
        ∀ i : ℕ, x root / 2 < x (p.getVert i) := by
  obtain ⟨b, hab, hb⟩ := P.exists_terminal_of_reachable x hx root v ha hvpos hv henergy hreach
  obtain ⟨p, hp, hlen, hsteps, hf⟩ := hab.exists_path
  refine ⟨b, hb, p, hp, hlen, hsteps, ?_⟩
  intro i
  exact P.network.reachable_weight_gt_half x hx root v ha hvpos hv henergy
    (hreach.trans (hf.reachable_getVert i))

/-- The positive-gain budget can feed the actual finite terminal-path
conclusion once the separate physical-to-effective inequality is known. -/
theorem ArrowSystem.exists_terminal_of_positive_gain [Fintype V] (P : ArrowSystem V)
    (x : V → ℝ) (hx : ∀ a, 0 ≤ x a) (root : V) (u v γ D : ℝ)
    (ha : 0 < x root) (hu : 0 ≤ u) (hvpos : 0 < v) (hv : ∑ a, x a ≤ v)
    (hγ : 128 * u * v < γ) (hphysical : P.network.energy x ≤ 8 * D)
    (hD : D < u * (x root) ^ 3 / γ) :
    ∃ b, P.TimeReachable root b ∧ P.terminal b = true :=
  P.exists_terminal x hx root v ha hvpos hv
    (positive_gain_budget (x root) u v γ D (P.network.energy x)
      ha hu hvpos hγ hphysical hD)

end TuranUniversality.StructuralThree.CausalTermination
