module

public import TuranUniversality.Computation.ClockedFinitePast
public import TuranUniversality.Computation.ClockedCyclicHistory
public import TuranUniversality.Computation.ClockedAcceptingHistory

/-! # Arbitrary initial-to-terminal cyclic paths really halt

The left wall and eligible seed are derived from the concrete local rules.
In particular, a wall-free periodic initial row cannot produce a false
acceptance.  No phase attachment or preselected wall frame is required.
-/

@[expose] public section

namespace TuranUniversality.Computation.ClockedLocalSystem

open Turing
variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

theorem initial_terminal_leftWall {n : ℕ} (M : TM0.Machine Γ Λ)
    {a z : CyclicRow n Γ Λ} (ha : rowPhase a = .initial)
    (hp : Relation.ReflTransGen (RowStep M) a z) (hz : rowPhase z = .terminal) :
    ∃ i, (a i).label = .leftWall := by
  classical
  obtain heq | ⟨b, hab, hbz⟩ := hp.cases_head
  · subst z
    rw [ha] at hz
    cases hz
  by_contra hn
  have hwall : WallFree a := by
    intro i
    cases hi : (a i).label with
    | cell st d => exact ⟨st, d, rfl⟩
    | leftWall => exact (hn ⟨i, hi⟩).elim
    | rightWall =>
      have hh := (horizontal_project M (hab.1 i)).2.2.2
      change LocalSystem.Horizontal M (a i).label (a (finRotate (n + 1) i)).label at hh
      rw [hi] at hh
      exact (hn ⟨finRotate (n + 1) i, CausalLocalSystem.rightWall_successor hh⟩).elim
  have hb : rowPhase b = .running := by
    have he := (hab.2.2 0).2
    change (a 0).phase = .initial at ha
    simp only [AuxiliaryEvolution, ha] at he
    exact he.1
  exact wallFree_running_no_terminal M hb (rowStep_wallFree M hwall hab) hbz hz

theorem row_path_exists_chain {n : ℕ} (M : TM0.Machine Γ Λ) {a b : CyclicRow n Γ Λ}
    (h : Relation.ReflTransGen (RowStep M) a b) :
    ∃ k, ∃ p : Fin (k + 1) → CyclicRow n Γ Λ, p 0 = a ∧ p (Fin.last k) = b ∧
      ∀ i : Fin k, RowStep M (p i.castSucc) (p i.succ) := by
  induction h with
  | refl => exact ⟨0, fun _ => a, rfl, rfl, fun i => Fin.elim0 i⟩
  | @tail b c hab hbc ih =>
    obtain ⟨k, p, h0, hlast, hstep⟩ := ih
    refine ⟨k + 1, Fin.snoc p c, ?_, ?_, ?_⟩
    · simpa only [Fin.snoc_apply_zero] using h0
    · exact Fin.snoc_last _ _
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last, hlast] using hbc
      · rw [show j.castSucc.succ = j.succ.castSucc from rfl, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hstep j

/-- The literal prefix condition on a periodically indexed finite row. -/
def RowPrefix {n : ℕ} (input : List Γ) (a : CyclicRow n Γ Λ) : Prop :=
  ∀ i, LocalSystem.IsStart (a (cycleIndex n i)).label → ∀ j,
    j < (CausalLocalSystem.inputSymbols input).length →
      LocalSystem.staticPart (a (cycleIndex n (i + j))).label =
        (CausalLocalSystem.inputSymbols input)[j]?

theorem initial_terminal_halts_and_seed {n : ℕ} (M : TM0.Machine Γ Λ) (input : List Γ)
    {a z : CyclicRow n Γ Λ} (ha : rowPhase a = .initial)
    (hp : Relation.ReflTransGen (RowStep M) a z) (hz : rowPhase z = .terminal)
    (hprefix : RowPrefix input a) :
    (TM0.eval M input).Dom ∧ ∃ i, seed (a i) = true := by
  obtain ⟨o, ho⟩ := initial_terminal_leftWall M ha hp hz
  obtain ⟨k, p, h0, hlast, hstep⟩ := row_path_exists_chain M hp
  have hk : 0 < k := by
    by_contra hn
    have he : Fin.last k = (0 : Fin (k + 1)) := Fin.ext (show k = 0 by omega)
    have heq : a = z := h0.symm.trans (he ▸ hlast)
    rw [← heq, ha] at hz
    cases hz
  have hlegal (t : Fin (k + 1)) : RowLegal M (p t) := by
    refine Fin.induction ?_ (fun j _ => (hstep j).2.1) t
    exact (hstep ⟨0, hk⟩).1
  let A : CyclicHistory M input (n + 1) k := {
    width_pos := by omega
    row := fun t i => p t (cycleIndex n i)
    periodic := fun t i => by rw [cycleIndex_periodic]
    horizontal := fun t i => by
      rw [cycleIndex_succ]
      exact hlegal t (cycleIndex n i)
    evolution := fun t i => by
      have h := (hstep t).2.2 (cycleIndex n (i + 1))
      rw [cycleIndex_succ, Equiv.symm_apply_apply] at h
      simpa only [show i + 2 = (i + 1) + 1 by omega, cycleIndex_succ] using h
    initial := fun i => by rw [h0]; exact (row_phase_eq M (h0 ▸ hlegal 0) _).trans ha
    terminal := fun i => by rw [hlast]; exact (row_phase_eq M (hlast ▸ hlegal _) _).trans hz
    prefix_check := by simpa only [RowPrefix, h0] using hprefix }
  have ho' : (A.row 0 o.val).label = .leftWall := by
    simpa only [A, h0, cycleIndex_val] using ho
  obtain ⟨w, I⟩ := A.interval_of_left o.val ho'
  let B : AcceptingHistory M input := {
    interior := w
    height := k
    rows := A.wallFrame I
    initial := A.wallFrame_initial I
    terminal := A.wallFrame_terminal I
    steps := A.wallFrame_fullStep I
    input_valid := A.wallFrame_valid I }
  refine ⟨B.halts, ?_⟩
  let j := LocalSystem.centerIndex (A.wallFrame I 0).workPosition
  have hs : seed ((A.wallFrame I 0).label j) = true :=
    ((A.wallFrame I 0).seed_iff (A.wallFrame_initial I) j).mpr rfl
  change seed (p 0 (cycleIndex n (o.val + j.val))) = true at hs
  rw [h0] at hs
  exact ⟨cycleIndex n (o.val + j.val), hs⟩

end TuranUniversality.Computation.ClockedLocalSystem
