module

public import TuranUniversality.Effective.LocalTables
public import TuranUniversality.Effective.UniformPrimrec
public import TuranUniversality.Computation.ClockedLocalSystem

/-! # Primitive-recursive literal clocked input-prefix tables

The finite product alphabet is fixed. The input word and the complete
list of permitted prefix words vary. The numeric test reads the genuine
clocked initial phase and actual static symbols, including the delimiter.
-/

@[expose] public section

namespace TuranUniversality.Effective.ClockedPrefixCodes

open TuranUniversality.Computation ClockedLocalSystem

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

noncomputable instance statePrimcodable : Primcodable (State TapeAlphabet Λ) :=
  Primcodable.ofEquiv (Fin (Fintype.card (State TapeAlphabet Λ))) (Fintype.equivFin _)

def defaultState : State TapeAlphabet Λ :=
  ⟨.initial, .leftWall, ⟨.pre, .pre, .pre, .L⟩⟩

def Trigger (s : State TapeAlphabet Λ) : Prop :=
  (project s).1 = .initial ∧ LocalSystem.IsStart (project s).2

noncomputable instance (s : State TapeAlphabet Λ) : Decidable (Trigger s) :=
  Classical.propDecidable _

def readSymbol (s : State TapeAlphabet Λ) : Option (StaticInput.Symbol TapeAlphabet) :=
  LocalSystem.staticPart s.label

def Check (input : List TapeAlphabet) (w : List (State TapeAlphabet Λ)) : Prop :=
  Trigger (w.getD 0 defaultState) →
    ∀ j < (CausalLocalSystem.inputSymbols input).length,
      readSymbol (w.getD j defaultState) = (CausalLocalSystem.inputSymbols input)[j]?

noncomputable instance (input : List TapeAlphabet) (w : List (State TapeAlphabet Λ)) :
    Decidable (Check input w) := by
  unfold Check
  infer_instance

theorem inputSymbols_primrec : Primrec (CausalLocalSystem.inputSymbols (Γ := TapeAlphabet)) :=
  Primrec.list_append.comp staticInputWord_primrec
    (Primrec.const [StaticInput.Symbol.finish (Γ := TapeAlphabet)])

omit [DecidableEq Λ] in
theorem trigger_primrec : PrimrecPred (Trigger (Λ := Λ)) := by
  classical
  exact (Primrec.dom_finite (fun s => decide (Trigger (Λ := Λ) s))).primrecPred

omit [DecidableEq Λ] in
theorem readSymbol_primrec : Primrec (readSymbol (Λ := Λ)) := Primrec.dom_finite _

omit [DecidableEq Λ] in
theorem check_primrec : PrimrecRel (Check (Λ := Λ)) := by
  apply implication_primrec
    (trigger_primrec.comp ((Primrec.list_getD defaultState).comp Primrec.snd (Primrec.const 0)))
  apply bounded_forall_primrec (Primrec.list_length.comp (inputSymbols_primrec.comp Primrec.fst))
  exact Primrec.eq.comp
    (readSymbol_primrec.comp ((Primrec.list_getD defaultState).comp
      (Primrec.snd.comp Primrec.fst) Primrec.snd))
    (Primrec.list_getElem?.comp (inputSymbols_primrec.comp (Primrec.fst.comp Primrec.fst))
      Primrec.snd)

theorem getD_ofFn {A : Type*} {n : ℕ} (w : Fin n → A) (d : A) (j : Fin n) :
    (List.ofFn w).getD j.val d = w j := by
  rw [List.getD_eq_getElem (List.ofFn w) d (by simp)]
  simp

omit [DecidableEq Λ] in
theorem check_ofFn_iff (input : List TapeAlphabet)
    (w : Fin ((CausalLocalSystem.inputSymbols input).length + 1) → State TapeAlphabet Λ) :
    Check input (List.ofFn w) ↔ w ∈ ClockedLocalSystem.prefixTable input := by
  rw [ClockedLocalSystem.mem_prefixTable, CausalLocalSystem.mem_prefixTable]
  change (Trigger ((List.ofFn w).getD 0 defaultState) →
    ∀ j < (CausalLocalSystem.inputSymbols input).length,
      readSymbol ((List.ofFn w).getD j defaultState) =
        (CausalLocalSystem.inputSymbols input)[j]?) ↔ _
  have h0 : (List.ofFn w).getD 0 defaultState = w 0 := by
    simp [List.getD_eq_getElem?_getD]
  rw [h0]
  constructor
  · intro h hp hs j
    have hj := h ⟨hp, hs⟩ j.val j.isLt
    have hwj : (List.ofFn w).getD j.val defaultState = w j.castSucc :=
      getD_ofFn w defaultState j.castSucc
    rw [hwj, List.getElem?_eq_getElem j.isLt] at hj
    exact hj
  · intro h ht j hj
    rw [getD_ofFn w defaultState (⟨j, by omega⟩ : Fin (_+1)),
      List.getElem?_eq_getElem hj]
    exact h ht.1 ht.2 ⟨j, hj⟩

noncomputable def words (input : List TapeAlphabet) : List (List (State TapeAlphabet Λ)) :=
  (allWords (Finset.univ : Finset (State TapeAlphabet Λ)).toList
    ((CausalLocalSystem.inputSymbols input).length + 1)).filter (fun w => decide (Check input w))

omit [DecidableEq Λ] in
theorem words_primrec : Primrec (words (Λ := Λ)) :=
  (filter_primrec check_primrec).comp Primrec.id
    (allWords_primrec.comp (Primrec.const (Finset.univ : Finset (State TapeAlphabet Λ)).toList)
      (Primrec.succ.comp (Primrec.list_length.comp inputSymbols_primrec)))

theorem mem_words_ofFn (input : List TapeAlphabet)
    (w : Fin ((CausalLocalSystem.inputSymbols input).length + 1) → State TapeAlphabet Λ) :
    List.ofFn w ∈ words input ↔ w ∈ ClockedLocalSystem.prefixTable input := by
  classical
  rw [words, List.mem_filter]
  have hall : List.ofFn w ∈ allWords
      (Finset.univ : Finset (State TapeAlphabet Λ)).toList
      ((CausalLocalSystem.inputSymbols input).length + 1) := by
    rw [mem_allWords]
    exact ⟨List.length_ofFn, by simp⟩
  simp only [hall, true_and, decide_eq_true_eq, check_ofFn_iff]

end TuranUniversality.Effective.ClockedPrefixCodes
