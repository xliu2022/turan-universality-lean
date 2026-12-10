module

public import TuranUniversality.Effective.ClockedPrefixCodes
public import TuranUniversality.StructuralThree.StructuralMachineWindows

/-! # Exact finite master-kind words for the variable clocked prefix -/

@[expose] public section

namespace TuranUniversality.Effective.ClockedPrefixCodes

open TuranUniversality.Computation ClockedLocalSystem
  StructuralThree StructuralPhysicalTypes StructuralMachineWindows

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option synthInstance.maxSize 2048

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  (terminal : State TapeAlphabet Λ → Bool)

noncomputable instance kindPrimcodable : Primcodable (Kind (State TapeAlphabet Λ) terminal) :=
  Primcodable.ofEquiv (Fin (Fintype.card (Kind (State TapeAlphabet Λ) terminal))) (Fintype.equivFin _)

noncomputable def liftedWords (input : List TapeAlphabet) :
    List (List (Kind (State TapeAlphabet Λ) terminal)) :=
  (words input).map (List.map (master terminal))

omit [DecidableEq Λ] in
theorem liftedWords_primrec : Primrec (liftedWords terminal) :=
  Primrec.list_map words_primrec
    (Primrec.list_map Primrec.snd ((Primrec.dom_finite (master terminal)).comp Primrec.snd).to₂).to₂

omit [DecidableEq Λ] in
theorem words_length {input : List TapeAlphabet} {xs : List (State TapeAlphabet Λ)}
    (hx : xs ∈ words input) : xs.length = (CausalLocalSystem.inputSymbols input).length+1 := by
  exact (mem_allWords _ _ _).mp (List.mem_filter.mp hx).1 |>.1

theorem words_exists_function {input : List TapeAlphabet} {xs : List (State TapeAlphabet Λ)}
    (hx : xs ∈ words input) :
    ∃ f : Fin ((CausalLocalSystem.inputSymbols input).length+1) → State TapeAlphabet Λ,
      List.ofFn f = xs ∧ f ∈ ClockedLocalSystem.prefixTable input := by
  let f : Fin ((CausalLocalSystem.inputSymbols input).length+1) → State TapeAlphabet Λ :=
    fun i => xs.getD i.val defaultState
  have hlen := words_length hx
  have hf : List.ofFn f = xs := by
    apply List.ext_getElem
    · simpa using hlen.symm
    · intro i hi hj
      simp only [List.getElem_ofFn, f]
      exact List.getD_eq_getElem xs defaultState hj
  refine ⟨f, hf, (mem_words_ofFn input f).mp ?_⟩
  rwa [hf]

theorem mem_liftedWords_ofFn (input : List TapeAlphabet)
    (w : Fin ((CausalLocalSystem.inputSymbols input).length+1) →
      Kind (State TapeAlphabet Λ) terminal) :
    List.ofFn w ∈ liftedWords terminal input ↔
      w ∈ liftedTable terminal (ClockedLocalSystem.prefixTable input) := by
  constructor
  · intro h
    obtain ⟨xs, hxs, hword⟩ := List.mem_map.mp h
    obtain ⟨f, hf, hallowed⟩ := words_exists_function hxs
    refine Finset.mem_image.mpr ⟨f, hallowed, ?_⟩
    rw [← hf, List.map_ofFn] at hword
    exact List.ofFn_injective hword
  · intro h
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp h
    exact List.mem_map.mpr ⟨List.ofFn f, (mem_words_ofFn input f).mpr hf, List.map_ofFn⟩

end TuranUniversality.Effective.ClockedPrefixCodes
