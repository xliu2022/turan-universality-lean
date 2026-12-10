module

public import TuranUniversality.StructuralThree.CycleChordSemantics

@[expose] public section

/-! # Constructing the whole marked root-matching catalogue

Repeated safe completion constructs every matching, with the first two
fixed, the third marked by exactly three chords, and an alternating
four-cycle for every other pair. This is a genuine existence result
for the one-block code catalogue under the manuscript's size margin.
-/

namespace TuranUniversality.StructuralThree.MarkedMatchingCatalogue

open Weighted Construction PerfectPairingCompletion AlternatingFourCycleCompletion
open AlternatingCyclePairings AlternatingCycleHamiltonian MarkedCyclePairings

abbrev Roots (n : ℕ) := Fin n ⊕ Fin n

def first (n : ℕ) : PerfectPairing (Finset.univ : Finset (Roots n)) :=
  bipartitePairing (Equiv.refl (Fin n))

def second (n : ℕ) [NeZero n] : PerfectPairing (Finset.univ : Finset (Roots n)) :=
  bipartitePairing (Equiv.addRight (1 : Fin n))

structure Catalogue (n e r : ℕ) [NeZero n] (he : e+5<n) where
  matching : Fin (r+3) → PerfectPairing (Finset.univ : Finset (Roots n))
  first_eq : matching ⟨0,by omega⟩=first n
  second_eq : matching ⟨1,by omega⟩=second n
  disjoint : ∀ i j, i≠j → Disjoint (matching i).pairs (matching j).pairs
  squares : ∀ i j, i<j → (i.val=0 ∧ j.val=1) ∨ AlternatingFourCycle (matching i) (matching j)
  unmarked : ∀ i, i.val≠2 → Avoids (distanceTwo n) (matching i)
  contains_marks : markerPairs n e he ⊆ (matching ⟨2,by omega⟩).pairs
  exactly_marks : ∀ p ∈ (matching ⟨2,by omega⟩).pairs,
    (∃ a ∈ p, ∃ b ∈ p, (distanceTwo n).Adj a b) ↔ p ∈ markerPairs n e he

def Catalogue.codes {n e r : ℕ} [NeZero n] {he : e+5<n} (C : Catalogue n e r he) :
    CodeSystem (Roots n) (Fin (r+3)) where
  missing := C.matching
  disjoint := C.disjoint

theorem Catalogue.first_hamiltonian {n e r : ℕ} [NeZero n] {he : e+5<n}
    (C : Catalogue n e r he) (hn : 2<n) :
    ((C.matching ⟨0,by omega⟩).graph ⊔ (C.matching ⟨1,by omega⟩).graph).IsHamiltonian := by
  rw [C.first_eq,C.second_eq]
  exact AlternatingCycleHamiltonian.isHamiltonian n hn

theorem Catalogue.first_no_square {n e r : ℕ} [NeZero n] {he : e+5<n}
    (C : Catalogue n e r he) (hn : 2<n) :
    ¬ AlternatingFourCycle (C.matching ⟨0,by omega⟩) (C.matching ⟨1,by omega⟩) := by
  rw [C.first_eq,C.second_eq]
  exact (cyclic_pair n hn).2

/-- All matchings are constructed, including the marked third one.
No matching/code catalogue is assumed in the inputs. -/
theorem exists_catalogue (n e r : ℕ) [NeZero n] (he : e+5<n)
    (hsize : 16*(r+3)+64 ≤ 2*n) : Nonempty (Catalogue n e r he) := by
  classical
  induction r with
  | zero =>
    obtain ⟨N,hN₁,hN₂,hC₁,hC₂,hmark,hexact⟩ := exists_marked_third n e (by omega) he
    have hn : 2<n := by omega
    have hdis := (cyclic_pair n hn).1
    let M : Fin 3 → PerfectPairing (Finset.univ : Finset (Roots n)) :=
      Fin.cases (first n) (Fin.cases (second n) (fun _ => N))
    refine ⟨⟨M,rfl,rfl,?_,?_,?_,hmark,hexact⟩⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact False.elim (hij rfl)
      · exact hdis
      · exact hN₁
      · exact hdis.symm
      · exact False.elim (hij rfl)
      · exact hN₂
      · exact hN₁.symm
      · exact hN₂.symm
      · exact False.elim (hij rfl)
    · intro i j hij
      fin_cases i <;> fin_cases j
      all_goals norm_num [Fin.lt_def] at hij
      all_goals first | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr hC₁ | exact Or.inr hC₂
    · intro i hi
      fin_cases i
      · exact cycle_matchings_avoid n _
      · exact cycle_matchings_avoid n _
      · exact False.elim (hi rfl)
  | succ r ih =>
    obtain ⟨C⟩ := ih (by omega)
    have hcard : (Finset.univ : Finset (Roots n)).card=2*n := by
      simp [Roots,Fintype.card_sum,two_mul]
    obtain ⟨N,_,hNdis,hNcycles,hNnew⟩ := extend_catalogue (distanceTwo n) C.matching
      (PerfectPairing.empty (V := Roots n)) (Finset.empty_subset _)
      (by intro i; simp [PerfectPairing.empty]) 2 (by rw [hcard]; exact even_two_mul n)
      (fun a _ => distanceTwo_degree n _ a)
      (by rw [Finset.card_empty,hcard]; omega)
      (by rw [Finset.card_empty,hcard]; omega)
    have hNav : Avoids (distanceTwo n) N := by
      intro p hp
      exact hNnew p hp (by simp [PerfectPairing.empty])
    let M : Fin (r+1+3) → PerfectPairing (Finset.univ : Finset (Roots n)) :=
      Fin.snoc C.matching N
    have hMold (i : Fin (r+3)) : M i.castSucc=C.matching i := Fin.snoc_castSucc _ _ _
    have hMnew : M (Fin.last (r+3))=N := Fin.snoc_last _ _
    have hfirst : M ⟨0,by omega⟩=first n := (hMold ⟨0,by omega⟩).trans C.first_eq
    have hsecond : M ⟨1,by omega⟩=second n := (hMold ⟨1,by omega⟩).trans C.second_eq
    have hthird : M ⟨2,by omega⟩=C.matching ⟨2,by omega⟩ := hMold ⟨2,by omega⟩
    refine ⟨⟨M,hfirst,hsecond,?_,?_,?_,?_,?_⟩⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i => ?_) i
      · refine Fin.lastCases ?_ (fun j _ => ?_) j
        · intro hij; exact False.elim (hij rfl)
        · rw [hMnew,hMold]
          exact (hNdis j).symm
      · refine Fin.lastCases (fun _ => ?_) (fun j hij => ?_) j
        · rw [hMold,hMnew]
          exact hNdis i
        · rw [hMold,hMold]
          exact C.disjoint i j (fun h => hij (congrArg Fin.castSucc h))
    · intro i j
      refine Fin.lastCases ?_ (fun i => ?_) i
      · intro hij
        have hj := j.isLt
        simp only [Fin.lt_def,Fin.val_last] at hij
        omega
      · refine Fin.lastCases (fun _ => ?_) (fun j hij => ?_) j
        · exact Or.inr (by rw [hMold,hMnew]; exact hNcycles i)
        · rcases C.squares i j (by simpa using hij) with h | h
          · exact Or.inl h
          · exact Or.inr (by rw [hMold,hMold]; exact h)
    · intro i
      refine Fin.lastCases (fun _ => ?_) (fun i hi => ?_) i
      · rw [hMnew]
        exact hNav
      · rw [hMold]
        exact C.unmarked i hi
    · rw [hthird]
      exact C.contains_marks
    · rw [hthird]
      exact C.exactly_marks

end TuranUniversality.StructuralThree.MarkedMatchingCatalogue
