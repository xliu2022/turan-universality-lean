module

public import TuranUniversality.StructuralThree.PerfectPairingCompletion
public import TuranUniversality.Weighted.Codes

@[expose] public section

/-! # Extending actual disjoint code matchings with prescribed pairs

Each earlier perfect pairing forbids at most one neighbor at a vertex.
Thus a prescribed partial pairing can be completed while avoiding an
arbitrary bounded-degree graph and every earlier code matching. Repeated
completion constructs an actual edge-disjoint family; no CodeSystem
existence assumption is used.
-/

namespace TuranUniversality.Weighted.PerfectPairing

universe u
variable {V : Type u} [DecidableEq V] {I J : Finset V}

def graph (M : PerfectPairing I) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ∃ p ∈ M.pairs, a ∈ p ∧ b ∈ p
  symm := ⟨by
    rintro a b ⟨hab,p,hp,ha,hb⟩
    exact ⟨hab.symm,p,hp,hb,ha⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

instance (M : PerfectPairing I) : DecidableRel M.graph.Adj := by
  intro a b
  change Decidable (a ≠ b ∧ ∃ p ∈ M.pairs, a ∈ p ∧ b ∈ p)
  infer_instance

theorem graph_right_unique (M : PerfectPairing I) {a b c : V}
    (hab : M.graph.Adj a b) (hac : M.graph.Adj a c) : b = c := by
  obtain ⟨hab,p,hp,ha,hb⟩ := hab
  obtain ⟨hac,q,hq,haq,hc⟩ := hac
  have hpq : p = q := by
    by_contra hne
    exact Finset.disjoint_left.mp (M.disjoint hp hq hne) ha haq
  subst q
  have hcard : (p.erase a).card ≤ 1 := by rw [Finset.card_erase_of_mem ha,M.pair_card p hp]
  exact Finset.card_le_one.mp hcard b (Finset.mem_erase.mpr ⟨hab.symm,hb⟩)
    c (Finset.mem_erase.mpr ⟨hac.symm,hc⟩)

theorem graph_degree_le_one (M : PerfectPairing I) (S : Finset V) (a : V) :
    (S.filter (M.graph.Adj a)).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro b hb c hc
  exact M.graph_right_unique (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hc).2

theorem pair_eq_of_two_mem (M : PerfectPairing I) {p : Finset V} (hp : p ∈ M.pairs)
    {a b : V} (hab : a ≠ b) (ha : a ∈ p) (hb : b ∈ p) : p = {a,b} := by
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · intro c hc
    rcases (show c = a ∨ c = b by simpa only [Finset.mem_insert,Finset.mem_singleton] using hc) with rfl | rfl
    · exact ha
    · exact hb
  · rw [M.pair_card p hp,Finset.card_pair hab]

theorem avoids_graph_iff_disjoint (M : PerfectPairing I) (N : PerfectPairing J) :
    StructuralThree.PerfectPairingCompletion.Avoids M.graph N ↔ Disjoint M.pairs N.pairs := by
  constructor
  · intro h
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨a,b,hab,hpab⟩ := Finset.card_eq_two.mp (M.pair_card p hp)
    subst p
    exact h {a,b} hq a (by simp) b (by simp)
      ⟨hab,{a,b},hp,by simp,by simp⟩
  · intro h p hp a ha b hb hab
    obtain ⟨hne,q,hq,haq,hbq⟩ := hab
    have hpq : p = q := (N.pair_eq_of_two_mem hp hne ha hb).trans
      (M.pair_eq_of_two_mem hq hne haq hbq).symm
    have hpM : p ∈ M.pairs := by simpa only [hpq] using hq
    exact Finset.disjoint_left.mp h hpM hp

def empty : PerfectPairing (∅ : Finset V) where
  pairs := ∅
  pair_card := by simp
  disjoint := by simp
  cover := by simp

end TuranUniversality.Weighted.PerfectPairing

namespace TuranUniversality.StructuralThree.PairingFamilyExtension

open Weighted PerfectPairingCompletion
open scoped BigOperators
universe u
variable {V : Type u} [DecidableEq V] {I J : Finset V}

def forbidden {k : ℕ} (D : SimpleGraph V) (M : Fin k → PerfectPairing I) : SimpleGraph V where
  Adj a b := D.Adj a b ∨ ∃ i, (M i).graph.Adj a b
  symm := ⟨by
    intro a b h
    rcases h with h | ⟨i,h⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨i,h.symm⟩⟩
  loopless := ⟨fun a h => by
    rcases h with h | ⟨i,h⟩
    · exact D.loopless.irrefl a h
    · exact (M i).graph.loopless.irrefl a h⟩

instance {k : ℕ} (D : SimpleGraph V) [DecidableRel D.Adj]
    (M : Fin k → PerfectPairing I) : DecidableRel (forbidden D M).Adj := by
  intro a b
  change Decidable (D.Adj a b ∨ ∃ i, (M i).graph.Adj a b)
  infer_instance

theorem forbidden_degree {k : ℕ} (D : SimpleGraph V) [DecidableRel D.Adj]
    (M : Fin k → PerfectPairing I) (d : ℕ)
    (hdegree : ∀ a ∈ I, (I.filter (D.Adj a)).card ≤ d) (a : V) (ha : a ∈ I) :
    (I.filter ((forbidden D M).Adj a)).card ≤ d+k := by
  classical
  have hsub : I.filter ((forbidden D M).Adj a) ⊆
      (I.filter (D.Adj a)) ∪ Finset.univ.biUnion (fun i : Fin k => I.filter ((M i).graph.Adj a)) := by
    intro b hb
    obtain ⟨hbI,hb⟩ := Finset.mem_filter.mp hb
    rcases hb with h | ⟨i,h⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbI,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hbI,h⟩⟩)
  have hsum : (∑ i : Fin k, (I.filter ((M i).graph.Adj a)).card) ≤ k := by
    calc
      _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ => (M i).graph_degree_le_one I a
      _ = k := by simp
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (hdegree a ha)
      ((Finset.card_biUnion_le).trans hsum)))

/-- Every prescribed pair is retained. All new pairs avoid D, and the
entire new matching avoids all earlier actual pairings. -/
theorem extend_prescribed {k : ℕ} (D : SimpleGraph V) [DecidableRel D.Adj]
    (M : Fin k → PerfectPairing I) (P : PerfectPairing J) (hJI : J ⊆ I)
    (hdisjoint : ∀ i, Disjoint (M i).pairs P.pairs)
    (d : ℕ) (heven : Even I.card) (hsize : 4*(d+k) ≤ (I \ J).card)
    (hdegree : ∀ a ∈ I, (I.filter (D.Adj a)).card ≤ d) :
    ∃ N : PerfectPairing I, P.pairs ⊆ N.pairs ∧
      (∀ i, Disjoint (M i).pairs N.pairs) ∧
      ∀ p ∈ N.pairs, p ∉ P.pairs → ∀ a ∈ p, ∀ b ∈ p, ¬ D.Adj a b := by
  classical
  obtain ⟨N,hsub,hnew⟩ := PerfectPairingCompletion.extends_prescribed P hJI (forbidden D M)
    (d+k) heven hsize (forbidden_degree D M d hdegree)
  refine ⟨N,hsub,?_,?_⟩
  · intro i
    apply ((M i).avoids_graph_iff_disjoint N).mp
    intro p hp a ha b hb hedge
    by_cases hOld : p ∈ P.pairs
    · exact ((M i).avoids_graph_iff_disjoint P).mpr (hdisjoint i) p hOld a ha b hb hedge
    · exact hnew p hp hOld a ha b hb (Or.inr ⟨i,hedge⟩)
  · intro p hp hOld a ha b hb hedge
    exact hnew p hp hOld a ha b hb (Or.inl hedge)

/-- Repeated bounded-degree completion constructs a whole disjoint
family, with every matching avoiding the given background graph. -/
theorem exists_family (I : Finset V) (D : SimpleGraph V) [DecidableRel D.Adj]
    (d m : ℕ) (heven : Even I.card) (hsize : 4*(d+m) ≤ I.card)
    (hdegree : ∀ a ∈ I, (I.filter (D.Adj a)).card ≤ d) :
    ∃ M : Fin m → PerfectPairing I,
      (∀ i, Avoids D (M i)) ∧
      ∀ i j, i ≠ j → Disjoint (M i).pairs (M j).pairs := by
  induction m with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨M,havoid,hdis⟩ := ih (by omega)
    obtain ⟨N,_,hNdis,hNnew⟩ := extend_prescribed D M (PerfectPairing.empty (V := V))
      (Finset.empty_subset I) (by intro i; simp [PerfectPairing.empty]) d heven
      (by simpa only [Finset.sdiff_empty] using (show 4*(d+m) ≤ I.card by omega)) hdegree
    have hNav : Avoids D N := by
      intro p hp
      exact hNnew p hp (by simp [PerfectPairing.empty])
    refine ⟨Fin.cases N M,?_,?_⟩
    · intro i
      exact Fin.cases hNav (fun i => havoid i) i
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · intro j
        refine Fin.cases ?_ (fun j _ => (hNdis j).symm) j
        intro hne
        exact False.elim (hne rfl)
      · intro j
        refine Fin.cases (fun _ => hNdis i) (fun j hij => ?_) j
        exact hdis i j (fun heq => hij (congrArg Fin.succ heq))

end TuranUniversality.StructuralThree.PairingFamilyExtension
