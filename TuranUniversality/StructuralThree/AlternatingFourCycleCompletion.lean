module

public import TuranUniversality.StructuralThree.PairingFamilyExtension

@[expose] public section

/-! # Choosing real alternating four-cycle gadgets

The root-code construction needs prescribed four-cycles, not merely
disjoint perfect matchings. A matching meets a set of s used vertices
in at most s edges. This counting fact allows two old edges to be chosen
and crossed while avoiding every already used vertex and a bounded-degree
forbidden graph. The selected cross edges are an actual partial pairing.
-/

namespace TuranUniversality.Weighted.PerfectPairing

universe u
variable {V : Type u} [DecidableEq V] {I : Finset V}

theorem exists_pair_disjoint (M : PerfectPairing I) (S : Finset V)
    (hsize : S.card < M.pairs.card) :
    ∃ p ∈ M.pairs, Disjoint p S := by
  classical
  by_contra h
  push Not at h
  have hnon : ∀ p ∈ M.pairs, (p ∩ S).Nonempty :=
    fun p hp => Finset.not_disjoint_iff_nonempty_inter.mp (h p hp)
  have hdis : (M.pairs : Set (Finset V)).PairwiseDisjoint (fun p => p ∩ S) := by
    intro p hp q hq hpq
    exact (M.disjoint hp hq hpq).mono Finset.inter_subset_left Finset.inter_subset_left
  have hsub : M.pairs.biUnion (fun p => p ∩ S) ⊆ S := by
    intro a ha
    obtain ⟨p,_,hp⟩ := Finset.mem_biUnion.mp ha
    exact (Finset.mem_inter.mp hp).2
  exact (not_le_of_gt hsize) ((Finset.card_le_card_biUnion hdis hnon).trans
    (Finset.card_le_card hsub))

def single (a b : V) (hab : a ≠ b) : PerfectPairing {a,b} where
  pairs := {{a,b}}
  pair_card := by
    intro p hp
    have heq : p = {a,b} := Finset.mem_singleton.mp hp
    rw [heq,Finset.card_pair hab]
  disjoint := by simp
  cover := by simp

end TuranUniversality.Weighted.PerfectPairing

namespace TuranUniversality.StructuralThree.AlternatingFourCycleCompletion

open Weighted PerfectPairingCompletion
universe u
variable {V : Type u} [DecidableEq V] {I J : Finset V}

/-- Two old disjoint edges and their two cross edges form a genuine
alternating cycle on four distinct vertices. -/
def AlternatingFourCycle (M : PerfectPairing I) (N : PerfectPairing J) : Prop :=
  ∃ u v w z : V, u ≠ v ∧ w ≠ z ∧ Disjoint ({u,v} : Finset V) {w,z} ∧
    {u,v} ∈ M.pairs ∧ {w,z} ∈ M.pairs ∧ {u,w} ∈ N.pairs ∧ {v,z} ∈ N.pairs

theorem AlternatingFourCycle.mono {K : Finset V} {M : PerfectPairing I}
    {N : PerfectPairing J} {Q : PerfectPairing K}
    (h : AlternatingFourCycle M N) (hsub : N.pairs ⊆ Q.pairs) :
    AlternatingFourCycle M Q := by
  obtain ⟨u,v,w,z,huv,hwz,hdis,hp,hq,hcross₁,hcross₂⟩ := h
  exact ⟨u,v,w,z,huv,hwz,hdis,hp,hq,hsub hcross₁,hsub hcross₂⟩

theorem single_avoids (D : SimpleGraph V) (a b : V) (hab : a ≠ b)
    (hD : ¬ D.Adj a b) : Avoids D (PerfectPairing.single a b hab) := by
  intro p hp x hx y hy
  have hp' : p = {a,b} := Finset.mem_singleton.mp hp
  subst p
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact D.loopless.irrefl _
  · exact hD
  · exact fun h => hD h.symm
  · exact D.loopless.irrefl _

theorem append_avoids (D : SimpleGraph V) (P : PerfectPairing I) (Q : PerfectPairing J)
    (hIJ : Disjoint I J) (hP : Avoids D P) (hQ : Avoids D Q) :
    Avoids D (P.append Q hIJ) := by
  intro p hp
  exact (Finset.mem_union.mp hp).elim (hP p) (hQ p)

/-- Four fresh vertices and two safe cross edges can be selected from
any actual perfect pairing under an explicit cardinality margin. -/
theorem exists_gadget (M : PerfectPairing I) (S : Finset V)
    (D : SimpleGraph V) [DecidableRel D.Adj] (d : ℕ)
    (hdegree : ∀ a ∈ I, (I.filter (D.Adj a)).card ≤ d)
    (hsize : 2*(S.card+2+2*d) < I.card) :
    ∃ K : Finset V, K ⊆ I ∧ K.card = 4 ∧ Disjoint K S ∧
      ∃ Q : PerfectPairing K, Avoids D Q ∧ AlternatingFourCycle M Q := by
  classical
  have hMcard := M.card_cover
  obtain ⟨p,hp,hpS⟩ := M.exists_pair_disjoint S (by omega)
  obtain ⟨u,v,huv,hpEq⟩ := Finset.card_eq_two.mp (M.pair_card p hp)
  subst p
  have huI : u ∈ I := M.pair_subset _ hp (by simp)
  have hvI : v ∈ I := M.pair_subset _ hp (by simp)
  let T := S ∪ {u,v} ∪ (I.filter (D.Adj u)) ∪ (I.filter (D.Adj v))
  have hTcard : T.card ≤ S.card+2+2*d := by
    calc
      _ ≤ ((S.card+({u,v} : Finset V).card)+(I.filter (D.Adj u)).card)+
          (I.filter (D.Adj v)).card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
            (Finset.card_union_le _ _) _)) _)
      _ ≤ S.card+2+2*d := by
        rw [Finset.card_pair huv]
        have h₁ := hdegree u huI
        have h₂ := hdegree v hvI
        omega
  obtain ⟨q,hq,hqT⟩ := M.exists_pair_disjoint T (by omega)
  obtain ⟨w,z,hwz,hqEq⟩ := Finset.card_eq_two.mp (M.pair_card q hq)
  subst q
  have hwI : w ∈ I := M.pair_subset _ hq (by simp)
  have hzI : z ∈ I := M.pair_subset _ hq (by simp)
  have hTsubS : S ⊆ T := by intro a ha; simp only [T,Finset.mem_union]; exact Or.inl (Or.inl (Or.inl ha))
  have hTsubP : ({u,v} : Finset V) ⊆ T := by
    intro a ha; simp only [T,Finset.mem_union]; exact Or.inl (Or.inl (Or.inr ha))
  have hpq : Disjoint ({u,v} : Finset V) {w,z} := (hqT.mono_right hTsubP).symm
  have hqS : Disjoint ({w,z} : Finset V) S := hqT.mono_right hTsubS
  have huw : u ≠ w := by
    intro h
    exact Finset.disjoint_left.mp hpq (show u ∈ ({u,v} : Finset V) by simp) (by simp [h])
  have huz : u ≠ z := by
    intro h
    exact Finset.disjoint_left.mp hpq (show u ∈ ({u,v} : Finset V) by simp) (by simp [h])
  have hvw : v ≠ w := by
    intro h
    exact Finset.disjoint_left.mp hpq (show v ∈ ({u,v} : Finset V) by simp) (by simp [h])
  have hvz : v ≠ z := by
    intro h
    exact Finset.disjoint_left.mp hpq (show v ∈ ({u,v} : Finset V) by simp) (by simp [h])
  have hDu : ¬ D.Adj u w := by
    intro h
    apply Finset.disjoint_left.mp hqT (show w ∈ ({w,z} : Finset V) by simp)
    simp only [T,Finset.mem_union]
    exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hwI,h⟩))
  have hDv : ¬ D.Adj v z := by
    intro h
    apply Finset.disjoint_left.mp hqT (show z ∈ ({w,z} : Finset V) by simp)
    simp only [T,Finset.mem_union]
    exact Or.inr (Finset.mem_filter.mpr ⟨hzI,h⟩)
  have hcross : Disjoint ({u,w} : Finset V) {v,z} := by
    simp only [Finset.disjoint_left,Finset.mem_insert,Finset.mem_singleton]
    intro a ha hb
    rcases ha with rfl | rfl <;> rcases hb with hb | hb
    · exact huv hb
    · exact huz hb
    · exact hvw hb.symm
    · exact hwz hb
  let K := ({u,v} : Finset V) ∪ {w,z}
  have heq : ({u,w} : Finset V) ∪ {v,z} = K := by
    ext a
    simp only [K,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    tauto
  let Q := ((PerfectPairing.single u w huw).append
    (PerfectPairing.single v z hvz) hcross).onEqual heq
  refine ⟨K,Finset.union_subset (M.pair_subset _ hp) (M.pair_subset _ hq),?_,
    Finset.disjoint_union_left.mpr ⟨hpS,hqS⟩,Q,?_,?_⟩
  · dsimp [K]
    rw [Finset.card_union_of_disjoint hpq,Finset.card_pair huv,Finset.card_pair hwz]
  · exact append_avoids D _ _ hcross (single_avoids D u w huw hDu) (single_avoids D v z hvz hDv)
  · exact ⟨u,v,w,z,huv,hwz,hpq,hp,hq,
      Finset.mem_union_left _ (Finset.mem_singleton_self _),
      Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩

/-- Prescribe a separate actual four-cycle for every earlier matching,
while preserving an arbitrary initial collection of exceptional pairs. -/
theorem prescribe_squares (k : ℕ) :
    ∀ (M : Fin k → PerfectPairing I) {J : Finset V} (P : PerfectPairing J), J ⊆ I →
    ∀ (D : SimpleGraph V) [DecidableRel D.Adj] (d : ℕ),
    (∀ a ∈ I, (I.filter (D.Adj a)).card ≤ d) →
    2*(J.card+4*k+2+2*d) < I.card →
    ∃ K : Finset V, K ⊆ I ∧ K.card ≤ J.card+4*k ∧
      ∃ Q : PerfectPairing K, P.pairs ⊆ Q.pairs ∧
        (∀ i, AlternatingFourCycle (M i) Q) ∧
        ∀ p ∈ Q.pairs, p ∉ P.pairs → ∀ a ∈ p, ∀ b ∈ p, ¬ D.Adj a b := by
  induction k with
  | zero =>
    intro M J P hJI D _ d hdegree hsize
    refine ⟨J,hJI,by omega,P,Finset.Subset.refl _,fun i => Fin.elim0 i,?_⟩
    intro p hp hn
    exact False.elim (hn hp)
  | succ k ih =>
    intro M J P hJI D _ d hdegree hsize
    obtain ⟨K,hKI,hKcard,Q,hPQ,hQsquares,hQnew⟩ :=
      ih (fun i => M i.succ) P hJI D d hdegree (by omega)
    obtain ⟨L,hLI,hLcard,hLK,R,hRavoid,hRcycle⟩ :=
      exists_gadget (M 0) K D d hdegree (by omega)
    let Q' := Q.append R hLK.symm
    refine ⟨K ∪ L,Finset.union_subset hKI hLI,?_,Q',Finset.Subset.trans hPQ
      Finset.subset_union_left,?_,?_⟩
    · have hcard := Finset.card_union_le K L
      omega
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact hRcycle.mono Finset.subset_union_right
      · exact (hQsquares i).mono Finset.subset_union_left
    · intro p hp hnot
      rcases Finset.mem_union.mp hp with hp | hp
      · exact hQnew p hp hnot
      · exact hRavoid p hp

/-- Extend a real catalogue by one matching. Besides pairwise edge
disjointness, the new matching forms an alternating four-cycle with
every earlier matching, and all prescribed exceptional pairs survive. -/
theorem extend_catalogue {k : ℕ} (D : SimpleGraph V) [DecidableRel D.Adj]
    (M : Fin k → PerfectPairing I) (P : PerfectPairing J) (hJI : J ⊆ I)
    (hdisjoint : ∀ i, Disjoint (M i).pairs P.pairs)
    (d : ℕ) (heven : Even I.card)
    (hdegree : ∀ a ∈ I, (I.filter (D.Adj a)).card ≤ d)
    (hchoose : 2*(J.card+4*k+2+2*(d+k)) < I.card)
    (hcomplete : J.card+4*k+4*(d+k) ≤ I.card) :
    ∃ N : PerfectPairing I, P.pairs ⊆ N.pairs ∧
      (∀ i, Disjoint (M i).pairs N.pairs) ∧
      (∀ i, AlternatingFourCycle (M i) N) ∧
      ∀ p ∈ N.pairs, p ∉ P.pairs → ∀ a ∈ p, ∀ b ∈ p, ¬ D.Adj a b := by
  classical
  let F := PairingFamilyExtension.forbidden D M
  have hFdegree : ∀ a ∈ I, (I.filter (F.Adj a)).card ≤ d+k :=
    PairingFamilyExtension.forbidden_degree D M d hdegree
  obtain ⟨K,hKI,hKcard,Q,hPQ,hcycles,hQnew⟩ :=
    prescribe_squares k M P hJI F (d+k) hFdegree hchoose
  obtain ⟨N,hQN,hNnew⟩ := PerfectPairingCompletion.extends_prescribed Q hKI F (d+k)
    heven (by rw [Finset.card_sdiff_of_subset hKI]; omega) hFdegree
  have hnew : ∀ p ∈ N.pairs, p ∉ P.pairs → ∀ a ∈ p, ∀ b ∈ p, ¬ F.Adj a b := by
    intro p hp hnot
    by_cases hpQ : p ∈ Q.pairs
    · exact hQnew p hpQ hnot
    · exact hNnew p hp hpQ
  refine ⟨N,Finset.Subset.trans hPQ hQN,?_,fun i => (hcycles i).mono hQN,?_⟩
  · intro i
    apply ((M i).avoids_graph_iff_disjoint N).mp
    intro p hp a ha b hb hedge
    by_cases hOld : p ∈ P.pairs
    · exact ((M i).avoids_graph_iff_disjoint P).mpr (hdisjoint i) p hOld a ha b hb hedge
    · exact hnew p hp hOld a ha b hb (Or.inr ⟨i,hedge⟩)
  · intro p hp hOld a ha b hb hedge
    exact hnew p hp hOld a ha b hb (Or.inl hedge)

end TuranUniversality.StructuralThree.AlternatingFourCycleCompletion
