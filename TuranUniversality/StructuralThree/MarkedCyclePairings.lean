module

public import TuranUniversality.StructuralThree.AlternatingCycleHamiltonian

@[expose] public section

/-! # Completing the third matching with exactly three marked chords

The same-side cyclic neighbors are exactly the distance-two chords in
the alternating root cycle. Their forbidden degree is at most two.
Three disjoint chords are prescribed before completion; the resulting
third perfect matching has no other chord of this kind, and has an
alternating four-cycle with each of the first two matchings.
-/

namespace TuranUniversality.StructuralThree.MarkedCyclePairings

open Weighted Construction PerfectPairingCompletion AlternatingFourCycleCompletion
open AlternatingCyclePairings
universe u
variable {V : Type u} [DecidableEq V]

def permutationGraph (π : V ≃ V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ (π a = b ∨ π b = a)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (π : V ≃ V) : DecidableRel (permutationGraph π).Adj := by
  intro a b
  change Decidable (a ≠ b ∧ (π a = b ∨ π b = a))
  infer_instance

theorem permutationGraph_degree (π : V ≃ V) (S : Finset V) (a : V) :
    (S.filter ((permutationGraph π).Adj a)).card ≤ 2 := by
  have hsub : S.filter ((permutationGraph π).Adj a) ⊆ {π a,π.symm a} := by
    intro b hb
    obtain ⟨_,_,h | h⟩ := Finset.mem_filter.mp hb
    · simp only [Finset.mem_insert,Finset.mem_singleton]
      exact Or.inl h.symm
    · simp only [Finset.mem_insert,Finset.mem_singleton]
      exact Or.inr (π.eq_symm_apply.mpr h)
  exact (Finset.card_le_card hsub).trans (by
    by_cases heq : π a=π.symm a
    · simp [heq]
    · rw [Finset.card_pair heq])

def distanceTwo (n : ℕ) [NeZero n] : SimpleGraph (Fin n ⊕ Fin n) :=
  permutationGraph (Equiv.sumCongr (Equiv.addRight (1 : Fin n)) (Equiv.addRight (1 : Fin n)))

instance (n : ℕ) [NeZero n] : DecidableRel (distanceTwo n).Adj :=
  inferInstanceAs (DecidableRel (permutationGraph _).Adj)

theorem distanceTwo_degree (n : ℕ) [NeZero n] (S : Finset (Fin n ⊕ Fin n))
    (a : Fin n ⊕ Fin n) : (S.filter ((distanceTwo n).Adj a)).card ≤ 2 :=
  permutationGraph_degree _ _ _

@[simp] theorem distanceTwo_cross (n : ℕ) [NeZero n] (a b : Fin n) :
    ¬ (distanceTwo n).Adj (Sum.inl a) (Sum.inr b) := by
  simp [distanceTwo,permutationGraph]

theorem cycle_matchings_avoid (n : ℕ) [NeZero n] (σ : Fin n ≃ Fin n) :
    Avoids (distanceTwo n) (bipartitePairing σ) := by
  intro p hp a ha b hb
  obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hp
  simp only [bipartitePair,Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (distanceTwo n).loopless.irrefl _
  · exact distanceTwo_cross n _ _
  · exact fun h => distanceTwo_cross n _ _ h.symm
  · exact (distanceTwo n).loopless.irrefl _

theorem add_one_mk {n a : ℕ} [NeZero n] (ha : a < n) (ha1 : a+1 < n) :
    (⟨a,ha⟩ : Fin n)+1 = ⟨a+1,ha1⟩ := by
  apply Fin.ext
  change (a+(1%n))%n=a+1
  rw [Nat.mod_eq_of_lt (show 1<n by omega),Nat.mod_eq_of_lt ha1]

def markerPairs (n e : ℕ) (he : e+5<n) : Finset (Finset (Fin n ⊕ Fin n)) :=
  {{Sum.inl ⟨0,by omega⟩,Sum.inl ⟨1,by omega⟩},
   {Sum.inr ⟨2,by omega⟩,Sum.inr ⟨3,by omega⟩},
   {Sum.inr ⟨e+4,by omega⟩,Sum.inr ⟨e+5,he⟩}}

def markerVertices (n e : ℕ) (he : e+5<n) : Finset (Fin n ⊕ Fin n) :=
  (markerPairs n e he).biUnion id

theorem marker_pairing (n e : ℕ) [NeZero n] (he : e+5<n) :
    ∃ P : PerfectPairing (markerVertices n e he),
      P.pairs=markerPairs n e he ∧ (markerVertices n e he).card=6 ∧
      (∀ σ : Fin n ≃ Fin n, Disjoint (bipartitePairing σ).pairs P.pairs) ∧
      ∀ p ∈ P.pairs, ∃ a ∈ p, ∃ b ∈ p, (distanceTwo n).Adj a b := by
  let a : Fin n ⊕ Fin n := Sum.inl ⟨0,by omega⟩
  let b : Fin n ⊕ Fin n := Sum.inl ⟨1,by omega⟩
  let c : Fin n ⊕ Fin n := Sum.inr ⟨2,by omega⟩
  let d : Fin n ⊕ Fin n := Sum.inr ⟨3,by omega⟩
  let f : Fin n ⊕ Fin n := Sum.inr ⟨e+4,by omega⟩
  let g : Fin n ⊕ Fin n := Sum.inr ⟨e+5,he⟩
  have hab : a≠b := by simp [a,b]
  have hcd : c≠d := by simp [c,d]
  have hfg : f≠g := by simp [f,g]
  have h₁ : Disjoint ({a,b} : Finset _) {c,d} := by simp [a,b,c,d]
  have h₂ : Disjoint (({a,b} : Finset _) ∪ {c,d}) {f,g} := by
    simp [a,b,c,d,f,g,Fin.ext_iff]
  let Q := ((PerfectPairing.single a b hab).append (PerfectPairing.single c d hcd) h₁).append
    (PerfectPairing.single f g hfg) h₂
  have hQpairs : Q.pairs=markerPairs n e he := by
    ext p
    simp only [Q,PerfectPairing.append,PerfectPairing.single,markerPairs,
      Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    change (p={a,b} ∨ p={c,d}) ∨ p={f,g} ↔ p={a,b} ∨ p={c,d} ∨ p={f,g}
    tauto
  have hsupport : (({a,b} : Finset _) ∪ {c,d}) ∪ {f,g}=markerVertices n e he := by
    rw [← Q.cover,hQpairs]
    rfl
  let P := Q.onEqual hsupport
  refine ⟨P,hQpairs,?_,?_,?_⟩
  · rw [← hsupport,Finset.card_union_of_disjoint h₂,Finset.card_union_of_disjoint h₁,
      Finset.card_pair hab,Finset.card_pair hcd,Finset.card_pair hfg]
  · intro σ
    apply ((bipartitePairing σ).avoids_graph_iff_disjoint P).mp
    have hleft : Avoids (bipartitePairing σ).graph (PerfectPairing.single a b hab) :=
      single_avoids _ _ _ _ (graph_left_left σ _ _)
    have hmid : Avoids (bipartitePairing σ).graph (PerfectPairing.single c d hcd) :=
      single_avoids _ _ _ _ (graph_right_right σ _ _)
    have hright : Avoids (bipartitePairing σ).graph (PerfectPairing.single f g hfg) :=
      single_avoids _ _ _ _ (graph_right_right σ _ _)
    exact append_avoids _ _ _ h₂ (append_avoids _ _ _ h₁ hleft hmid) hright
  · have hEdge₁ : (distanceTwo n).Adj a b := by
      refine ⟨hab,Or.inl ?_⟩
      change Sum.inl ((⟨0,by omega⟩ : Fin n)+1)=Sum.inl (⟨1,by omega⟩ : Fin n)
      exact congrArg Sum.inl (add_one_mk (by omega) (by omega))
    have hEdge₂ : (distanceTwo n).Adj c d := by
      refine ⟨hcd,Or.inl ?_⟩
      change Sum.inr ((⟨2,by omega⟩ : Fin n)+1)=Sum.inr (⟨3,by omega⟩ : Fin n)
      exact congrArg Sum.inr (add_one_mk (by omega) (by omega))
    have hEdge₃ : (distanceTwo n).Adj f g := by
      refine ⟨hfg,Or.inl ?_⟩
      change Sum.inr ((⟨e+4,by omega⟩ : Fin n)+1)=Sum.inr (⟨e+5,he⟩ : Fin n)
      exact congrArg Sum.inr (add_one_mk (by omega) (by omega))
    intro p hp
    change p ∈ Q.pairs at hp
    rw [hQpairs] at hp
    have hp' : p={a,b} ∨ p={c,d} ∨ p={f,g} := by
      simpa only [markerPairs,Finset.mem_insert,Finset.mem_singleton] using hp
    rcases hp' with rfl | rfl | rfl
    · exact ⟨a,by simp,b,by simp,hEdge₁⟩
    · exact ⟨c,by simp,d,by simp,hEdge₂⟩
    · exact ⟨f,by simp,g,by simp,hEdge₃⟩

/-- An actual third perfect matching with exactly the three prescribed
same-side cyclic chords. It is disjoint from both alternating cycle
matchings and has a real four-cycle with each of them. -/
theorem exists_marked_third (n e : ℕ) [NeZero n] (hn : 25 ≤ n) (he : e+5<n) :
    ∃ N : PerfectPairing (Finset.univ : Finset (Fin n ⊕ Fin n)),
      Disjoint (bipartitePairing (Equiv.refl (Fin n))).pairs N.pairs ∧
      Disjoint (bipartitePairing (Equiv.addRight (1 : Fin n))).pairs N.pairs ∧
      AlternatingFourCycle (bipartitePairing (Equiv.refl (Fin n))) N ∧
      AlternatingFourCycle (bipartitePairing (Equiv.addRight (1 : Fin n))) N ∧
      markerPairs n e he ⊆ N.pairs ∧
      ∀ p ∈ N.pairs, (∃ a ∈ p, ∃ b ∈ p, (distanceTwo n).Adj a b) ↔ p ∈ markerPairs n e he := by
  classical
  obtain ⟨P,hPpairs,hPcard,hPdis,hPedge⟩ := marker_pairing n e he
  let M : Fin 2 → PerfectPairing (Finset.univ : Finset (Fin n ⊕ Fin n)) :=
    Fin.cases (bipartitePairing (Equiv.refl (Fin n)))
      (fun _ => bipartitePairing (Equiv.addRight (1 : Fin n)))
  have hcard : (Finset.univ : Finset (Fin n ⊕ Fin n)).card=2*n := by
    simp [Fintype.card_sum,two_mul]
  have hdis : ∀ i, Disjoint (M i).pairs P.pairs := by
    intro i
    exact Fin.cases (hPdis _) (fun _ => hPdis _) i
  obtain ⟨N,hPN,hNdis,hNcycles,hNnew⟩ := extend_catalogue (distanceTwo n) M P
    (Finset.subset_univ _) hdis 2 (by rw [hcard]; exact even_two_mul n)
    (fun a _ => distanceTwo_degree n _ a)
    (by rw [hPcard,hcard]; omega) (by rw [hPcard,hcard]; omega)
  refine ⟨N,hNdis 0,hNdis 1,hNcycles 0,hNcycles 1,?_,?_⟩
  · simpa only [hPpairs] using hPN
  · intro p hp
    constructor
    · rintro ⟨a,ha,b,hb,hedge⟩
      by_contra hnot
      have hpP : p ∉ P.pairs := by simpa only [hPpairs] using hnot
      exact hNnew p hp hpP a ha b hb hedge
    · intro hpP
      apply hPedge p
      simpa only [hPpairs] using hpP

end TuranUniversality.StructuralThree.MarkedCyclePairings
