module

public import TuranUniversality.StructuralThree.DenseBipartiteMatching
public import TuranUniversality.Weighted.Pairing
public import Mathlib.Combinatorics.SimpleGraph.Basic

@[expose] public section

/-! # Actual perfect-pairing completion avoiding bounded forbidden degree

An even finite carrier of size at least 4d has a genuine perfect pairing
avoiding any forbidden graph of degree at most d. Prescribed disjoint
pairs can be retained by applying the construction to their complement.
Prescribed pairs may themselves belong to the forbidden graph; no new
forbidden pair is added. This supports the exceptional marked chords in
the rigid-code construction.
-/

namespace TuranUniversality.Weighted.PerfectPairing

universe u
variable {V : Type u} [DecidableEq V]

def crossPair {L R : Finset V} (f : L ≃ R) (a : L) : Finset V :=
  {a.val,(f a).val}

def ofBipartite {L R : Finset V} (hLR : Disjoint L R) (f : L ≃ R) : PerfectPairing (L ∪ R) where
  pairs := Finset.univ.image (crossPair f)
  pair_card := by
    intro p hp
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hp
    have hne : a.val ≠ (f a).val := by
      intro heq
      exact Finset.disjoint_left.mp hLR a.property (heq.symm ▸ (f a).property)
    simp [crossPair,hne]
  disjoint := by
    intro p hp q hq hpq
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hq
    have hsep (l : L) (r : R) : l.val ≠ r.val := by
      intro heq
      exact Finset.disjoint_left.mp hLR l.property (heq.symm ▸ r.property)
    apply Finset.disjoint_left.mpr
    intro z hza hzb
    simp only [id,crossPair,Finset.mem_insert,Finset.mem_singleton] at hza hzb
    have hab : a = b := by
      rcases hza with hza | hza <;> rcases hzb with hzb | hzb
      · exact Subtype.ext (hza.symm.trans hzb)
      · exact False.elim (hsep a (f b) (hza.symm.trans hzb))
      · exact False.elim (hsep b (f a) (hzb.symm.trans hza))
      · exact f.injective (Subtype.ext (hza.symm.trans hzb))
    exact hpq (congrArg (crossPair f) hab)
  cover := by
    ext z
    constructor
    · intro hz
      obtain ⟨p,hp,hzp⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hp
      rcases (show z = a.val ∨ z = (f a).val by simpa [crossPair] using hzp) with rfl | rfl
      · exact Finset.mem_union_left _ a.property
      · exact Finset.mem_union_right _ (f a).property
    · intro hz
      rcases Finset.mem_union.mp hz with hzL | hzR
      · exact Finset.mem_biUnion.mpr ⟨crossPair f ⟨z,hzL⟩,
          Finset.mem_image.mpr ⟨⟨z,hzL⟩,Finset.mem_univ _,rfl⟩,by simp [crossPair]⟩
      · exact Finset.mem_biUnion.mpr ⟨crossPair f (f.symm ⟨z,hzR⟩),
          Finset.mem_image.mpr ⟨f.symm ⟨z,hzR⟩,Finset.mem_univ _,rfl⟩,by simp [crossPair]⟩

def onEqual {I J : Finset V} (M : PerfectPairing I) (h : I = J) : PerfectPairing J where
  pairs := M.pairs
  pair_card := M.pair_card
  disjoint := M.disjoint
  cover := M.cover.trans h

def append {I J : Finset V} (M : PerfectPairing I) (N : PerfectPairing J)
    (hIJ : Disjoint I J) : PerfectPairing (I ∪ J) where
  pairs := M.pairs ∪ N.pairs
  pair_card := by
    intro p hp
    exact (Finset.mem_union.mp hp).elim (M.pair_card p) (N.pair_card p)
  disjoint := by
    have hc (p : Finset V) (hp : p ∈ M.pairs) (q : Finset V) (hq : q ∈ N.pairs) : Disjoint p q :=
      hIJ.mono (M.pair_subset p hp) (N.pair_subset q hq)
    intro p hp q hq hpq
    rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hq with hq | hq
    · exact M.disjoint hp hq hpq
    · exact hc p hp q hq
    · exact (hc q hq p hp).symm
    · exact N.disjoint hp hq hpq
  cover := by rw [Finset.union_biUnion,M.cover,N.cover]

end TuranUniversality.Weighted.PerfectPairing

namespace TuranUniversality.StructuralThree.PerfectPairingCompletion

open Weighted
universe u
variable {V : Type u} [DecidableEq V]

def Avoids (D : SimpleGraph V) {I : Finset V} (M : PerfectPairing I) : Prop :=
  ∀ p ∈ M.pairs, ∀ a ∈ p, ∀ b ∈ p, ¬ D.Adj a b

theorem subtype_filter_card_le (A I : Finset V) (hAI : A ⊆ I) (p : V → Prop)
    [DecidablePred p] :
    (Finset.univ.filter fun a : A => p a.val).card ≤ (I.filter p).card := by
  classical
  let s : Finset A := Finset.univ.filter fun a => p a.val
  have hi : Function.Injective (fun a : A => a.val) := Subtype.val_injective
  calc
    _ = (s.image Subtype.val).card := (Finset.card_image_of_injective s hi).symm
    _ ≤ (I.filter p).card := by
      apply Finset.card_le_card
      intro a ha
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_filter.mpr ⟨hAI b.property,(Finset.mem_filter.mp hb).2⟩

/-- Dense allowed pairs on a finite even set give an actual perfect
pairing. The 4d bound is sufficient for the manuscript's larger margins. -/
theorem exists_avoiding (I : Finset V) (D : SimpleGraph V) [DecidableRel D.Adj]
    (d : ℕ) (heven : Even I.card) (hsize : 4*d ≤ I.card)
    (hdegree : ∀ a ∈ I, (I.filter (D.Adj a)).card ≤ d) :
    ∃ M : PerfectPairing I, Avoids D M := by
  classical
  obtain ⟨k,hk⟩ := heven
  obtain ⟨L,hLI,hLc⟩ := Finset.exists_subset_card_eq (s := I) (n := k) (by omega)
  let R := I \ L
  have hRI : R ⊆ I := Finset.sdiff_subset
  have hLR : Disjoint L R := Finset.disjoint_sdiff
  have hRcard : R.card = k := by
    dsimp [R]
    rw [Finset.card_sdiff_of_subset hLI,hLc]
    omega
  have hcover : L ∪ R = I := Finset.union_sdiff_of_subset hLI
  have hcard : Fintype.card L = Fintype.card R := by simp only [Fintype.card_coe,hLc,hRcard]
  have hhalf : 2*d ≤ Fintype.card R := by simp only [Fintype.card_coe,hRcard]; omega
  have hleft (a : L) : (Finset.univ.filter fun b : R => D.Adj a.val b.val).card ≤ d :=
    (subtype_filter_card_le R I hRI (D.Adj a.val)).trans (hdegree a.val (hLI a.property))
  have hright (b : R) : (Finset.univ.filter fun a : L => D.Adj a.val b.val).card ≤ d := by
    apply (subtype_filter_card_le L I hLI (fun a => D.Adj a b.val)).trans
    simpa only [D.adj_comm] using hdegree b.val (hRI b.property)
  obtain ⟨f,hf⟩ := DenseBipartiteMatching.exists_equiv_avoiding
    (fun a : L => fun b : R => D.Adj a.val b.val) d hcard hhalf hleft hright
  let M := (PerfectPairing.ofBipartite hLR f).onEqual hcover
  refine ⟨M,?_⟩
  intro p hp a ha b hb
  obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hp
  simp only [PerfectPairing.crossPair,Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact D.loopless.irrefl _
  · exact hf l
  · exact fun h => hf l h.symm
  · exact D.loopless.irrefl _

/-- A prescribed actual pairing extends, while every newly added pair
avoids the bounded-degree forbidden graph. Prescribed exceptional edges
are allowed, as required for the three marked distance-two chords. -/
theorem extends_prescribed {I J : Finset V} (P : PerfectPairing J) (hJI : J ⊆ I)
    (D : SimpleGraph V) [DecidableRel D.Adj] (d : ℕ) (heven : Even I.card)
    (hsize : 4*d ≤ (I \ J).card)
    (hdegree : ∀ a ∈ I, (I.filter (D.Adj a)).card ≤ d) :
    ∃ M : PerfectPairing I, P.pairs ⊆ M.pairs ∧
      ∀ p ∈ M.pairs, p ∉ P.pairs → ∀ a ∈ p, ∀ b ∈ p, ¬ D.Adj a b := by
  have hremEven : Even (I \ J).card := by
    obtain ⟨k,hk⟩ := heven
    refine ⟨k-P.pairs.card,?_⟩
    have hpc := P.card_cover
    have hcard := Finset.card_sdiff_of_subset hJI
    have hle := Finset.card_le_card hJI
    omega
  have hremDegree (a : V) (ha : a ∈ I \ J) : ((I \ J).filter (D.Adj a)).card ≤ d := by
    exact (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans
      (hdegree a (Finset.mem_sdiff.mp ha).1)
  obtain ⟨Q,hQ⟩ := exists_avoiding (I \ J) D d hremEven hsize hremDegree
  let M := (P.append Q Finset.disjoint_sdiff).onEqual
    (Finset.union_sdiff_of_subset hJI)
  refine ⟨M,Finset.subset_union_left,?_⟩
  intro p hp hnot
  have hq : p ∈ Q.pairs := (Finset.mem_union.mp hp).resolve_left hnot
  exact hQ p hq

theorem extends_avoiding {I J : Finset V} (P : PerfectPairing J) (hJI : J ⊆ I)
    (D : SimpleGraph V) [DecidableRel D.Adj] (d : ℕ) (heven : Even I.card)
    (hsize : 4*d ≤ (I \ J).card)
    (hdegree : ∀ a ∈ I, (I.filter (D.Adj a)).card ≤ d) (hP : Avoids D P) :
    ∃ M : PerfectPairing I, P.pairs ⊆ M.pairs ∧ Avoids D M := by
  obtain ⟨M,hsub,hnew⟩ := extends_prescribed P hJI D d heven hsize hdegree
  refine ⟨M,hsub,?_⟩
  intro p hp
  by_cases hold : p ∈ P.pairs
  · exact hP p hold
  · exact hnew p hp hold

end TuranUniversality.StructuralThree.PerfectPairingCompletion
