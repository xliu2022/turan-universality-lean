module

public import TuranUniversality.StructuralThree.MarkedMatchingCatalogue

@[expose] public section

/-! # Permutations of actual matching codes -/

namespace TuranUniversality.Weighted.PerfectPairing

universe u v
variable {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W]
variable {I J : Finset V} {K L : Finset W}

theorem pair_mem_iff_graph (M : PerfectPairing I) (a b : V) :
    {a,b} ∈ M.pairs ↔ M.graph.Adj a b := by
  constructor
  · intro hp
    have hab : a≠b := by
      intro heq
      have hc := M.pair_card _ hp
      simp [heq] at hc
    exact ⟨hab,{a,b},hp,by simp,by simp⟩
  · rintro ⟨hab,p,hp,ha,hb⟩
    have heq := M.pair_eq_of_two_mem hp hab ha hb
    simpa only [heq] using hp

def Maps (f : V ≃ W) (M : PerfectPairing I) (N : PerfectPairing K) : Prop :=
  ∀ a b, M.graph.Adj a b ↔ N.graph.Adj (f a) (f b)

theorem Maps.image_mem {f : V ≃ W} {M : PerfectPairing I} {N : PerfectPairing K}
    (h : Maps f M N) {p : Finset V} (hp : p ∈ M.pairs) : p.image f ∈ N.pairs := by
  obtain ⟨a,b,_,hpEq⟩ := Finset.card_eq_two.mp (M.pair_card p hp)
  subst p
  simpa only [Finset.image_insert,Finset.image_singleton] using (N.pair_mem_iff_graph _ _).mpr
    ((h a b).mp ((M.pair_mem_iff_graph _ _).mp hp))

theorem Maps.of_pair_image {f : V ≃ W} {M : PerfectPairing I} {N : PerfectPairing K}
    (h : M.pairs.image (fun p => p.image f)=N.pairs) : Maps f M N := by
  intro a b
  rw [← M.pair_mem_iff_graph,← N.pair_mem_iff_graph,← h]
  constructor
  · intro hp
    exact Finset.mem_image.mpr ⟨{a,b},hp,by simp⟩
  · intro hp
    obtain ⟨p,hp,heq⟩ := Finset.mem_image.mp hp
    have hpEq : p={a,b} := Finset.image_injective f.injective (by simpa using heq)
    simpa only [hpEq] using hp

theorem Maps.symm {f : V ≃ W} {M : PerfectPairing I} {N : PerfectPairing K}
    (h : Maps f M N) : Maps f.symm N M := by
  intro a b
  simpa only [f.apply_symm_apply] using (h (f.symm a) (f.symm b)).symm

theorem has_pair (M : PerfectPairing I) (hI : I.Nonempty) : M.pairs.Nonempty := by
  obtain ⟨a,ha⟩ := hI
  rw [← M.cover] at ha
  obtain ⟨p,hp,_⟩ := Finset.mem_biUnion.mp ha
  exact ⟨p,hp⟩

theorem Maps.not_same_target {f : V ≃ W} {M : PerfectPairing I} {N : PerfectPairing J}
    {P : PerfectPairing K} (hMN : Disjoint M.pairs N.pairs) (hM : M.pairs.Nonempty)
    (h₁ : Maps f M P) (h₂ : Maps f N P) : False := by
  obtain ⟨p,hp⟩ := hM
  obtain ⟨a,b,_,hpEq⟩ := Finset.card_eq_two.mp (M.pair_card p hp)
  subst p
  have hab := (M.pair_mem_iff_graph a b).mp hp
  have hN := (N.pair_mem_iff_graph a b).mpr ((h₂ a b).mpr ((h₁ a b).mp hab))
  exact Finset.disjoint_left.mp hMN hp hN

def code [Fintype V] (M : PerfectPairing I) : Finset (Finset V) :=
  Finset.univ.powersetCard 2 \ M.pairs

theorem Maps.of_code_image [Fintype V] [Fintype W]
    {f : V ≃ W} {M : PerfectPairing I} {N : PerfectPairing K}
    (h : M.code.image (fun p => p.image f)=N.code) : Maps f M N := by
  classical
  intro a b
  by_cases hab : a=b
  · subst b
    exact iff_of_false (M.graph.loopless.irrefl a) (N.graph.loopless.irrefl (f a))
  have hfab : f a≠f b := fun heq => hab (f.injective heq)
  have hmem : {a,b}∈M.code ↔ ({a,b} : Finset V).image f∈N.code := by
    rw [← h]
    constructor
    · exact fun hp => Finset.mem_image.mpr ⟨{a,b},hp,rfl⟩
    · intro hp
      obtain ⟨p,hp,heq⟩ := Finset.mem_image.mp hp
      have heq' : p={a,b} := Finset.image_injective f.injective heq
      simpa only [heq'] using hp
  simp only [code,Finset.mem_sdiff,Finset.mem_powersetCard,Finset.subset_univ,
    Finset.card_pair hab,Finset.image_insert,Finset.image_singleton,Finset.card_pair hfab,
    and_self,true_and] at hmem
  have hpair : {a,b}∈M.pairs ↔ {f a,f b}∈N.pairs := by tauto
  exact (M.pair_mem_iff_graph _ _).symm.trans (hpair.trans (N.pair_mem_iff_graph _ _))

end TuranUniversality.Weighted.PerfectPairing

namespace TuranUniversality.StructuralThree.AlternatingFourCycleCompletion

open Weighted
universe u v
variable {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W]
variable {I J : Finset V} {K L : Finset W}

theorem AlternatingFourCycle.symm {M : PerfectPairing I} {N : PerfectPairing J}
    (h : AlternatingFourCycle M N) : AlternatingFourCycle N M := by
  obtain ⟨u,v,w,z,huv,hwz,hdis,hp,hq,hp',hq'⟩ := h
  have huw : u≠w := by
    intro heq
    exact Finset.disjoint_left.mp hdis (show u ∈ ({u,v} : Finset V) by simp) (by simp [heq])
  have hvz : v≠z := by
    intro heq
    exact Finset.disjoint_left.mp hdis (show v ∈ ({u,v} : Finset V) by simp) (by simp [heq])
  have hpq : ({u,w} : Finset V)≠{v,z} := by
    intro heq
    have hu : u ∈ ({v,z} : Finset V) := by rw [← heq]; simp
    rcases (show u=v ∨ u=z by simpa only [Finset.mem_insert,Finset.mem_singleton] using hu) with h | h
    · exact huv h
    · exact Finset.disjoint_left.mp hdis (show u ∈ ({u,v} : Finset V) by simp) (by simp [h])
  exact ⟨u,w,v,z,huw,hvz,N.disjoint hp' hq' hpq,hp',hq',hp,hq⟩

theorem AlternatingFourCycle.map {M : PerfectPairing I} {N : PerfectPairing J}
    {P : PerfectPairing K} {Q : PerfectPairing L} (f : V ≃ W)
    (hM : PerfectPairing.Maps f M P) (hN : PerfectPairing.Maps f N Q)
    (h : AlternatingFourCycle M N) : AlternatingFourCycle P Q := by
  obtain ⟨u,v,w,z,huv,hwz,hdis,hp,hq,hp',hq'⟩ := h
  have hpair {a b : V} (R : PerfectPairing I) (S : PerfectPairing K)
      (hR : PerfectPairing.Maps f R S) (h : {a,b}∈R.pairs) : {f a,f b}∈S.pairs :=
    (S.pair_mem_iff_graph _ _).mpr ((hR a b).mp ((R.pair_mem_iff_graph _ _).mp h))
  have hpairN {a b : V} (h : {a,b}∈N.pairs) : {f a,f b}∈Q.pairs :=
    (Q.pair_mem_iff_graph _ _).mpr ((hN a b).mp ((N.pair_mem_iff_graph _ _).mp h))
  refine ⟨f u,f v,f w,f z,fun h => huv (f.injective h),fun h => hwz (f.injective h),?_,
    hpair M P hM hp,hpair M P hM hq,hpairN hp',hpairN hq'⟩
  simpa only [Finset.image_insert,Finset.image_singleton] using (Finset.disjoint_image f.injective).mpr hdis

theorem alternatingFourCycle_iff {M : PerfectPairing I} {N : PerfectPairing J}
    {P : PerfectPairing K} {Q : PerfectPairing L} (f : V ≃ W)
    (hM : PerfectPairing.Maps f M P) (hN : PerfectPairing.Maps f N Q) :
    AlternatingFourCycle M N ↔ AlternatingFourCycle P Q :=
  ⟨AlternatingFourCycle.map f hM hN,AlternatingFourCycle.map f.symm hM.symm hN.symm⟩

end TuranUniversality.StructuralThree.AlternatingFourCycleCompletion
