module

public import TuranUniversality.StructuralThree.PairingPermutation

@[expose] public section

/-! # Perfect pairings on a disjoint union of finite blocks -/

namespace TuranUniversality.Weighted.PerfectPairing

universe u v
variable {B : Type u} [Fintype B] [DecidableEq B]
variable {V : B → Type v} [∀ b, Fintype (V b)] [∀ b, DecidableEq (V b)]

def sigmaPair (b : B) (p : Finset (V b)) : Finset (Sigma V) := p.image (Sigma.mk b)

def sigma (M : ∀ b, PerfectPairing (Finset.univ : Finset (V b))) :
    PerfectPairing (Finset.univ : Finset (Sigma V)) where
  pairs := Finset.univ.biUnion (fun b => (M b).pairs.image (sigmaPair b))
  pair_card := by
    intro p hp
    obtain ⟨b,_,hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨p,hpLocal,rfl⟩ := Finset.mem_image.mp hp
    rw [sigmaPair,Finset.card_image_of_injective _ (sigma_mk_injective (i := b))]
    exact (M b).pair_card p hpLocal
  disjoint := by
    intro p hp q hq hpq
    obtain ⟨b,_,hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨c,_,hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨p,hpLocal,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q,hqLocal,rfl⟩ := Finset.mem_image.mp hq
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨x,hx,hxEq⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,hyEq⟩ := Finset.mem_image.mp hb
    have hbc : b=c := congrArg Sigma.fst (hxEq.trans hyEq.symm)
    subst c
    have hxy : x=y := sigma_mk_injective (hxEq.trans hyEq.symm)
    have hpq' : p≠q := fun h => hpq (congrArg (sigmaPair b) h)
    exact Finset.disjoint_left.mp ((M b).disjoint hpLocal hqLocal hpq') hx (hxy.symm ▸ hy)
  cover := by
    apply Finset.eq_univ_iff_forall.mpr
    intro a
    obtain ⟨b,x⟩ := a
    have hx : x ∈ (M b).pairs.biUnion id := by rw [(M b).cover]; exact Finset.mem_univ _
    obtain ⟨p,hp,hxp⟩ := Finset.mem_biUnion.mp hx
    refine Finset.mem_biUnion.mpr ⟨sigmaPair b p,?_,?_⟩
    · exact Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,Finset.mem_image.mpr ⟨p,hp,rfl⟩⟩
    · exact Finset.mem_image.mpr ⟨x,hxp,rfl⟩

theorem sigma_pair_inside (M : ∀ b, PerfectPairing (Finset.univ : Finset (V b)))
    (p : Finset (Sigma V)) (hp : p ∈ (sigma M).pairs)
    {a b : Sigma V} (ha : a∈p) (hb : b∈p) : a.fst=b.fst := by
  obtain ⟨c,_,hp⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hb
  rfl

theorem sigma_graph_label (M : ∀ b, PerfectPairing (Finset.univ : Finset (V b)))
    {a b : Sigma V} (h : (sigma M).graph.Adj a b) : a.fst=b.fst := by
  obtain ⟨_,p,hp,ha,hb⟩ := h
  exact sigma_pair_inside M p hp ha hb

theorem sigma_graph_same (M : ∀ b, PerfectPairing (Finset.univ : Finset (V b)))
    (b : B) (x y : V b) :
    (sigma M).graph.Adj (Sigma.mk b x) (Sigma.mk b y) ↔ (M b).graph.Adj x y := by
  rw [← pair_mem_iff_graph,← pair_mem_iff_graph]
  constructor
  · intro hp
    obtain ⟨c,_,hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨p,hp,hpeq⟩ := Finset.mem_image.mp hp
    have hx : Sigma.mk b x ∈ sigmaPair c p := by rw [hpeq]; simp
    obtain ⟨z,hz,hzEq⟩ := Finset.mem_image.mp hx
    have hcb : c=b := congrArg Sigma.fst hzEq
    subst c
    have hpEq : p={x,y} := Finset.image_injective (sigma_mk_injective (i := b))
      (by simpa only [sigmaPair,Finset.image_insert,Finset.image_singleton] using hpeq)
    simpa only [hpEq] using hp
  · intro hp
    refine Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,?_⟩
    exact Finset.mem_image.mpr ⟨{x,y},hp,by simp [sigmaPair]⟩

theorem sigma_disjoint (M N : ∀ b, PerfectPairing (Finset.univ : Finset (V b)))
    (h : ∀ b, Disjoint (M b).pairs (N b).pairs) : Disjoint (sigma M).pairs (sigma N).pairs := by
  apply ((sigma M).avoids_graph_iff_disjoint (sigma N)).mp
  intro p hp a ha b hb hedge
  have hN : (sigma N).graph.Adj a b := ⟨hedge.1,p,hp,ha,hb⟩
  obtain ⟨c,x⟩ := a
  obtain ⟨d,y⟩ := b
  have hcd : c=d := sigma_graph_label M hedge
  subst d
  have hxM := ((M c).pair_mem_iff_graph x y).mpr ((sigma_graph_same M c x y).mp hedge)
  have hxN := ((N c).pair_mem_iff_graph x y).mpr ((sigma_graph_same N c x y).mp hN)
  exact Finset.disjoint_left.mp (h c) hxM hxN

end TuranUniversality.Weighted.PerfectPairing
