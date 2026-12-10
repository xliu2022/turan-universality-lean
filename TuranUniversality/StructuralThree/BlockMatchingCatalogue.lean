module

public import TuranUniversality.StructuralThree.DisjointCycleBlocks

@[expose] public section

/-! # Actual matching code systems in arbitrarily sized root blocks -/

namespace TuranUniversality.StructuralThree.BlockMatchingCatalogue

open Weighted AlternatingFourCycleCompletion AlternatingCycleHamiltonian MarkedCyclePairings
open MarkedMatchingCatalogue SigmaPairingCycles

structure Blocks (k r : ℕ) (n : Fin k → ℕ) [∀ b, NeZero (n b)] where
  large : ∀ b, 8+2*b.val<n b
  block : ∀ b, Catalogue (n b) b.val r (by have h := large b; omega)

namespace Blocks

variable {k r : ℕ} {n : Fin k → ℕ} [∀ b, NeZero (n b)] (C : Blocks k r n)

def matching (i : Fin (r+3)) :
    PerfectPairing (Finset.univ : Finset (DisjointCycleBlocks.BlockRoots n)) :=
  PerfectPairing.sigma (fun b => (C.block b).matching i)

def codes : CodeSystem (DisjointCycleBlocks.BlockRoots n) (Fin (r+3)) where
  missing := C.matching
  disjoint := by
    intro i j hij
    exact PerfectPairing.sigma_disjoint _ _ (fun b => (C.block b).disjoint i j hij)

theorem inside (i : Fin (r+3)) (p : Finset (DisjointCycleBlocks.BlockRoots n))
    (hp : p ∈ (C.matching i).pairs) {a b : DisjointCycleBlocks.BlockRoots n}
    (ha : a∈p) (hb : b∈p) : a.fst=b.fst :=
  PerfectPairing.sigma_pair_inside _ p hp ha hb

theorem first_eq : C.matching ⟨0,by omega⟩=PerfectPairing.sigma (fun b => first (n b)) := by
  apply congrArg PerfectPairing.sigma
  funext b
  exact (C.block b).first_eq

theorem second_eq : C.matching ⟨1,by omega⟩=PerfectPairing.sigma (fun b => second (n b)) := by
  apply congrArg PerfectPairing.sigma
  funext b
  exact (C.block b).second_eq

theorem graph_same (i : Fin (r+3)) (b : Fin k) (x y : Roots (n b)) :
    (C.matching i).graph.Adj (Sigma.mk b x) (Sigma.mk b y) ↔
      ((C.block b).matching i).graph.Adj x y :=
  PerfectPairing.sigma_graph_same (fun b => (C.block b).matching i) b x y

theorem first_no_square : ¬ AlternatingFourCycle (C.matching ⟨0,by omega⟩)
    (C.matching ⟨1,by omega⟩) := by
  intro h
  obtain ⟨b,hb⟩ := extract_square _ _ h
  exact (C.block b).first_no_square (by have := C.large b; omega) hb

theorem squares (hk : 0<k) (i j : Fin (r+3)) (hij : i<j) :
    (i.val=0 ∧ j.val=1) ∨ AlternatingFourCycle (C.matching i) (C.matching j) := by
  let b : Fin k := ⟨0,hk⟩
  rcases (C.block b).squares i j hij with h | h
  · exact Or.inl h
  · exact Or.inr (lift_square _ _ b h)

theorem first_pair_indices (hk : 0<k)
    (f : DisjointCycleBlocks.BlockRoots n ≃ DisjointCycleBlocks.BlockRoots n)
    (i j : Fin (r+3))
    (h₀ : PerfectPairing.Maps f (C.matching ⟨0,by omega⟩) (C.matching i))
    (h₁ : PerfectPairing.Maps f (C.matching ⟨1,by omega⟩) (C.matching j)) :
    (i.val=0 ∧ j.val=1) ∨ (i.val=1 ∧ j.val=0) := by
  have hij : i≠j := by
    intro h
    subst j
    exact PerfectPairing.Maps.not_same_target
      (C.codes.disjoint (⟨0,by omega⟩ : Fin (r+3)) (⟨1,by omega⟩ : Fin (r+3))
        (by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)))
      ((C.matching ⟨0,by omega⟩).has_pair ⟨⟨⟨0,hk⟩,Sum.inl 0⟩,Finset.mem_univ _⟩) h₀ h₁
  have hno : ¬ AlternatingFourCycle (C.matching i) (C.matching j) :=
    fun h => C.first_no_square ((alternatingFourCycle_iff f h₀ h₁).mpr h)
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact (C.squares hk i j hlt).resolve_right hno |> Or.inl
  · rcases C.squares hk j i hlt with h | h
    · exact Or.inr ⟨h.2,h.1⟩
    · exact False.elim (hno h.symm)

theorem cycle_map (hk : 0<k)
    (f : DisjointCycleBlocks.BlockRoots n ≃ DisjointCycleBlocks.BlockRoots n)
    (i j : Fin (r+3))
    (h₀ : PerfectPairing.Maps f (C.matching ⟨0,by omega⟩) (C.matching i))
    (h₁ : PerfectPairing.Maps f (C.matching ⟨1,by omega⟩) (C.matching j)) :
    ∀ a b, (DisjointCycleBlocks.cycle n).Adj a b ↔
      (DisjointCycleBlocks.cycle n).Adj (f a) (f b) := by
  rcases C.first_pair_indices hk f i j h₀ h₁ with h | h
  · have hi : i=⟨0,by omega⟩ := Fin.ext h.1
    have hj : j=⟨1,by omega⟩ := Fin.ext h.2
    rw [hi,C.first_eq] at h₀
    rw [hj,C.second_eq] at h₁
    exact fun a b => or_congr (h₀ a b) (h₁ a b)
  · have hi : i=⟨1,by omega⟩ := Fin.ext h.1
    have hj : j=⟨0,by omega⟩ := Fin.ext h.2
    rw [hi,C.first_eq,C.second_eq] at h₀
    rw [hj,C.first_eq,C.second_eq] at h₁
    exact fun a b => (or_congr (h₀ a b) (h₁ a b)).trans or_comm

def TwoStep (a b : DisjointCycleBlocks.BlockRoots n) : Prop :=
  a≠b ∧ ∃ c, (DisjointCycleBlocks.cycle n).Adj a c ∧ (DisjointCycleBlocks.cycle n).Adj c b

omit C in
theorem twoStep_same (b : Fin k) (x y : Roots (n b)) :
    TwoStep (n := n) (Sigma.mk b x) (Sigma.mk b y) ↔ (distanceTwo (n b)).Adj x y := by
  rw [CycleChordSemantics.distanceTwo_iff]
  constructor
  · rintro ⟨hne,⟨c,z⟩,h₁,h₂⟩
    have hbc : b=c := DisjointCycleBlocks.adj_label n h₁
    subst c
    exact ⟨fun h => hne (congrArg (Sigma.mk b) h),z,
      (DisjointCycleBlocks.adj_same n b x z).mp h₁,(DisjointCycleBlocks.adj_same n b z y).mp h₂⟩
  · rintro ⟨hne,z,h₁,h₂⟩
    exact ⟨fun h => hne (sigma_mk_injective (β := fun c => Roots (n c)) (i := b) h),⟨b,z⟩,
      (DisjointCycleBlocks.adj_same n b x z).mpr h₁,(DisjointCycleBlocks.adj_same n b z y).mpr h₂⟩

omit C in
theorem twoStep_map (f : DisjointCycleBlocks.BlockRoots n ≃ DisjointCycleBlocks.BlockRoots n)
    (hf : ∀ a b, (DisjointCycleBlocks.cycle n).Adj a b ↔
      (DisjointCycleBlocks.cycle n).Adj (f a) (f b))
    {a b : DisjointCycleBlocks.BlockRoots n} (h : TwoStep a b) : TwoStep (f a) (f b) := by
  obtain ⟨hne,c,h₁,h₂⟩ := h
  exact ⟨fun h => hne (f.injective h),f c,(hf _ _).mp h₁,(hf _ _).mp h₂⟩

theorem unmarked (i : Fin (r+3)) (hi : i.val≠2)
    {a b : DisjointCycleBlocks.BlockRoots n}
    (hab : (C.matching i).graph.Adj a b) (htwo : TwoStep a b) : False := by
  obtain ⟨c,x⟩ := a
  obtain ⟨d,y⟩ := b
  have hcd : c=d := PerfectPairing.sigma_graph_label _ hab
  subst d
  have hlocal := (C.graph_same i c x y).mp hab
  have hD := (twoStep_same c x y).mp htwo
  exact (C.block c).unmarked i hi {x,y}
    (((C.block c).matching i).pair_mem_iff_graph x y |>.mpr hlocal)
    x (by simp) y (by simp) hD

theorem third_index (hk : 0<k)
    (f : DisjointCycleBlocks.BlockRoots n ≃ DisjointCycleBlocks.BlockRoots n)
    (hf : ∀ a b, (DisjointCycleBlocks.cycle n).Adj a b ↔
      (DisjointCycleBlocks.cycle n).Adj (f a) (f b))
    (i : Fin (r+3))
    (hmap : PerfectPairing.Maps f (C.matching ⟨2,by omega⟩) (C.matching i)) : i.val=2 := by
  let b : Fin k := ⟨0,hk⟩
  let p : Finset (Roots (n b)) := {Sum.inl ⟨0,by have := C.large b; omega⟩,
    Sum.inl ⟨1,by have := C.large b; omega⟩}
  have hmark : p∈markerPairs (n b) b.val (by have := C.large b; omega) := by simp [p,markerPairs]
  have hp := (C.block b).contains_marks hmark
  obtain ⟨x,hx,y,hy,hD⟩ := ((C.block b).exactly_marks p hp).mpr hmark
  have hedge : ((C.block b).matching ⟨2,by omega⟩).graph.Adj x y := ⟨hD.ne,p,hp,hx,hy⟩
  have hglobal := (C.graph_same ⟨2,by omega⟩ b x y).mpr hedge
  by_contra hi
  exact C.unmarked i hi ((hmap _ _).mp hglobal)
    (twoStep_map f hf ((twoStep_same b x y).mpr hD))

theorem restrict_third
    (f : DisjointCycleBlocks.BlockRoots n ≃ DisjointCycleBlocks.BlockRoots n)
    (hf : ∀ a b, (DisjointCycleBlocks.cycle n).Adj a b ↔
      (DisjointCycleBlocks.cycle n).Adj (f a) (f b))
    (hmap : PerfectPairing.Maps f (C.matching ⟨2,by omega⟩) (C.matching ⟨2,by omega⟩))
    (b : Fin k) :
    PerfectPairing.Maps (DisjointCycleBlocks.restrict n f hf b)
      ((C.block b).matching ⟨2,by omega⟩)
      ((C.block (DisjointCycleBlocks.blockEquiv n f hf b)).matching ⟨2,by omega⟩) := by
  intro x y
  rw [← C.graph_same,← C.graph_same]
  rw [DisjointCycleBlocks.restrict_eq,DisjointCycleBlocks.restrict_eq]
  exact hmap _ _

end Blocks

theorem exists_blocks (k r : ℕ) (n : Fin k → ℕ) [∀ b, NeZero (n b)]
    (hlarge : ∀ b, 8+2*b.val<n b)
    (hsize : ∀ b, 16*(r+3)+64≤2*n b) : Nonempty (Blocks k r n) := by
  classical
  exact ⟨⟨hlarge,fun b => Classical.choice (exists_catalogue (n b) b.val r
    (by have := hlarge b; omega) (hsize b))⟩⟩

end TuranUniversality.StructuralThree.BlockMatchingCatalogue
