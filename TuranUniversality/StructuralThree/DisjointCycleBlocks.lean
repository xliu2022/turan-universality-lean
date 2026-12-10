module

public import TuranUniversality.StructuralThree.SigmaPairingCycles
public import TuranUniversality.StructuralThree.MarkedCatalogueRigidity

@[expose] public section

/-! # Root permutations act on the genuine cycle blocks

The block permutation and its restrictions are derived from cyclic
adjacency. No hypothesis that a root permutation preserves blocks is
assumed.
-/

namespace TuranUniversality.StructuralThree.DisjointCycleBlocks

open Weighted Construction AlternatingCycleHamiltonian AlternatingCycleCoordinates
open MarkedMatchingCatalogue
universe u
variable {B : Type u} [Fintype B] [DecidableEq B]

abbrev BlockRoots (n : B → ℕ) := (b : B) × Roots (n b)

def cycle (n : B → ℕ) [∀ b, NeZero (n b)] : SimpleGraph (BlockRoots n) :=
  (PerfectPairing.sigma (fun b => first (n b))).graph ⊔
    (PerfectPairing.sigma (fun b => second (n b))).graph

theorem adj_same (n : B → ℕ) [∀ b, NeZero (n b)] (b : B) (x y : Roots (n b)) :
    (cycle n).Adj (Sigma.mk b x) (Sigma.mk b y) ↔ (cycleUnion (n b)).Adj x y := by
  exact or_congr (PerfectPairing.sigma_graph_same (fun b => first (n b)) b x y)
    (PerfectPairing.sigma_graph_same (fun b => second (n b)) b x y)

theorem adj_label (n : B → ℕ) [∀ b, NeZero (n b)] {a b : BlockRoots n}
    (h : (cycle n).Adj a b) : a.fst=b.fst := by
  rcases h with h | h
  · exact PerfectPairing.sigma_graph_label _ h
  · exact PerfectPairing.sigma_graph_label _ h

omit [Fintype B] [DecidableEq B] in
theorem constant_of_cyclic_step (q : ℕ) [NeZero q] (label : Fin q → B)
    (hstep : ∀ a, label (a+1)=label a) : ∀ a, label a=label 0 := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  intro a
  induction a using Fin.induction with
  | zero => rfl
  | succ a ih =>
    rw [← Fin.coeSucc_eq_succ]
    exact (hstep a.castSucc).trans ih

theorem label_constant (n : B → ℕ) [∀ b, NeZero (n b)]
    (f : BlockRoots n → BlockRoots n)
    (hf : ∀ a b, (cycle n).Adj a b → (cycle n).Adj (f a) (f b))
    (b : B) (x y : Roots (n b)) : (f ⟨b,x⟩).fst=(f ⟨b,y⟩).fst := by
  let label : Fin (2*n b) → B := fun a => (f ⟨b,vertex a⟩).fst
  have hstep : ∀ a, label (a+1)=label a := by
    intro a
    exact (adj_label n (hf _ _ ((adj_same n b _ _).mpr (next_adj (n b) a)))).symm
  have hc := constant_of_cyclic_step (2*n b) label hstep
  obtain ⟨a,rfl⟩ := (vertex_bijective (n b)).surjective x
  obtain ⟨c,rfl⟩ := (vertex_bijective (n b)).surjective y
  exact (hc a).trans (hc c).symm

def blockMap (n : B → ℕ) [∀ b, NeZero (n b)] (f : BlockRoots n → BlockRoots n) : B → B :=
  fun b => (f ⟨b,Sum.inl 0⟩).fst

theorem label_map (n : B → ℕ) [∀ b, NeZero (n b)]
    (f : BlockRoots n → BlockRoots n)
    (hf : ∀ a b, (cycle n).Adj a b → (cycle n).Adj (f a) (f b))
    (a : BlockRoots n) : (f a).fst=blockMap n f a.fst :=
  label_constant n f hf a.fst a.snd (Sum.inl 0)

theorem inverse_map (n : B → ℕ) [∀ b, NeZero (n b)]
    (f : BlockRoots n ≃ BlockRoots n)
    (hf : ∀ a b, (cycle n).Adj a b ↔ (cycle n).Adj (f a) (f b)) :
    ∀ a b, (cycle n).Adj a b → (cycle n).Adj (f.symm a) (f.symm b) := by
  intro a b h
  apply (hf (f.symm a) (f.symm b)).mpr
  simpa only [f.apply_symm_apply] using h

def blockEquiv (n : B → ℕ) [∀ b, NeZero (n b)]
    (f : BlockRoots n ≃ BlockRoots n)
    (hf : ∀ a b, (cycle n).Adj a b ↔ (cycle n).Adj (f a) (f b)) : B ≃ B where
  toFun := blockMap n f
  invFun := blockMap n f.symm
  left_inv := by
    intro b
    have h := label_map n f.symm (inverse_map n f hf) (f ⟨b,Sum.inl 0⟩)
    calc
      blockMap n f.symm (blockMap n f b)=(f.symm (f ⟨b,Sum.inl 0⟩)).fst := h.symm
      _=b := by rw [f.symm_apply_apply]
  right_inv := by
    intro b
    have h := label_map n f (fun a b => (hf a b).mp) (f.symm ⟨b,Sum.inl 0⟩)
    calc
      blockMap n f (blockMap n f.symm b)=(f (f.symm ⟨b,Sum.inl 0⟩)).fst := h.symm
      _=b := by rw [f.apply_symm_apply]

omit [Fintype B] [DecidableEq B] in
theorem sigma_cast_eq {V : B → Type*} (a : Sigma V) {b : B} (h : a.fst=b) :
    Sigma.mk b (h ▸ a.snd)=a := by
  obtain ⟨a,x⟩ := a
  cases h
  rfl

def blockFunction (n : B → ℕ) [∀ b, NeZero (n b)]
    (f : BlockRoots n ≃ BlockRoots n)
    (hf : ∀ a b, (cycle n).Adj a b ↔ (cycle n).Adj (f a) (f b))
    (b : B) (x : Roots (n b)) : Roots (n (blockEquiv n f hf b)) := by
  have h : (f ⟨b,x⟩).fst=blockEquiv n f hf b :=
    label_map n f (fun a b => (hf a b).mp) ⟨b,x⟩
  exact h ▸ (f ⟨b,x⟩).snd

theorem blockFunction_eq (n : B → ℕ) [∀ b, NeZero (n b)]
    (f : BlockRoots n ≃ BlockRoots n)
    (hf : ∀ a b, (cycle n).Adj a b ↔ (cycle n).Adj (f a) (f b))
    (b : B) (x : Roots (n b)) :
    Sigma.mk (blockEquiv n f hf b) (blockFunction n f hf b x)=f ⟨b,x⟩ :=
  sigma_cast_eq (f ⟨b,x⟩) (show (f ⟨b,x⟩).fst=blockEquiv n f hf b from
    label_map n f (fun a b => (hf a b).mp) ⟨b,x⟩)

theorem blockFunction_bijective (n : B → ℕ) [∀ b, NeZero (n b)]
    (f : BlockRoots n ≃ BlockRoots n)
    (hf : ∀ a b, (cycle n).Adj a b ↔ (cycle n).Adj (f a) (f b))
    (b : B) : Function.Bijective (blockFunction n f hf b) := by
  constructor
  · intro x y h
    have hxy := congrArg (Sigma.mk (β := fun c => Roots (n c)) (blockEquiv n f hf b)) h
    rw [blockFunction_eq,blockFunction_eq] at hxy
    exact sigma_mk_injective (β := fun c => Roots (n c)) (i := b) (f.injective hxy)
  · intro y
    let a := f.symm ⟨blockEquiv n f hf b,y⟩
    have ha : a.fst=b := by
      apply (blockEquiv n f hf).injective
      have h := label_map n f (fun a b => (hf a b).mp) a
      exact h.symm.trans (by dsimp [a]; rw [f.apply_symm_apply])
    refine ⟨ha ▸ a.snd,?_⟩
    apply sigma_mk_injective (β := fun c => Roots (n c)) (i := blockEquiv n f hf b)
    rw [blockFunction_eq,sigma_cast_eq a ha]
    exact f.apply_symm_apply _

noncomputable def restrict (n : B → ℕ) [∀ b, NeZero (n b)]
    (f : BlockRoots n ≃ BlockRoots n)
    (hf : ∀ a b, (cycle n).Adj a b ↔ (cycle n).Adj (f a) (f b))
    (b : B) : Roots (n b) ≃ Roots (n (blockEquiv n f hf b)) :=
  Equiv.ofBijective (blockFunction n f hf b) (blockFunction_bijective n f hf b)

theorem restrict_eq (n : B → ℕ) [∀ b, NeZero (n b)]
    (f : BlockRoots n ≃ BlockRoots n)
    (hf : ∀ a b, (cycle n).Adj a b ↔ (cycle n).Adj (f a) (f b))
    (b : B) (x : Roots (n b)) :
    Sigma.mk (blockEquiv n f hf b) (restrict n f hf b x)=f ⟨b,x⟩ :=
  blockFunction_eq n f hf b x

theorem restrict_size (n : B → ℕ) [∀ b, NeZero (n b)]
    (f : BlockRoots n ≃ BlockRoots n)
    (hf : ∀ a b, (cycle n).Adj a b ↔ (cycle n).Adj (f a) (f b))
    (b : B) : n b=n (blockEquiv n f hf b) := by
  have h := Fintype.card_congr (restrict n f hf b)
  simp only [Roots,Fintype.card_sum,Fintype.card_fin] at h
  omega

theorem restrict_cycle (n : B → ℕ) [∀ b, NeZero (n b)]
    (f : BlockRoots n ≃ BlockRoots n)
    (hf : ∀ a b, (cycle n).Adj a b ↔ (cycle n).Adj (f a) (f b))
    (b : B) (x y : Roots (n b)) (h : (cycleUnion (n b)).Adj x y) :
    (cycleUnion (n (blockEquiv n f hf b))).Adj (restrict n f hf b x) (restrict n f hf b y) := by
  apply (adj_same n _ _ _).mp
  rw [restrict_eq,restrict_eq]
  exact (hf _ _).mp ((adj_same n b x y).mpr h)

end TuranUniversality.StructuralThree.DisjointCycleBlocks
