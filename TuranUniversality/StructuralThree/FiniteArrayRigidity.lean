module

public import TuranUniversality.StructuralThree.FiniteLawConstruction
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! # Rigidity of an independently sampled finite array

On a Cartesian support, changing one vertex packet at a time preserves
every other type. Fixed positive weighted type totals therefore fix each
type separately. In a symmetric local pair array, changing a neighbor's
packet and its shared pair seed changes only one term of the conditional
row sum. Thus each entry depends only on its first endpoint; symmetry
removes that dependence as well. These statements apply to arbitrary real
entries, in particular to Boolean relation indicators.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.FiniteArrayRigidity

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe i x u k e
variable {I : Type i} [Fintype I] [DecidableEq I]
  {X : Type x} {U : Type u} {Kind : Type k} [DecidableEq Kind] {Relation : Type e}

def SupportedVertices (S : I → X → Prop) (x : I → X) : Prop := ∀ i,S i (x i)

def SupportedPairs (S : Finset I → U → Prop) (u : Finset I → U) : Prop := ∀ s,S s (u s)

def typeTotal (a : I → ℝ) (type : I → X → Kind) (x : I → X) (A : Kind) : ℝ :=
  ∑ i,if type i (x i) = A then a i else 0

def rowSum (R : Relation → I → I → X → X → U → ℝ)
    (x : I → X) (u : Finset I → U) (e : Relation) (i : I) : ℝ :=
  ∑ j ∈ Finset.univ.erase i,R e i j (x i) (x j) (u {i,j})

omit [Fintype I] in
theorem supportedVertices_update (S : I → X → Prop) (x : I → X)
    (hx : SupportedVertices S x) (i : I) (a : X) (ha : S i a) :
    SupportedVertices S (Function.update x i a) := by
  intro j
  by_cases h : j = i
  · subst j
    simpa only [Function.update_self] using ha
  · simpa only [Function.update_of_ne h] using hx j

omit [Fintype I] in
theorem supportedPairs_update (S : Finset I → U → Prop) (u : Finset I → U)
    (hu : SupportedPairs S u) (s : Finset I) (a : U) (ha : S s a) :
    SupportedPairs S (Function.update u s a) := by
  intro t
  by_cases h : t = s
  · subst t
    simpa only [Function.update_self] using ha
  · simpa only [Function.update_of_ne h] using hu t

omit [Fintype I] in
theorem coordinate_eq_of_sum_eq (s : Finset I) (i : I) (hi : i ∈ s)
    (f g : I → ℝ) (h : ∑ j ∈ s,f j = ∑ j ∈ s,g j)
    (hoff : ∀ j ∈ s,j ≠ i → f j = g j) : f i = g i := by
  have he : ∑ j ∈ s.erase i,f j = ∑ j ∈ s.erase i,g j :=
    Finset.sum_congr rfl fun j hj => hoff j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1
  have hf := Finset.sum_erase_add s f hi
  have hg := Finset.sum_erase_add s g hi
  linarith

theorem types_fixed (S : I → X → Prop) (x₀ : I → X) (hx₀ : SupportedVertices S x₀)
    (a : I → ℝ) (ha : ∀ i,0 < a i) (type : I → X → Kind) (y : Kind → ℝ)
    (htotal : ∀ x,SupportedVertices S x → ∀ A,typeTotal a type x A = y A)
    (i : I) (v : X) (hv : S i v) : type i v = type i (x₀ i) := by
  let x := Function.update x₀ i v
  have hx : SupportedVertices S x := supportedVertices_update S x₀ hx₀ i v hv
  have hs : typeTotal a type x (type i v) = typeTotal a type x₀ (type i v) :=
    (htotal x hx _).trans (htotal x₀ hx₀ _).symm
  have he := coordinate_eq_of_sum_eq Finset.univ i (Finset.mem_univ i)
    (fun j => if type j (x j) = type i v then a j else 0)
    (fun j => if type j (x₀ j) = type i v then a j else 0) hs
    (fun j _ hji => by simp only [x,Function.update_of_ne hji])
  by_contra hn
  have hrev : type i (x₀ i) ≠ type i v := Ne.symm hn
  simp only [x,Function.update_self,ite_true,ite_eq_right hrev] at he
  linarith [ha i]

omit [Fintype I] in
theorem pair_key_ne {i j k : I} (hki : k ≠ i) (hkj : k ≠ j) :
    ({i,k} : Finset I) ≠ {i,j} := by
  intro h
  have hk : k ∈ ({i,j} : Finset I) := h ▸ (by simp)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  exact hk.elim hki hkj

theorem entry_independent_other
    (S : I → X → Prop) (T : Finset I → U → Prop)
    (x₀ : I → X) (hx₀ : SupportedVertices S x₀)
    (u₀ : Finset I → U) (hu₀ : SupportedPairs T u₀)
    (R : Relation → I → I → X → X → U → ℝ) (d : Relation → I → X → ℝ)
    (hdegree : ∀ x u,SupportedVertices S x → SupportedPairs T u →
      ∀ e i,rowSum R x u e i = d e i (x i))
    (e : Relation) (i j : I) (hij : i ≠ j)
    (a b : X) (ha : S i a) (hb : S j b) (v : U) (hv : T {i,j} v) :
    R e i j a b v = R e i j a (x₀ j) (u₀ {i,j}) := by
  let x := Function.update x₀ i a
  let x' := Function.update x j b
  let u := Function.update u₀ ({i,j} : Finset I) v
  have hx : SupportedVertices S x := supportedVertices_update S x₀ hx₀ i a ha
  have hx' : SupportedVertices S x' := supportedVertices_update S x hx j b hb
  have hu : SupportedPairs T u := supportedPairs_update T u₀ hu₀ {i,j} v hv
  have hs : rowSum R x' u e i = rowSum R x u₀ e i := by
    rw [hdegree x' u hx' hu,hdegree x u₀ hx hu₀]
    simp only [x',Function.update_of_ne hij]
  have he := coordinate_eq_of_sum_eq (Finset.univ.erase i) j (by simp [hij.symm])
    (fun k => R e i k (x' i) (x' k) (u {i,k}))
    (fun k => R e i k (x i) (x k) (u₀ {i,k})) hs ?_
  · simpa only [x',x,u,Function.update_self,Function.update_of_ne hij,
      Function.update_of_ne hij.symm] using he
  · intro k hk hkj
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    have hkey := pair_key_ne hki hkj
    simp only [x',u,Function.update_of_ne hij,Function.update_of_ne hkj,
      Function.update_of_ne hkey]

theorem entries_fixed
    (S : I → X → Prop) (T : Finset I → U → Prop)
    (x₀ : I → X) (hx₀ : SupportedVertices S x₀)
    (u₀ : Finset I → U) (hu₀ : SupportedPairs T u₀)
    (R : Relation → I → I → X → X → U → ℝ) (d : Relation → I → X → ℝ)
    (hsymm : ∀ e i j a b v,R e i j a b v = R e j i b a v)
    (hdegree : ∀ x u,SupportedVertices S x → SupportedPairs T u →
      ∀ e i,rowSum R x u e i = d e i (x i))
    (x : I → X) (hx : SupportedVertices S x) (u : Finset I → U) (hu : SupportedPairs T u)
    (e : Relation) (i j : I) (hij : i ≠ j) :
    R e i j (x i) (x j) (u {i,j}) = R e i j (x₀ i) (x₀ j) (u₀ {i,j}) := by
  have hi := entry_independent_other S T x₀ hx₀ u₀ hu₀ R d hdegree e i j hij
    (x i) (x j) (hx i) (hx j) (u {i,j}) (hu _)
  have hj := entry_independent_other S T x₀ hx₀ u₀ hu₀ R d hdegree e j i hij.symm
    (x₀ j) (x i) (hx₀ j) (hx i) (u₀ {j,i}) (hu₀ _)
  calc
    _ = R e i j (x i) (x₀ j) (u₀ {i,j}) := hi
    _ = R e j i (x₀ j) (x i) (u₀ {j,i}) := by rw [hsymm,Finset.pair_comm i j]
    _ = R e j i (x₀ j) (x₀ i) (u₀ {j,i}) := hj
    _ = _ := by rw [hsymm,Finset.pair_comm j i]

/-- The exact finite array theorem uses only rectangular support,
positive position masses, local pair dependence, and fixed row degrees. -/
theorem rigidity
    (S : I → X → Prop) (T : Finset I → U → Prop)
    (x₀ : I → X) (hx₀ : SupportedVertices S x₀)
    (u₀ : Finset I → U) (hu₀ : SupportedPairs T u₀)
    (a : I → ℝ) (ha : ∀ i,0 < a i) (type : I → X → Kind) (y : Kind → ℝ)
    (R : Relation → I → I → X → X → U → ℝ) (degree : Relation → Kind → ℝ)
    (hsymm : ∀ e i j b c v,R e i j b c v = R e j i c b v)
    (htotal : ∀ x,SupportedVertices S x → ∀ A,typeTotal a type x A = y A)
    (hdegree : ∀ x u,SupportedVertices S x → SupportedPairs T u →
      ∀ e i,rowSum R x u e i = degree e (type i (x i))) :
    ∀ x u,SupportedVertices S x → SupportedPairs T u →
      (∀ i,type i (x i) = type i (x₀ i)) ∧
      (∀ e i j,i ≠ j → R e i j (x i) (x j) (u {i,j}) = R e i j (x₀ i) (x₀ j) (u₀ {i,j})) := by
  intro x u hx hu
  exact ⟨fun i => types_fixed S x₀ hx₀ a ha type y htotal i (x i) (hx i),
    entries_fixed S T x₀ hx₀ u₀ hu₀ R (fun e i v => degree e (type i v)) hsymm hdegree x hx u hu⟩

end TuranUniversality.StructuralThree.FiniteArrayRigidity
