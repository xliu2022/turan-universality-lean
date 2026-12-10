module

public import TuranUniversality.StructuralThree.ActualRootedLinks
public import TuranUniversality.StructuralThree.RootedGraphSplit

@[expose] public section

/-! # The actual weighted root shadow is the data quadratic form

The matrix entries are sums of the fixed root weights over actual
one-root edges.  They have zero diagonal and are symmetric.  At positive
root weights their zero entries are exactly the uncovered shadow pairs.
The four actual edge shapes give the exact constant, linear, quadratic,
and inner parts of the original hypergraph polynomial.
-/

namespace TuranUniversality.StructuralThree.ActualShadowKernel

open scoped BigOperators
open Weighted

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section PairSums

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem pair_eq_iff {a b c d : V} (hcd : c ≠ d) :
    ({a,b} : Finset V) = {c,d} ↔ (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  constructor
  · intro h
    have ha : a=c ∨ a=d := by
      have hm : a ∈ ({c,d} : Finset V) := h ▸ (by simp)
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    have hb : b=c ∨ b=d := by
      have hm : b ∈ ({c,d} : Finset V) := h ▸ (by simp)
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · have hd : d ∈ ({a,b} : Finset V) := h.symm ▸ (by simp)
      simp [ha,hb,hcd.symm] at hd
    · exact Or.inl ⟨ha,hb⟩
    · exact Or.inr ⟨ha,hb⟩
    · have hc : c ∈ ({a,b} : Finset V) := h.symm ▸ (by simp)
      simp [ha,hb,hcd] at hc
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · exact Finset.pair_comm _ _

theorem ordered_pair_sum (s : Finset V) (hs : s.card = 2) (x : V → ℝ) :
    (∑ a, ∑ b, if ({a,b} : Finset V) = s then x a*x b else 0) = 2 * ∏ a ∈ s, x a := by
  obtain ⟨c,d,hcd,rfl⟩ := Finset.card_eq_two.mp hs
  have hi (a b : V) : (if ({a,b} : Finset V) = {c,d} then x a*x b else 0) =
      (if a=c ∧ b=d then x a*x b else 0) + (if a=d ∧ b=c then x a*x b else 0) := by
    simp only [pair_eq_iff hcd]
    by_cases hac : a=c <;> by_cases had : a=d <;>
      by_cases hbc : b=c <;> by_cases hbd : b=d <;> simp_all
  simp_rw [hi, Finset.sum_add_distrib]
  simp [ite_and, hcd]
  ring

theorem twice_pair_polynomial (L : Finset (Finset V))
    (hL : ∀ s ∈ L, s.card = 2) (x : V → ℝ) :
    2 * (∑ s ∈ L, ∏ a ∈ s, x a) =
      ∑ a, ∑ b, if ({a,b} : Finset V) ∈ L then x a*x b else 0 := by
  have hi (a b : V) : (if ({a,b} : Finset V) ∈ L then x a*x b else 0) =
      ∑ s ∈ L, if ({a,b} : Finset V) = s then x a*x b else 0 := by simp
  symm
  calc
    _ = ∑ a, ∑ b, ∑ s ∈ L, if ({a,b} : Finset V) = s then x a*x b else 0 := by simp_rw [hi]
    _ = ∑ a, ∑ s ∈ L, ∑ b, if ({a,b} : Finset V) = s then x a*x b else 0 := by
      exact Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ s ∈ L, ∑ a, ∑ b, if ({a,b} : Finset V) = s then x a*x b else 0 := Finset.sum_comm
    _ = ∑ s ∈ L, 2 * ∏ a ∈ s, x a :=
      Finset.sum_congr rfl (fun s hs => ordered_pair_sum s (hL s hs) x)
    _ = _ := (Finset.mul_sum _ _ _).symm

end PairSums

universe u v
variable {Roots : Type u} {Data : Type v}
  [Fintype Roots] [DecidableEq Roots] [Fintype Data] [DecidableEq Data]

def kernel (H : RGraph (Roots ⊕ Data) 3) (z : Roots → ℝ) (a b : Data) : ℝ :=
  ∑ r, if {Sum.inl r, Sum.inr a, Sum.inr b} ∈ H.edges then z r else 0

omit [Fintype Data] in
theorem kernel_symm (H : RGraph (Roots ⊕ Data) 3) (z : Roots → ℝ) (a b : Data) :
    kernel H z a b = kernel H z b a := by
  unfold kernel
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.pair_comm (Sum.inr a) (Sum.inr b)]

omit [Fintype Data] in
@[simp] theorem kernel_diag (H : RGraph (Roots ⊕ Data) 3) (z : Roots → ℝ) (a : Data) :
    kernel H z a a = 0 := by
  have hn : ∀ r : Roots, {Sum.inl r, Sum.inr a, Sum.inr a} ∉ H.edges :=
    fun r hr => RootShadow.adjacent_irrefl H a ⟨r,hr⟩
  unfold kernel
  exact Finset.sum_eq_zero (fun r _ => ite_eq_right (hn r))

omit [Fintype Data] in
theorem kernel_nonneg (H : RGraph (Roots ⊕ Data) 3) (z : Roots → ℝ) (hz : ∀ r, 0 ≤ z r)
    (a b : Data) : 0 ≤ kernel H z a b :=
  Finset.sum_nonneg (fun r _ => by split_ifs <;> simp_all)

omit [Fintype Data] in
theorem kernel_zero_iff (H : RGraph (Roots ⊕ Data) 3) (z : Roots → ℝ) (hz : ∀ r, 0 < z r)
    (a b : Data) : kernel H z a b = 0 ↔ ¬ RootShadow.Adjacent H a b := by
  constructor
  · intro he hshadow
    obtain ⟨r,hr⟩ := hshadow
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg (fun r (_ : r ∈ (Finset.univ : Finset Roots)) =>
      show 0 ≤ if {Sum.inl r, Sum.inr a, Sum.inr b} ∈ H.edges then z r else 0 by
        split_ifs <;> first | exact (hz r).le | rfl)).mp he r (Finset.mem_univ _)
    simp only [hr, ite_true] at hsum
    exact (ne_of_gt (hz r)) hsum
  · intro hn
    unfold kernel
    apply Finset.sum_eq_zero
    intro r _
    have hr : {Sum.inl r, Sum.inr a, Sum.inr b} ∉ H.edges := fun hr => hn ⟨r,hr⟩
    simp [hr]

def linear (H : RGraph (Roots ⊕ Data) 3) (z : Roots → ℝ) (a : Data) : ℝ :=
  ∑ s ∈ (RootedModel.ofRGraph H).rootLink a, ∏ r ∈ s, z r

def constant (H : RGraph (Roots ⊕ Data) 3) (z : Roots → ℝ) : ℝ :=
  ∑ s ∈ (RootedModel.ofRGraph H).rootTriples, ∏ r ∈ s, z r

def innerPolynomial (H : RGraph (Roots ⊕ Data) 3) (x : Data → ℝ) : ℝ :=
  ∑ s ∈ (RootedModel.ofRGraph H).dataTriples, ∏ a ∈ s, x a

noncomputable def quadratic (K : Data → Data → ℝ) (x : Data → ℝ) : ℝ :=
  (∑ a, ∑ b, K a b * x a * x b) / 2

theorem one_root_quadratic (H : RGraph (Roots ⊕ Data) 3) (z : Roots → ℝ) (x : Data → ℝ) :
    (∑ r, z r * ∑ s ∈ (RootedModel.ofRGraph H).dataLink r, ∏ a ∈ s, x a) =
      quadratic (kernel H z) x := by
  have hdouble :
      2 * (∑ r, z r * ∑ s ∈ (RootedModel.ofRGraph H).dataLink r, ∏ a ∈ s, x a) =
        ∑ a, ∑ b, kernel H z a b*x a*x b := by
    calc
      _ = ∑ r, z r * (2 * ∑ s ∈ (RootedModel.ofRGraph H).dataLink r, ∏ a ∈ s, x a) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        ring
      _ = ∑ r, ∑ a, ∑ b, if {Sum.inl r, Sum.inr a, Sum.inr b} ∈ H.edges
          then z r*x a*x b else 0 := by
        apply Finset.sum_congr rfl
        intro r _
        rw [twice_pair_polynomial _ ((RootedModel.ofRGraph H).dataLink_uniform r) x]
        simp_rw [Finset.mul_sum, ActualRootedLinks.dataPair_mem, mul_ite, mul_zero]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        split_ifs <;> ring
      _ = ∑ a, ∑ r, ∑ b, if {Sum.inl r, Sum.inr a, Sum.inr b} ∈ H.edges
          then z r*x a*x b else 0 := Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ r, if {Sum.inl r, Sum.inr a, Sum.inr b} ∈ H.edges
          then z r*x a*x b else 0 := Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = _ := by simp only [kernel, Finset.sum_mul, ite_mul, zero_mul]
  unfold quadratic
  linarith

/-- The original simple three-graph polynomial, with no saturation or
coverage premise, is exactly the stated actual quadratic form plus its
inner-only cubic part. -/
theorem edgePolynomial_eq (H : RGraph (Roots ⊕ Data) 3) (z : Roots → ℝ) (x : Data → ℝ) :
    H.edgePolynomial (Sum.elim z x) = constant H z + (∑ a, linear H z a*x a) +
      quadratic (kernel H z) x + innerPolynomial H x := by
  have h := (RootedModel.ofRGraph H).edgePolynomial_links z x
  rw [RootedModel.toRGraph_ofRGraph, one_root_quadratic] at h
  simpa only [constant, linear, innerPolynomial, mul_comm] using h

end TuranUniversality.StructuralThree.ActualShadowKernel
