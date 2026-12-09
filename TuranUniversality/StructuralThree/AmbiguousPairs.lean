module

public import TuranUniversality.Weighted.Symmetric
public import Mathlib.Data.Finset.Sum

/-! # Actual pair links involving ambiguous vertices

The carrier is the disjoint sum of the declared and ambiguous vertex types.
Mixed pairs are all distinct pairs except pairs entirely in the declared
summand.  Thus they are precisely the declared--ambiguous pairs and distinct
ambiguous--ambiguous pairs.  Their exact weight retains the atomic diagonal.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.AmbiguousPairs

open scoped BigOperators
open Weighted

universe u v

variable {Declared : Type u} {Amb : Type v}
  [DecidableEq Declared] [Fintype Declared] [DecidableEq Amb] [Fintype Amb]

def liftDeclared (L : Finset (Finset Declared)) : Finset (Finset (Declared ⊕ Amb)) :=
  L.image fun p => p.map Function.Embedding.inl

def mixedPairs (Declared : Type u) (Amb : Type v)
    [DecidableEq Declared] [Fintype Declared] [DecidableEq Amb] [Fintype Amb] :
    Finset (Finset (Declared ⊕ Amb)) :=
  Finset.univ.powersetCard 2 \ liftDeclared ((Finset.univ : Finset Declared).powersetCard 2)

def link (L : Finset (Finset Declared)) : Finset (Finset (Declared ⊕ Amb)) :=
  liftDeclared L ∪ mixedPairs Declared Amb

omit [Fintype Declared] [Fintype Amb] in
theorem liftDeclared_uniform (L : Finset (Finset Declared))
    (hL : ∀ p ∈ L, p.card = 2) (p : Finset (Declared ⊕ Amb))
    (hp : p ∈ liftDeclared L) : p.card = 2 := by
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
  simpa using hL e he

omit [Fintype Amb] in
theorem mem_lift_all_iff (p : Finset (Declared ⊕ Amb)) :
    p ∈ liftDeclared ((Finset.univ : Finset Declared).powersetCard 2) ↔
      p.card = 2 ∧ p.toRight = ∅ := by
  constructor
  · intro hp
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    refine ⟨by simpa using (Finset.mem_powersetCard.mp he).2, ?_⟩
    rw [← Finset.disjSum_empty, Finset.toRight_disjSum]
  · rintro ⟨hcard, hright⟩
    refine Finset.mem_image.mpr ⟨p.toLeft, ?_, ?_⟩
    · apply Finset.mem_powersetCard.mpr
      have h := Finset.card_toLeft_add_card_toRight (u := p)
      rw [hright, Finset.card_empty, add_zero, hcard] at h
      exact ⟨Finset.subset_univ _, h⟩
    · have h := Finset.toLeft_disjSum_toRight (u := p)
      rwa [hright, Finset.disjSum_empty] at h

/-- An actual mixed pair is a two-element set containing an ambiguous vertex. -/
theorem mem_mixedPairs_iff (p : Finset (Declared ⊕ Amb)) :
    p ∈ mixedPairs Declared Amb ↔ p.card = 2 ∧ p.toRight.Nonempty := by
  rw [mixedPairs, Finset.mem_sdiff, mem_lift_all_iff]
  simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨hcard, hnot⟩
    exact ⟨hcard, Finset.nonempty_iff_ne_empty.mpr fun h => hnot ⟨hcard, h⟩⟩
  · rintro ⟨hcard, hne⟩
    exact ⟨hcard, fun h => hne.ne_empty h.2⟩

theorem mixedPairs_uniform (p : Finset (Declared ⊕ Amb))
    (hp : p ∈ mixedPairs Declared Amb) : p.card = 2 :=
  (mem_mixedPairs_iff p).mp hp |>.1

omit [Fintype Amb] in
theorem liftDeclared_subset_all (L : Finset (Finset Declared))
    (hL : ∀ p ∈ L, p.card = 2) :
    liftDeclared (Amb := Amb) L ⊆
      liftDeclared ((Finset.univ : Finset Declared).powersetCard 2) := by
  apply Finset.image_subset_image
  intro p hp
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hL p hp⟩

theorem all_declared_subset_pairs :
    liftDeclared (Amb := Amb) ((Finset.univ : Finset Declared).powersetCard 2) ⊆
      (Finset.univ : Finset (Declared ⊕ Amb)).powersetCard 2 := by
  intro p hp
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_lift_all_iff p).mp hp |>.1⟩

theorem liftDeclared_disjoint_mixed (L : Finset (Finset Declared))
    (hL : ∀ p ∈ L, p.card = 2) :
    Disjoint (liftDeclared (Amb := Amb) L) (mixedPairs Declared Amb) := by
  apply Finset.disjoint_left.mpr
  intro p hp hm
  exact (Finset.mem_sdiff.mp hm).2 (liftDeclared_subset_all L hL hp)

theorem link_uniform (L : Finset (Finset Declared))
    (hL : ∀ p ∈ L, p.card = 2) (p : Finset (Declared ⊕ Amb))
    (hp : p ∈ link L) : p.card = 2 := by
  rcases Finset.mem_union.mp hp with hp | hp
  · exact liftDeclared_uniform L hL p hp
  · exact mixedPairs_uniform p hp

omit [Fintype Declared] [Fintype Amb] in
theorem liftDeclared_weight (L : Finset (Finset Declared))
    (x : Declared → ℝ) (a : Amb → ℝ) :
    (∑ p ∈ liftDeclared L, ∏ v ∈ p, Sum.elim x a v) =
      ∑ p ∈ L, ∏ d ∈ p, x d := by
  rw [liftDeclared, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro p hp
    simp [Finset.prod_map]
  · intro p hp q hq hpq
    exact Finset.map_injective Function.Embedding.inl hpq

/-- Exact finite counting, including the diagonal excluded by distinctness. -/
theorem mixedPairs_weight (x : Declared → ℝ) (a : Amb → ℝ) :
    (∑ p ∈ mixedPairs Declared Amb, ∏ v ∈ p, Sum.elim x a v) =
      (∑ d, x d) * (∑ b, a b) + ((∑ b, a b) ^ 2 - ∑ b, (a b) ^ 2) / 2 := by
  have hsplit := Finset.sum_sdiff
    (all_declared_subset_pairs (Declared := Declared) (Amb := Amb))
    (f := fun p => ∏ v ∈ p, Sum.elim x a v)
  rw [liftDeclared_weight] at hsplit
  change (∑ p ∈ mixedPairs Declared Amb, ∏ v ∈ p, Sum.elim x a v) +
    elementary Finset.univ x 2 = elementary Finset.univ (Sum.elim x a) 2 at hsplit
  have hfull := elementary_second_identity (Finset.univ : Finset (Declared ⊕ Amb))
    (Sum.elim x a)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hfull
  have hdecl := elementary_second_identity (Finset.univ : Finset Declared) x
  nlinarith

theorem mixedPairs_weight_le (x : Declared → ℝ) (a : Amb → ℝ) :
    (∑ p ∈ mixedPairs Declared Amb, ∏ v ∈ p, Sum.elim x a v) ≤
      (∑ d, x d) * (∑ b, a b) + (∑ b, a b) ^ 2 / 2 := by
  rw [mixedPairs_weight]
  have hsq : 0 ≤ ∑ b, (a b) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

theorem link_weight (L : Finset (Finset Declared))
    (hL : ∀ p ∈ L, p.card = 2) (x : Declared → ℝ) (a : Amb → ℝ) :
    (∑ p ∈ link L, ∏ v ∈ p, Sum.elim x a v) =
      (∑ p ∈ L, ∏ d ∈ p, x d) +
      (∑ d, x d) * (∑ b, a b) + ((∑ b, a b) ^ 2 - ∑ b, (a b) ^ 2) / 2 := by
  rw [link, Finset.sum_union (liftDeclared_disjoint_mixed L hL),
    liftDeclared_weight, mixedPairs_weight]
  ring

end TuranUniversality.StructuralThree.AmbiguousPairs
