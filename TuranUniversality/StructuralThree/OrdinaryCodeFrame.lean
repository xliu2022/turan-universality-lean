module

public import TuranUniversality.StructuralThree.RigidPhysicalCodes
public import TuranUniversality.StructuralThree.CodeInclusions
public import TuranUniversality.StructuralThree.RootCliquePinning

@[expose] public section

/-! # The actual ordinary three-code frame

The source has one root clique and three full-code data vertices. Its
homomorphisms are ordinary unrooted homomorphisms throughout this file.
-/

namespace TuranUniversality.StructuralThree.OrdinaryCodeFrame

open Weighted StructuralPhysicalTypes RootedGraphSplit

universe u v w
variable {Roots : Type u} {Kinds : Type v} [Fintype Roots] [DecidableEq Roots]

abbrev Vertex (Roots : Type u) := Roots ⊕ Fin 3

def graph (C : CodeSystem Roots Kinds) (A : Fin 3 → Kinds) : RGraph (Vertex Roots) 3 where
  edges := (Finset.univ.powersetCard 3).image (fun p : Finset Roots => p.image Sum.inl) ∪
    Finset.univ.biUnion (fun i : Fin 3 => (codePairs C (A i)).image (fun p => p.disjSum {i}))
  uniform e he := by
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
      rw [Finset.card_image_of_injective _ Sum.inl_injective]
      exact (Finset.mem_powersetCard.mp hp).2
    · obtain ⟨i, _, he⟩ := Finset.mem_biUnion.mp he
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
      have hc := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hp).1).2
      simp [hc]

theorem root_hom (C : CodeSystem Roots Kinds) (A : Fin 3 → Kinds) :
    (RGraph.clique Roots 3).IsHom (graph C A) Sum.inl := by
  intro e he
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, he, rfl⟩)

theorem code_edge (C : CodeSystem Roots Kinds) (A : Fin 3 → Kinds) (i : Fin 3)
    (p : Finset Roots) (hp : p ∈ codePairs C (A i)) : p.disjSum {i} ∈ (graph C A).edges :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩)

theorem pair_edge (C : CodeSystem Roots Kinds) (A : Fin 3 → Kinds) (i : Fin 3)
    (r s : Roots) (hp : ({r,s} : Finset Roots) ∈ codePairs C (A i)) :
    ({Sum.inl r, Sum.inl s, Sum.inr i} : Finset (Vertex Roots)) ∈ (graph C A).edges := by
  have heq : ({r,s} : Finset Roots).disjSum ({i} : Finset (Fin 3)) =
      ({Sum.inl r, Sum.inl s, Sum.inr i} : Finset (Vertex Roots)) := by
    ext v
    cases v <;> simp
  rw [← heq]
  exact code_edge C A i {r,s} hp

variable {Data : Type w} [Fintype Data] [DecidableEq Data]

theorem hom_root_images (C : CodeSystem Roots Kinds) (A : Fin 3 → Kinds)
    (G : RGraph (Roots ⊕ Data) 3) {h : ℕ} (hh : 3 ≤ h)
    (hq : 2*(h-1) < Fintype.card Roots)
    (hinner : (RGraph.clique (Fin h) 3).HomFree (inner G))
    (hcodes : ∀ d : Data, ∃ B : Kinds, GuardedRootCode.CodeCompatible (codePairs C) G d B)
    (f : Vertex Roots → Roots ⊕ Data) (hf : (graph C A).IsHom G f) :
    ∃ ρ : Roots ≃ Roots, ∀ r, f (Sum.inl r) = Sum.inl (ρ r) := by
  have hq3 : 3 ≤ Fintype.card Roots := by omega
  have hhom : (RGraph.clique Roots 3).IsHom G (fun r => f (Sum.inl r)) :=
    hf.comp (root_hom C A)
  have hinj := (RGraph.clique_coversPairs (V := Roots) (by decide : 2 ≤ 3) hq3).hom_injective hhom
  let e := (Fintype.equivFin Roots).symm
  have hehom : (RGraph.clique (Fin (Fintype.card Roots)) 3).IsHom (RGraph.clique Roots 3) e := by
    intro p hp
    rw [RGraph.mem_clique, Finset.card_image_of_injective _ e.injective]
    exact (RGraph.mem_clique p).mp hp
  have hcl := RGraph.IsCliqueSet.of_embedding G ⟨hinj.comp e.injective, hhom.comp hehom⟩
  have hright := RootCliquePinning.clique_roots_only C G hh hq hinner hcodes _ hcl
  have hroot (r : Roots) : ∃ s, f (Sum.inl r) = Sum.inl s := by
    cases hv : f (Sum.inl r) with
    | inl s => exact ⟨s, rfl⟩
    | inr d =>
      have hd : d ∈ (Finset.univ.image (fun i => f (Sum.inl (e i)))).toRight := by
        apply Finset.mem_toRight.mpr
        exact Finset.mem_image.mpr ⟨e.symm r, Finset.mem_univ _, by simp [hv]⟩
      change d ∈ (Finset.univ.image ((fun r => f (Sum.inl r)) ∘ e)).toRight at hd
      rw [hright] at hd
      exact False.elim (Finset.notMem_empty _ hd)
  choose ρ hρ using hroot
  have hρinj : Function.Injective ρ := by
    intro a b hab
    apply hinj
    change f (Sum.inl a) = f (Sum.inl b)
    rw [hρ, hρ, hab]
  let ρe := Equiv.ofBijective ρ ⟨hρinj, Finite.surjective_of_injective hρinj⟩
  exact ⟨ρe, hρ⟩

omit [Fintype Data] in
/-- A full-code source vertex cannot be mapped into any root class. -/
theorem hom_data_images (C : CodeSystem Roots Kinds) (A : Fin 3 → Kinds)
    (G : RGraph (Roots ⊕ Data) 3) (hq : 4 ≤ Fintype.card Roots)
    (f : Vertex Roots → Roots ⊕ Data) (hf : (graph C A).IsHom G f)
    (ρ : Roots ≃ Roots) (hρ : ∀ r, f (Sum.inl r) = Sum.inl (ρ r)) :
    ∀ i : Fin 3, ∃ d : Data, f (Sum.inr i) = Sum.inr d := by
  intro i
  cases hv : f (Sum.inr i) with
  | inr d => exact ⟨d, rfl⟩
  | inl r =>
    obtain ⟨s, _, hs⟩ := perfect_code_neighbor (C.missing (A i)) hq (ρ.symm r)
    have hedge := pair_edge C A i (ρ.symm r) s hs
    have hid := hf.injOn_edge hedge (by simp : Sum.inl (ρ.symm r) ∈
        ({Sum.inl (ρ.symm r), Sum.inl s, Sum.inr i} : Finset (Vertex Roots)))
      (by simp : Sum.inr i ∈ ({Sum.inl (ρ.symm r), Sum.inl s, Sum.inr i} : Finset (Vertex Roots)))
      (by simp [hρ, hv])
    cases hid


omit [Fintype Data] in
/-- Actual ordinary edge preservation transfers the entire full code. -/
theorem hom_code_subset (C : CodeSystem Roots Kinds) (A : Fin 3 → Kinds)
    (G : RGraph (Roots ⊕ Data) 3)
    (f : Vertex Roots → Roots ⊕ Data) (hf : (graph C A).IsHom G f)
    (ρ : Roots ≃ Roots) (hρ : ∀ r, f (Sum.inl r) = Sum.inl (ρ r))
    (i : Fin 3) (d : Data) (hd : f (Sum.inr i) = Sum.inr d)
    (B : Kinds) (hB : GuardedRootCode.CodeCompatible (codePairs C) G d B) :
    (codePairs C (A i)).image (fun p => p.image ρ) ⊆ codePairs C B := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  have hc := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hq).1).2
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
  have hedge := hf _ (pair_edge C A i a b hq)
  have hh := hB (ρ a) (ρ b) (fun heq => hab (ρ.injective heq))
    (by simpa only [Finset.image_insert, Finset.image_singleton, hρ, hd] using hedge)
  simpa only [Finset.image_insert, Finset.image_singleton] using hh

omit [Fintype Data] in
theorem hom_code_eq (C : CodeSystem Roots Kinds) (A : Fin 3 → Kinds)
    (G : RGraph (Roots ⊕ Data) 3)
    (f : Vertex Roots → Roots ⊕ Data) (hf : (graph C A).IsHom G f)
    (ρ : Roots ≃ Roots) (hρ : ∀ r, f (Sum.inl r) = Sum.inl (ρ r))
    (i : Fin 3) (d : Data) (hd : f (Sum.inr i) = Sum.inr d)
    (B : Kinds) (hB : GuardedRootCode.CodeCompatible (codePairs C) G d B) :
    (codePairs C (A i)).image (fun p => p.image ρ) = codePairs C B :=
  perfect_code_image_eq_of_subset (C.missing (A i)) (C.missing B) ρ
    (hom_code_subset C A G f hf ρ hρ i d hd B hB)


end TuranUniversality.StructuralThree.OrdinaryCodeFrame
