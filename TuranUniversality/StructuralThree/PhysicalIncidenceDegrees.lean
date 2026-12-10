module

public import TuranUniversality.StructuralThree.CylinderIncidenceSemantics

@[expose] public section

/-! # Exact unweighted degrees of the constructed physical incidences

These degree identities concern the literal oriented matching pairs and
recorded time-star edges, symmetrized on the actual finite carrier.  The
complete matchings have degree one on their two sides; every constructed
time center has degree two and every time leaf has degree one.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.PhysicalIncidenceDegrees

open Weighted CompletedPhysicalRelations
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe u v
variable {V : Type u} [Fintype V] [DecidableEq V]

def Related (Q : Finset (V × V)) (a b : V) : Prop := (a,b) ∈ Q ∨ (b,a) ∈ Q

def bit (Q : Finset (V × V)) (a b : V) : ℝ := if Related Q a b then 1 else 0

omit [Fintype V] [DecidableEq V] in
theorem bit_symm (Q : Finset (V × V)) (a b : V) : bit Q a b = bit Q b a := by
  by_cases hab : Related Q a b
  · have hba : Related Q b a := hab.symm
    simp only [bit,hab,hba,ite_true]
  · have hba : ¬ Related Q b a := fun h => hab h.symm
    simp only [bit,hab,hba,ite_false]

omit [Fintype V] [DecidableEq V] in
theorem bit_diag (X Y : Finset V) (hXY : Disjoint X Y) (Q : Finset (V × V))
    (hQ : Q ⊆ X ×ˢ Y) (a : V) : bit Q a a = 0 := by
  have hn : (a,a) ∉ Q := by
    intro h
    have hh := Finset.mem_product.mp (hQ h)
    exact Finset.disjoint_left.mp hXY hh.1 hh.2
  simp [bit,Related,hn]

omit [Fintype V] in
theorem bit_split (X Y : Finset V) (hXY : Disjoint X Y) (Q : Finset (V × V))
    (hQ : Q ⊆ X ×ˢ Y) (a b : V) :
    bit Q a b = (if (a,b) ∈ Q then 1 else 0) + (if (b,a) ∈ Q then 1 else 0) := by
  have hn : ¬ ((a,b) ∈ Q ∧ (b,a) ∈ Q) := by
    rintro ⟨h1,h2⟩
    exact Finset.disjoint_left.mp hXY (Finset.mem_product.mp (hQ h1)).1
      (Finset.mem_product.mp (hQ h2)).2
  by_cases h1 : (a,b) ∈ Q <;> by_cases h2 : (b,a) ∈ Q <;> simp_all [bit,Related]

theorem matching_out_degree {X Y : Finset V} (D : PartialMatching X Y) (a : V) :
    (∑ b : V, if (a,b) ∈ D.pairs then (1 : ℝ) else 0) =
      if a ∈ D.leftMatched then 1 else 0 := by
  by_cases ha : a ∈ D.leftMatched
  · obtain ⟨⟨a',b⟩,hp,he⟩ := Finset.mem_image.mp ha
    dsimp at he
    subst a'
    have hi (c : V) : (a,c) ∈ D.pairs ↔ c = b := by
      constructor
      · intro hc
        exact congrArg Prod.snd (D.left_injective hc hp rfl)
      · rintro rfl
        exact hp
    simp only [hi,ha,ite_true]
    simp
  · have hn (b : V) : (a,b) ∉ D.pairs := fun h =>
      ha (Finset.mem_image.mpr ⟨(a,b),h,rfl⟩)
    simp only [hn,ha,ite_false,Finset.sum_const_zero]

theorem matching_in_degree {X Y : Finset V} (D : PartialMatching X Y) (a : V) :
    (∑ b : V, if (b,a) ∈ D.pairs then (1 : ℝ) else 0) =
      if a ∈ D.rightMatched then 1 else 0 := by
  by_cases ha : a ∈ D.rightMatched
  · obtain ⟨⟨b,a'⟩,hp,he⟩ := Finset.mem_image.mp ha
    dsimp at he
    subst a'
    have hi (c : V) : (c,a) ∈ D.pairs ↔ c = b := by
      constructor
      · intro hc
        exact congrArg Prod.fst (D.right_injective hc hp rfl)
      · rintro rfl
        exact hp
    simp only [hi,ha,ite_true]
    simp
  · have hn (b : V) : (b,a) ∉ D.pairs := fun h =>
      ha (Finset.mem_image.mpr ⟨(b,a),h,rfl⟩)
    simp only [hn,ha,ite_false,Finset.sum_const_zero]

theorem matching_degree {X Y : Finset V} (D : PartialMatching X Y)
    (hXY : Disjoint X Y) (a : V) :
    (∑ b, bit D.pairs a b) =
      (if a ∈ D.leftMatched then 1 else 0) + (if a ∈ D.rightMatched then 1 else 0) := by
  simp_rw [bit_split X Y hXY D.pairs
    (fun p hp => Finset.mem_product.mpr ⟨D.left_mem p hp,D.right_mem p hp⟩)]
  rw [Finset.sum_add_distrib,matching_out_degree,matching_in_degree]

variable {I : Type v} [Fintype I] [DecidableEq I]

omit [Fintype V] [DecidableEq I] in
theorem image_disjoint (f g : I → V) (hfg : ∀ i j, f i ≠ g j) : Disjoint (image f) (image g) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,_,he⟩ := Finset.mem_image.mp hb
  exact hfg i j he.symm

omit [DecidableEq I] in
theorem complete_matching_degree (f g : I → V) (hf : Function.Injective f)
    (hg : Function.Injective g) (hfg : ∀ i j, f i ≠ g j) (a : V) :
    (∑ b, bit (matching f g hf hg).pairs a b) =
      (if a ∈ image f then 1 else 0) + (if a ∈ image g then 1 else 0) := by
  simpa only [matching_left,matching_right] using
    matching_degree (matching f g hf hg) (image_disjoint f g hfg) a

omit [Fintype V] [DecidableEq I] in
theorem timeStars_recorded (f g h : I → V)
    (hf : Function.Injective f) (hg : Function.Injective g) (hh : Function.Injective h)
    (hfg : ∀ i j, f i ≠ g j) (hfh : ∀ i j, f i ≠ h j) (hgh : ∀ i j, g i ≠ h j) :
    (timeStars f g h hf hg hh hfg hfh hgh).recorded =
      (matching f g hf hg).pairs ∪ (matching f h hf hh).pairs := by
  ext p
  rcases p with ⟨a,b⟩
  simp only [StarForest.recorded,timeStars,singletonPartition,pairPartition,matching,
    Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_product,Finset.mem_singleton,
    Finset.mem_insert,Finset.mem_union,Finset.mem_image,Prod.mk.injEq]
  aesop

omit [Fintype V] in
theorem bit_union (Q R : Finset (V × V))
    (hdis : ∀ a b, ¬ (Related Q a b ∧ Related R a b)) (a b : V) :
    bit (Q ∪ R) a b = bit Q a b + bit R a b := by
  have he : Related (Q ∪ R) a b ↔ Related Q a b ∨ Related R a b := by
    simp only [Related,Finset.mem_union]
    tauto
  have hn := hdis a b
  by_cases hq : Related Q a b <;> by_cases hr : Related R a b <;> simp_all [bit]

omit [Fintype V] [DecidableEq I] in
theorem matching_branches_disjoint (f g h : I → V)
    (hf : Function.Injective f) (hg : Function.Injective g) (hh : Function.Injective h)
    (hfg : ∀ i j, f i ≠ g j) (hfh : ∀ i j, f i ≠ h j) (hgh : ∀ i j, g i ≠ h j)
    (a b : V) :
    ¬ (Related (matching f g hf hg).pairs a b ∧ Related (matching f h hf hh).pairs a b) := by
  have hfg' := image_disjoint f g hfg
  have hfh' := image_disjoint f h hfh
  have hgh' := image_disjoint g h hgh
  intro hp
  rcases hp.1 with h1 | h1 <;> rcases hp.2 with h2 | h2
  · exact Finset.disjoint_left.mp hgh'
      ((matching f g hf hg).right_mem _ h1) ((matching f h hf hh).right_mem _ h2)
  · exact Finset.disjoint_left.mp hfh'
      ((matching f g hf hg).left_mem _ h1) ((matching f h hf hh).right_mem _ h2)
  · exact Finset.disjoint_left.mp hfg'
      ((matching f h hf hh).left_mem _ h2) ((matching f g hf hg).right_mem _ h1)
  · exact Finset.disjoint_left.mp hgh'
      ((matching f g hf hg).right_mem _ h1) ((matching f h hf hh).right_mem _ h2)

omit [DecidableEq I] in
theorem timeStars_degree (f g h : I → V)
    (hf : Function.Injective f) (hg : Function.Injective g) (hh : Function.Injective h)
    (hfg : ∀ i j, f i ≠ g j) (hfh : ∀ i j, f i ≠ h j) (hgh : ∀ i j, g i ≠ h j) (a : V) :
    (∑ b, bit (timeStars f g h hf hg hh hfg hfh hgh).recorded a b) =
      (if a ∈ image f then 2 else 0) + (if a ∈ image g ∪ image h then 1 else 0) := by
  rw [timeStars_recorded]
  simp_rw [bit_union _ _ (matching_branches_disjoint f g h hf hg hh hfg hfh hgh)]
  rw [Finset.sum_add_distrib,complete_matching_degree f g hf hg hfg,
    complete_matching_degree f h hf hh hfh]
  have hn : ¬ (a ∈ image g ∧ a ∈ image h) := fun hp =>
    Finset.disjoint_left.mp (image_disjoint g h hgh) hp.1 hp.2
  by_cases ha : a ∈ image f <;> by_cases hb : a ∈ image g <;>
    by_cases hc : a ∈ image h <;> norm_num [ha,hb,hc] at *

end TuranUniversality.StructuralThree.PhysicalIncidenceDegrees
