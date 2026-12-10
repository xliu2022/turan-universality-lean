module

public import TuranUniversality.StructuralThree.SaturatedReservoirExtension
public import TuranUniversality.StructuralThree.ActualExteriorMass

/-! # Splitting the original carrier into an injected core and its complement -/

@[expose] public section

namespace TuranUniversality.StructuralThree.CoreExteriorEquiv

open scoped BigOperators
open Weighted PhysicalSubcoreExterior

set_option backward.isDefEq.respectTransparency false

universe u v w
variable {Core : Type u} {Data : Type v} {Kinds : Type w}
  [Fintype Core] [DecidableEq Core] [Fintype Data] [DecidableEq Data]
  [Fintype Kinds] [DecidableEq Kinds]
  (f : Core ↪ Data)

abbrev Exterior := {d : Data // d ∉ Finset.univ.image f}

noncomputable def equiv : Core ⊕ Exterior f ≃ Data :=
  Equiv.ofBijective (Sum.elim f Subtype.val) (by
    constructor
    · intro a b h
      cases a with
      | inl i =>
        cases b with
        | inl j => exact congrArg Sum.inl (f.injective h)
        | inr d => exact (d.property (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h⟩)).elim
      | inr d =>
        cases b with
        | inl j => exact (d.property (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,h.symm⟩)).elim
        | inr e => exact congrArg Sum.inr (Subtype.ext h)
    · intro d
      by_cases hd : d ∈ Finset.univ.image f
      · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hd
        exact ⟨.inl i,hi⟩
      · exact ⟨.inr ⟨d,hd⟩,rfl⟩)

omit [DecidableEq Core] [Fintype Data] in
@[simp] theorem equiv_inl (i : Core) : equiv f (.inl i) = f i := rfl
omit [DecidableEq Core] [Fintype Data] in
@[simp] theorem equiv_inr (d : Exterior f) : equiv f (.inr d) = d.val := rfl

omit [DecidableEq Core] [Fintype Data] in
theorem weight_comp (x : Data → ℝ) :
    x ∘ equiv f = Sum.elim (x ∘ f) (fun d : Exterior f => x d.val) := by
  funext a
  cases a <;> rfl

omit [DecidableEq Core] [Fintype Data] in
@[simp] theorem outside_core (x : Data → ℝ) (i : Core) :
    outsideWeight (Finset.univ.image f) x (f i) = 0 :=
  outsideWeight_of_mem _ _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

omit [DecidableEq Core] [Fintype Data] in
@[simp] theorem outside_exterior (x : Data → ℝ) (d : Exterior f) :
    outsideWeight (Finset.univ.image f) x d.val = x d.val :=
  outsideWeight_of_notMem _ _ d.property

theorem mass_eq (kind : Data → Kinds) (coreKind : Core → Kinds)
    (hk : ∀ i, kind (f i) = coreKind i) (x : Data → ℝ) :
    (typePartition kind).mass x = fun A =>
      (typePartition coreKind).mass (x ∘ f) A +
        (typePartition (fun d : Exterior f => kind d.val)).mass (fun d => x d.val) A := by
  funext A
  have hs := (equiv f).sum_comp (fun d => if kind d = A then x d else 0)
  rw [Fintype.sum_sum_type] at hs
  simpa only [TypePartition.mass,typePartition,Finset.sum_filter,Function.comp_apply,
    equiv_inl,equiv_inr,hk,Sum.elim_inl,Sum.elim_inr] using hs.symm

omit [DecidableEq Core] in
theorem outside_square_sum (kind : Data → Kinds) (types : Finset Kinds) (x : Data → ℝ) :
    (∑ a ∈ verticesOfTypes (typePartition kind) types,
      (outsideWeight (Finset.univ.image f) x a)^2) =
      ∑ d ∈ verticesOfTypes (typePartition (fun d : Exterior f => kind d.val)) types,
        (x d.val)^2 := by
  have hs := (equiv f).sum_comp (fun a => if kind a ∈ types then
    (outsideWeight (Finset.univ.image f) x a)^2 else 0)
  rw [Fintype.sum_sum_type] at hs
  have hv : verticesOfTypes (typePartition kind) types =
      Finset.univ.filter (fun a => kind a ∈ types) := by
    ext a
    simp
  have he : verticesOfTypes (typePartition (fun d : Exterior f => kind d.val)) types =
      Finset.univ.filter (fun d => kind d.val ∈ types) := by
    ext d
    simp
  rw [hv,he,Finset.sum_filter,Finset.sum_filter]
  simpa only [equiv_inl,equiv_inr,outside_core,outside_exterior,
    zero_pow (by decide : 2 ≠ 0),ite_self,Finset.sum_const_zero,zero_add] using hs.symm

end TuranUniversality.StructuralThree.CoreExteriorEquiv
