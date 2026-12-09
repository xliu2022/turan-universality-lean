module

public import TuranUniversality.StructuralSuspension.Partition

@[expose] public section

/-! # Relabeling suspension root roles

Permuting the root labels leaves actual projected data unchanged.  The
collapse changes by the corresponding root automorphism of the suspension,
so actual presentations are invariant under the same relabeling.
-/

namespace TuranUniversality.StructuralSuspension.Partition

variable {V : Type*} [DecidableEq V] {s : ℕ}

/-- Permute only the root labels, retaining the unique data role. -/
def permuteRole (σ : Equiv.Perm (Fin s)) : Role s → Role s :=
  Sum.map σ id

omit [DecidableEq V] in
@[simp] theorem permuteRole_inl (σ : Equiv.Perm (Fin s)) (i : Fin s) :
    permuteRole σ (.inl i) = .inl (σ i) := rfl

omit [DecidableEq V] in
@[simp] theorem permuteRole_inr (σ : Equiv.Perm (Fin s)) (u : Unit) :
    permuteRole σ (.inr u) = .inr u := rfl

omit [DecidableEq V] in
@[simp] theorem permuteRole_symm_apply (σ : Equiv.Perm (Fin s)) (a : Role s) :
    permuteRole σ.symm (permuteRole σ a) = a := by
  cases a <;> simp [permuteRole]

omit [DecidableEq V] in
@[simp] theorem permuteRole_apply_symm (σ : Equiv.Perm (Fin s)) (a : Role s) :
    permuteRole σ (permuteRole σ.symm a) = a := by
  cases a <;> simp [permuteRole]

omit [DecidableEq V] in
@[simp] theorem permuteRole_eq_data (σ : Equiv.Perm (Fin s)) (a : Role s) :
    permuteRole σ a = .inr () ↔ a = .inr () := by
  cases a <;> simp [permuteRole]

omit [DecidableEq V] in
theorem collapse_permuteRole (σ : Equiv.Perm (Fin s)) (θ : V → Role s) (v : V) :
    collapse (permuteRole σ ∘ θ) v = Sum.map σ id (collapse θ v) := by
  cases h : θ v <;> simp [collapse, Function.comp_apply, permuteRole, h]

omit [DecidableEq V] in
theorem dataOf_permuteRole (σ : Equiv.Perm (Fin s)) (θ : V → Role s) (e : Finset V) :
    dataOf (permuteRole σ ∘ θ) e = dataOf θ e := by
  ext v
  simp only [mem_dataOf, Function.comp_apply, permuteRole_eq_data]

theorem projected_permuteRole (G : RGraph V (s + 3)) (θ : V → Role s)
    (σ : Equiv.Perm (Fin s)) :
    projected G (permuteRole σ ∘ θ) = projected G θ := by
  apply RGraph.ext
  ext e
  simp only [mem_projected, dataOf_permuteRole]

theorem suspendEdge_image_rootPerm (σ : Equiv.Perm (Fin s)) (d : Finset V) :
    (RGraph.suspendEdge s d).image (Sum.map σ id) = RGraph.suspendEdge s d := by
  ext a
  cases a with
  | inl i =>
    constructor
    · intro _
      exact RGraph.mem_suspendEdge_left s d i
    · intro _
      exact Finset.mem_image.mpr ⟨.inl (σ.symm i),
        RGraph.mem_suspendEdge_left s d (σ.symm i), by simp⟩
  | inr v =>
    constructor
    · intro hv
      obtain ⟨a, ha, hav⟩ := Finset.mem_image.mp hv
      cases a with
      | inl i => cases hav
      | inr w =>
        have hwv : w = v := Sum.inr.inj hav
        simpa only [hwv] using ha
    · intro hv
      exact Finset.mem_image.mpr ⟨.inr v, hv, rfl⟩

theorem suspension_rootPerm_isHom (J : RGraph V 3) (σ : Equiv.Perm (Fin s)) :
    (J.suspension s).IsHom (J.suspension s) (Sum.map σ id) := by
  intro e he
  obtain ⟨d, hd, rfl⟩ := (J.mem_suspension s e).mp he
  rw [suspendEdge_image_rootPerm]
  exact (J.mem_suspension s _).mpr ⟨d, hd, rfl⟩

/-- Relabeling roots preserves both actual edge compatibility and the
actual forbidden-free projected graph. -/
theorem Presents.permute {F : Finset (FiniteGraph 3)}
    {G : RGraph V (s + 3)} {θ : V → Role s} (h : Presents F G θ)
    (σ : Equiv.Perm (Fin s)) : Presents F G (permuteRole σ ∘ θ) := by
  refine ⟨?_, ?_⟩
  · rw [projected_permuteRole]
    have hh := (suspension_rootPerm_isHom (projected G θ) σ).comp h.hom
    have hc : collapse (permuteRole σ ∘ θ) = Sum.map σ id ∘ collapse θ :=
      funext (collapse_permuteRole σ θ)
    rw [hc]
    exact hh
  · rw [projected_permuteRole]
    exact h.free

theorem presents_permute_iff (F : Finset (FiniteGraph 3))
    (G : RGraph V (s + 3)) (θ : V → Role s) (σ : Equiv.Perm (Fin s)) :
    Presents F G (permuteRole σ ∘ θ) ↔ Presents F G θ := by
  constructor
  · intro h
    have hh := h.permute σ.symm
    have heq : permuteRole σ.symm ∘ (permuteRole σ ∘ θ) = θ := by
      funext v
      exact permuteRole_symm_apply σ (θ v)
    rwa [heq] at hh
  · intro h
    exact h.permute σ

end TuranUniversality.StructuralSuspension.Partition
