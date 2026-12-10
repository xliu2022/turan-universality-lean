module

public import TuranUniversality.StructuralThree.FiniteCompletedScore
public import TuranUniversality.StructuralThree.PayloadSubstitutionScore
public import TuranUniversality.Structural.SamplingProducts

@[expose] public section

/-! # Exact fiber weights for the finite completed role construction

Root and core fibers collapse to their actual vertices; reservoir fibers
retain their sampling index.  At the distinguished payload the fiber is
sent to the genuine inner graph.  The old payload then has zero fiber mass,
exactly as in the already verified finite substitution construction.
-/

namespace TuranUniversality.StructuralThree.CompletedRoleWeights

open Density CompletedProfile
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

universe u v w t
variable {Roots : Type u} {Data : Type v} {Kinds : Type w} {V : Type t}

def outerCollapse : Coord Roots Data Kinds × V → Roots ⊕ (Data ⊕ (Kinds × V))
  | (.inl r,_) => .inl r
  | (.inr (.inl d),_) => .inr (.inl d)
  | (.inr (.inr k),v) => .inr (.inr (k,v))

def substitutionCollapse [DecidableEq Data] (o : Data) :
    Coord Roots Data Kinds × V → Roots ⊕ ((Data ⊕ (Kinds × V)) ⊕ V)
  | (.inl r,_) => .inl r
  | (.inr (.inl d),v) => if d = o then .inr (.inr v) else .inr (.inl (.inl d))
  | (.inr (.inr k),v) => .inr (.inl (.inr (k,v)))

@[simp] theorem outerCollapse_root (r : Roots) (v : V) :
    outerCollapse (Data := Data) (Kinds := Kinds) (.inl r,v) = .inl r := rfl

@[simp] theorem outerCollapse_core (d : Data) (v : V) :
    outerCollapse (Roots := Roots) (Kinds := Kinds) (.inr (.inl d),v) = .inr (.inl d) := rfl

@[simp] theorem outerCollapse_reservoir (k : Kinds) (v : V) :
    outerCollapse (Roots := Roots) (Data := Data) (.inr (.inr k),v) = .inr (.inr (k,v)) := rfl

@[simp] theorem substitutionCollapse_root [DecidableEq Data] (o : Data) (r : Roots) (v : V) :
    substitutionCollapse (Kinds := Kinds) o (.inl r,v) = .inl r := rfl

@[simp] theorem substitutionCollapse_payload [DecidableEq Data] (o : Data) (v : V) :
    substitutionCollapse (Roots := Roots) (Kinds := Kinds) o (.inr (.inl o),v) =
      .inr (.inr v) := by simp [substitutionCollapse]

@[simp] theorem substitutionCollapse_other [DecidableEq Data] (o d : Data) (hd : d ≠ o) (v : V) :
    substitutionCollapse (Roots := Roots) (Kinds := Kinds) o (.inr (.inl d),v) =
      .inr (.inl (.inl d)) := by simp [substitutionCollapse,hd]

@[simp] theorem substitutionCollapse_reservoir [DecidableEq Data] (o : Data) (k : Kinds) (v : V) :
    substitutionCollapse (Roots := Roots) o (.inr (.inr k),v) = .inr (.inl (.inr (k,v))) := rfl

theorem collapse_substitution [DecidableEq Data] (o : Data) :
    Sum.map id (PayloadSubstitution.collapse (.inl o)) ∘
      substitutionCollapse (Roots := Roots) (Kinds := Kinds) (V := V) o = outerCollapse := by
  funext x
  rcases x with ⟨r,v⟩
  cases r with
  | inl r => rfl
  | inr d =>
    cases d with
    | inl d => by_cases hd : d = o <;> simp [substitutionCollapse,outerCollapse,
        PayloadSubstitution.collapse,hd]
    | inr k => rfl

def productWeights (w : Coord Roots Data Kinds → ℝ) (a : V → ℝ) :
    Coord Roots Data Kinds × V → ℝ := fun x => w x.1 * a x.2

def outerWeights (w : Coord Roots Data Kinds → ℝ) (a : V → ℝ) :
    Roots ⊕ (Data ⊕ (Kinds × V)) → ℝ :=
  Sum.elim (root w) (Sum.elim (core w) (fun kv => reservoir w kv.1 * a kv.2))

noncomputable def substitutionWeights [DecidableEq Data] [DecidableEq Kinds] [DecidableEq V]
    (o : Data) (w : Coord Roots Data Kinds → ℝ) (a : V → ℝ) :
    Roots ⊕ ((Data ⊕ (Kinds × V)) ⊕ V) → ℝ :=
  PayloadSubstitution.weights (.inl o) (root w)
    (Sum.elim (core w) (fun kv => reservoir w kv.1 * a kv.2)) a

variable [Fintype Roots] [DecidableEq Roots] [Fintype Data] [DecidableEq Data]
  [Fintype Kinds] [DecidableEq Kinds] [Fintype V] [DecidableEq V]

theorem pushforward_outer (w : Coord Roots Data Kinds → ℝ) (a : V → ℝ)
    (ha : ∑ v, a v = 1) :
    pushforwardWeight outerCollapse (productWeights w a) = outerWeights w a := by
  funext v
  rw [GuardedFiberWeights.fiber_sum_ite,Fintype.sum_prod_type,Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  cases v with
  | inl r =>
    simp [outerCollapse,productWeights,outerWeights,root,← Finset.mul_sum,ha]
  | inr d =>
    cases d with
    | inl d =>
      simp [outerCollapse,productWeights,outerWeights,core,← Finset.mul_sum,ha]
    | inr kv =>
      rcases kv with ⟨k,v⟩
      simp [outerCollapse,productWeights,outerWeights,reservoir,ite_and]

theorem pushforward_substitution (o : Data) (w : Coord Roots Data Kinds → ℝ) (a : V → ℝ)
    (ha : ∑ v, a v = 1) :
    pushforwardWeight (substitutionCollapse o) (productWeights w a) = substitutionWeights o w a := by
  funext v
  rw [GuardedFiberWeights.fiber_sum_ite,Fintype.sum_prod_type,Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  cases v with
  | inl r =>
    simp [substitutionCollapse,productWeights,substitutionWeights,PayloadSubstitution.weights,
      root,← Finset.mul_sum,ha,ite_eq_iff]
  | inr d =>
    cases d with
    | inr v =>
      simp [substitutionCollapse,productWeights,substitutionWeights,PayloadSubstitution.weights,
        core,ite_eq_iff,ite_and]
    | inl d =>
      cases d with
      | inl d =>
        by_cases hd : d = o
        · subst d
          simp [substitutionCollapse,substitutionWeights,
            PayloadSubstitution.weights,core,ite_eq_iff]
        · have he (d' : Data) : (¬ d' = o ∧ d' = d) ↔ d' = d := by
            constructor
            · exact And.right
            · intro hh; exact ⟨hh ▸ hd,hh⟩
          simp [substitutionCollapse,productWeights,substitutionWeights,
            PayloadSubstitution.weights,core,hd,← Finset.mul_sum,ha,ite_eq_iff,he]
      | inr kv =>
        rcases kv with ⟨k,v⟩
        simp [substitutionCollapse,productWeights,substitutionWeights,
          PayloadSubstitution.weights,reservoir,ite_eq_iff,ite_and]

omit [DecidableEq Roots] [DecidableEq Data] [DecidableEq Kinds] [DecidableEq V] in
theorem product_probability (w : Coord Roots Data Kinds → ℝ) (a : V → ℝ)
    (hw : ProbabilityWeights w) (ha : ProbabilityWeights a) :
    ProbabilityWeights (productWeights w a) := probabilityWeights_product w a hw ha

theorem outer_probability (w : Coord Roots Data Kinds → ℝ) (a : V → ℝ)
    (hw : ProbabilityWeights w) (ha : ProbabilityWeights a) :
    ProbabilityWeights (outerWeights w a) := by
  rw [← pushforward_outer w a ha.2]
  exact pushforwardWeight_probability _ _ (product_probability w a hw ha)

theorem substitution_probability (o : Data) (w : Coord Roots Data Kinds → ℝ) (a : V → ℝ)
    (hw : ProbabilityWeights w) (ha : ProbabilityWeights a) :
    ProbabilityWeights (substitutionWeights o w a) := by
  rw [← pushforward_substitution o w a ha.2]
  exact pushforwardWeight_probability _ _ (product_probability w a hw ha)

omit [Fintype Roots] [DecidableEq Roots] [Fintype Data] [DecidableEq Data]
  [Fintype Kinds] [DecidableEq Kinds] in
theorem outerWeights_uniform (n : ℕ) (w : Coord Roots Data Kinds → ℝ) :
    outerWeights w (fun _ : Fin n => (n : ℝ)⁻¹) = FiniteCompletedScore.weights n w := by
  funext v
  cases v with
  | inl r => rfl
  | inr d =>
    cases d with
    | inl d => rfl
    | inr kv => simp [outerWeights,FiniteCompletedScore.weights,FiniteReservoirModel.weights,div_eq_mul_inv]

omit [Fintype Roots] [DecidableEq Roots] [Fintype Data]
  [Fintype Kinds] in
theorem substitutionWeights_uniform (o : Data) (n : ℕ) (w : Coord Roots Data Kinds → ℝ) :
    substitutionWeights o w (fun _ : Fin n => (n : ℝ)⁻¹) =
      PayloadSubstitution.weights (.inl o) (root w)
        (Sum.elim (core w) (FiniteReservoirModel.weights n (reservoir w)))
        (fun _ : Fin n => (n : ℝ)⁻¹) := by
  unfold substitutionWeights
  congr 1

end TuranUniversality.StructuralThree.CompletedRoleWeights
