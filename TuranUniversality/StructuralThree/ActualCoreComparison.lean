module

public import TuranUniversality.StructuralThree.CoreReservoirComparison

/-!
# A comparison retaining the actual injected core and all original masses

The witness records an actual injection, its type and payload identities,
and the literal module inequalities.  Its completed vector is defined from
the original coordinates, rather than supplied independently.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ActualCoreComparison

open scoped BigOperators
open Weighted CompletedProfile

universe u v w a b c
variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  {Core : Type a} {Data : Type b} {Components : Type c}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]
  [Fintype Core] [DecidableEq Core] [Fintype Data] [DecidableEq Data] [Fintype Components]
  {S : ScalarData Roots Kinds Modules}

structure Witness (P : SaturatedPresentation S Core Components) (o : Core)
    (kind : Data → Kinds) (p : Data) (z : Roots → ℝ) (x : Data → ℝ)
    (κ value : ℝ) (D : Modules → ℝ) where
  embedding : Core ↪ Data
  kind_eq : ∀ i, kind (embedding i) = P.kind i
  payload_eq : embedding o = p
  defect_le : ∀ e, (P.relation e).defect (x ∘ embedding) ≤ D e
  raw_bound : value ≤ S.phi z ((typePartition kind).mass x) -
    (∑ e, S.moduleWeight z e * D e) / 2 + κ * (x p)^3

namespace Witness

variable {P : SaturatedPresentation S Core Components} {o : Core}
  {kind : Data → Kinds} {p : Data} {z : Roots → ℝ} {x : Data → ℝ}
  {κ value : ℝ} {D : Modules → ℝ}
  (C : Witness P o kind p z x κ value D)

noncomputable def weights : Coord Roots Core Kinds → ℝ :=
  CoreReservoirComparison.weights kind P.kind C.embedding z x

theorem probability (hp : ProbabilityWeights (Sum.elim z x)) : ProbabilityWeights C.weights :=
  CoreReservoirComparison.weights_probability kind P.kind C.embedding C.embedding.injective
    C.kind_eq z x hp

theorem root_eq : root C.weights = z := rfl
theorem core_eq : core C.weights = x ∘ C.embedding := rfl
theorem payload_weight : core C.weights o = x p := by
  change x (C.embedding o) = x p
  rw [C.payload_eq]

theorem aggregate_eq : aggregate P.kind C.weights = (typePartition kind).mass x :=
  CoreReservoirComparison.aggregate_weights kind P.kind C.embedding z x

theorem reservoir_eq (A : Kinds) :
    reservoir C.weights A = (typePartition kind).mass x A -
      (typePartition P.kind).mass (x ∘ C.embedding) A := rfl

theorem score_le (hz : ∀ r, 0 ≤ z r) : value ≤ score P o κ C.weights := by
  apply CoreReservoirComparison.score_le_completed P o kind C.embedding z x hz D κ value C.defect_le
  simpa only [C.payload_eq] using C.raw_bound

theorem defect_excess_le_deficit (F γ : ℝ) (hZ : ∀ e, 2 * γ ≤ S.moduleWeight z e)
    (hF : score P o κ C.weights ≤ F) :
    γ * (∑ e, (D e - (P.relation e).defect (x ∘ C.embedding))) ≤ F - value := by
  apply CoreReservoirComparison.defect_excess_le_deficit P o kind C.embedding z x D κ value F γ
    C.defect_le hZ _ hF
  simpa only [C.payload_eq] using C.raw_bound

theorem coefficient_gap_le_deficit (ℓ F : ℝ) (hz : ∀ r, 0 ≤ z r)
    (hF : score P o ℓ C.weights ≤ F) :
    (ℓ - κ) * (x p)^3 ≤ F - value := by
  have hs := C.score_le hz
  have heq : score P o ℓ C.weights - score P o κ C.weights = (ℓ - κ) * (x p)^3 := by
    unfold score
    rw [C.payload_weight]
    ring
  linarith

end Witness

end TuranUniversality.StructuralThree.ActualCoreComparison
