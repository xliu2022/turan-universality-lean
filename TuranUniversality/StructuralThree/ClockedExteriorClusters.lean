module

public import TuranUniversality.StructuralThree.ActualExteriorClusters
public import TuranUniversality.StructuralThree.ClockedZeroTriples

@[expose] public section

/-! # Near-extremal original exterior partitions for the fixed compiler

Every original near-extremal legal rooted graph admits the class map
`ActualExteriorClusters.classOf`. Its literal nonadjacency relation is
within vanishing weighted pair discrepancy of equality of those classes.
No reduction, coveredness, saturation, or atom lower bound is assumed.
-/

namespace TuranUniversality.StructuralThree.ClockedExteriorClusters

open scoped Topology Classical
open Filter TuranUniversality.Computation ClockedFixedParameters ClockedCompletedUpper

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

universe u v
variable (p : Parameters) (β : BinaryWord) (F : ℝ) (hmacro : p.scalar.macroMaximum ≤ F)
  (hbound : DecoratedUpperBound.{u} p β F)

include hmacro hbound in
theorem error_le_deficit {Data : Type u} [Fintype Data] [DecidableEq Data]
    (H : RGraph (p.Roots ⊕ Data) 3) (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
    (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)
    (hnear : F-ClockedUnifiedRawMargins.tolerance p ≤ H.edgePolynomial x)
    (ε : ℝ) (hε : 0 < ε) :
    ActualExteriorClusters.error H x ≤
      2 * ε + 3 * (2 * (F-H.edgePolynomial x) / ClockedZeroTriples.rootFloor p) / ε ^ 2 := by
  have hD := ClockedZeroTriples.deficit_bound_of_near p β F hmacro hbound H hH x hx hnear
  have hd := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hD (by norm_num : (0 : ℝ) ≤ 3)) (sq_nonneg ε)
  have he := ActualExteriorClusters.error_le H x hx ε hε
  linarith

variable {I : Type v} {Data : I → Type u}
  [∀ i,Fintype (Data i)] [∀ i,DecidableEq (Data i)]
  (H : ∀ i,RGraph (p.Roots ⊕ Data i) 3)
  (hH : ∀ i,RootedGraphPatterns.Free (p.rootedFamily β) (H i))
  (x : ∀ i,p.Roots ⊕ Data i → ℝ) (hx : ∀ i,ProbabilityWeights (x i))

include hmacro hbound hH hx in
theorem error_tendsto_zero (l : Filter I)
    (hscore : Tendsto (fun i => (H i).edgePolynomial (x i)) l (𝓝 F)) :
    Tendsto (fun i => ActualExteriorClusters.error (H i) (x i)) l (𝓝 0) :=
  ActualExteriorClusters.error_tendsto_zero H x hx l
    (ClockedZeroTriples.nontransitiveMass_tendsto_zero p β F hmacro hbound H hH x hx l hscore)

include hH hx in
theorem error_tendsto_zero_at_density (A : History p β) (l : Filter I)
    (hscore : Tendsto (fun i => (H i).edgePolynomial (x i)) l
      (𝓝 (ClockedClosedCore.densityScore p β))) :
    Tendsto (fun i => ActualExteriorClusters.error (H i) (x i)) l (𝓝 0) :=
  ActualExteriorClusters.error_tendsto_zero H x hx l
    (ClockedZeroTriples.nontransitiveMass_tendsto_zero_at_density p β H hH x hx A l hscore)

end TuranUniversality.StructuralThree.ClockedExteriorClusters
