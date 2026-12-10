module

public import TuranUniversality.StructuralThree.PartialRootedWeights
public import TuranUniversality.StructuralThree.RootedCanonicalClass
public import TuranUniversality.StructuralThree.RootedCompleteCompiler

@[expose] public section

/-! # Actual weighted reduction from the ordinary canonical class

An ordinary canonical graph maps to a finite graph admitting a legal partial
rooting. Summing weights in the homomorphism fibers cannot lower the edge
polynomial. Classifying those ordinary vertices as roots or data then preserves
the polynomial exactly, with zero weight at every unused root label.

For the complete supplied positive grammar, this feeds the actual normalized
rooted reducer. The result is a genuine normalized reduced graph, with no more
ordinary quotient vertices than the input. A terminal bound therefore applies
to every canonical weighted graph. Its numerical value remains a separate
extremal argument.
-/

namespace TuranUniversality.StructuralThree.RootedCanonicalReduction

open PartialRootedPresentations RootedCanonicalClass RootedGraphSplit DecodedGuardedPatterns

universe u v w t s
variable {Roots : Type u} {V : Type v} {DType : Type w} {Kind : Type t} {Block : Type s}
  [Fintype Roots] [DecidableEq Roots] [DecidableEq V] [Fintype V]
  [DecidableEq DType] [Fintype DType]

/-- A bounded ordinary quotient, its exact legal partial-root presentation,
and actual probability weights whose score dominates the original score. -/
theorem exists_rooted_presentation (F : Finset (RootedGraphPatterns.Packed Roots))
    (G : RGraph V 3) (hG : Canonical F G) (x : V → ℝ) (hx : ProbabilityWeights x) :
    ∃ (D : FiniteGraph 3) (μ : Rooting Roots (Fin D.1))
      (y : Roots ⊕ Data μ → ℝ),
      D.1 ≤ Fintype.card V ∧
      RootedGraphPatterns.Free F (graph D.2 μ) ∧ ProbabilityWeights y ∧
      (∀ a, μ.val a = none → y (Sum.inl a) = 0) ∧
      G.edgePolynomial x ≤ (graph D.2 μ).edgePolynomial y := by
  obtain ⟨D, hD, hlegal, f, hf⟩ := hG.exists_bounded_target
  obtain ⟨μ, hμ⟩ := (admits_iff F D.2).mp hlegal
  let y := Density.pushforwardWeight f x
  have hy : ProbabilityWeights y := Density.pushforwardWeight_probability f x hx
  refine ⟨D, μ, PartialRootedWeights.weights μ y, hD, hμ,
    PartialRootedWeights.probability μ y hy,
    fun a ha => PartialRootedWeights.weights_unassigned μ y a ha, ?_⟩
  rw [PartialRootedWeights.edgePolynomial_weights]
  exact G.edgePolynomial_le_pushforward D.2 f hf x hx.1

/-- The same bounded legal presentation dominates every finite weighted
homomorphism density. The partial-root step itself is an exact equality;
the only inequality comes from the ordinary homomorphism to the quotient. -/
theorem exists_rooted_presentation_profiles (F : Finset (RootedGraphPatterns.Packed Roots))
    (G : RGraph V 3) (hG : Canonical F G) (x : V → ℝ) (hx : ProbabilityWeights x) :
    ∃ (D : FiniteGraph 3) (μ : Rooting Roots (Fin D.1))
      (y : Roots ⊕ Data μ → ℝ),
      D.1 ≤ Fintype.card V ∧
      RootedGraphPatterns.Free F (graph D.2 μ) ∧ ProbabilityWeights y ∧
      (∀ a, μ.val a = none → y (Sum.inl a) = 0) ∧
      ∀ (m : ℕ) (A : RGraph (Fin m) 3),
        A.weightedHomDensity G x ≤ A.weightedHomDensity (graph D.2 μ) y := by
  obtain ⟨D, hD, hlegal, f, hf⟩ := hG.exists_bounded_target
  obtain ⟨μ, hμ⟩ := (admits_iff F D.2).mp hlegal
  let y := Density.pushforwardWeight f x
  have hy : ProbabilityWeights y := Density.pushforwardWeight_probability f x hx
  refine ⟨D, μ, PartialRootedWeights.weights μ y, hD, hμ,
    PartialRootedWeights.probability μ y hy,
    fun a ha => PartialRootedWeights.weights_unassigned μ y a ha, ?_⟩
  intro m A
  rw [PartialRootedWeights.weightedHomDensity_weights]
  exact A.weightedHomDensity_le_pushforward G D.2 f hf x hx.1

/-- An actual rooted score bound applies to the entire ordinary canonical
closure. Only finite data carriers are needed in the bound. -/
theorem score_le_of_rooted_bound (F : Finset (RootedGraphPatterns.Packed Roots))
    (G : RGraph V 3) (hG : Canonical F G) (x : V → ℝ) (hx : ProbabilityWeights x)
    (B : ℝ)
    (hB : ∀ (Data : Type) [Fintype Data] [DecidableEq Data]
      (H : RGraph (Roots ⊕ Data) 3) (y : Roots ⊕ Data → ℝ),
      RootedGraphPatterns.Free F H → ProbabilityWeights y → H.edgePolynomial y ≤ B) :
    G.edgePolynomial x ≤ B := by
  obtain ⟨D, μ, y, _, hf, hy, _, hscore⟩ := exists_rooted_presentation F G hG x hx
  exact hscore.trans (hB (Data μ) (graph D.2 μ) y hf hy)

theorem lagrangian_le_of_rooted_bound (F : Finset (RootedGraphPatterns.Packed Roots))
    (G : RGraph V 3) (hG : Canonical F G) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ (Data : Type) [Fintype Data] [DecidableEq Data]
      (H : RGraph (Roots ⊕ Data) 3) (y : Roots ⊕ Data → ℝ),
      RootedGraphPatterns.Free F H → ProbabilityWeights y → H.edgePolynomial y ≤ B) :
    G.lagrangian ≤ 6 * B := by
  apply (G.lagrangian_le_iff (mul_nonneg (by norm_num) hB0)).mpr
  intro x hx
  rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num]
  exact mul_le_mul_of_nonneg_left (score_le_of_rooted_bound F G hG x hx B hB)
    (show (0 : ℝ) ≤ 6 by norm_num)

variable [Fintype Kind] [DecidableEq Kind] [DecidableEq Block]

/-- The terminal properties involve only the output graph and its own
actual inner endpoints, not an externally supplied endpoint set. -/
def NormalizedReduced (F : Finset (RootedGraphPatterns.Packed Roots))
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (K : RGraph (Roots ⊕ DType) 3) (z : Roots ⊕ DType → ℝ) : Prop :=
  RootedGraphPatterns.Free F K ∧
  ActualCodeCompletion.graph E (outer K) = outer K ∧
  RootBlockUnion.graph block (outer K) = outer K ∧ ProbabilityWeights z ∧
  ((innerMass ((endpointData K).image Sum.inr) z = 0 ∧
      FiniteDecoratedReduction.Reduced (outer K) RootedRandomReduction.dataVertices z) ∨
    ∃ p ∈ endpointData K,
      FiniteDecoratedReduction.Reduced (outer K) RootedRandomReduction.dataVertices
        (RandomClone.weights z ((endpointData K).image Sum.inr) (Sum.inr p)))

/-- Re-express the complete reducer's certificate using the output graph's
own endpoints, while retaining its exact inner graph and root weights. -/
theorem exists_normalized_reduced {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (H : RGraph (Roots ⊕ DType) 3)
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (hfree : RootedGraphPatterns.Free (RootedCompleteCompiler.family P E payload block L) H)
    (x : Roots ⊕ DType → ℝ) (hx : ProbabilityWeights x) :
    ∃ (K : RGraph (Roots ⊕ DType) 3) (z : Roots ⊕ DType → ℝ),
      inner K = inner H ∧
      NormalizedReduced (RootedCompleteCompiler.family P E payload block L) E block K z ∧
      (∀ a, z (Sum.inl a) = x (Sum.inl a)) ∧
      (innerMass ((endpointData H).image Sum.inr) z ≠ 0 →
        innerWeights ((endpointData H).image Sum.inr) z =
          innerWeights ((endpointData H).image Sum.inr) x) ∧
      H.edgePolynomial x ≤ K.edgePolynomial z := by
  obtain ⟨K, z, hi, hf, _, hc, hb, hz, hroot, hnorm, hred, hscore⟩ :=
    RootedCompleteCompiler.exists_normalized_reduction P E payload block L H hpos hfree x hx
  have hend : endpointData K = endpointData H :=
    congrArg (fun J : RGraph (Roots ⊕ DType) 3 => (InnerEndpoints.endpoints J).toRight) hi
  exact ⟨K, z, hi, ⟨hf, hc, hb, hz, by simpa only [hend] using hred⟩,
    hroot, hnorm, hscore⟩

/-- A canonical input now reaches the actual normalized reduced graph
stage. The ordinary quotient has at most the original number of vertices;
its inner graph is kept, and missing named roots keep weight zero. -/
theorem exists_normalized_reduced_of_canonical {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G : RGraph V 3)
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (hG : Canonical (RootedCompleteCompiler.family P E payload block L) G)
    (x : V → ℝ) (hx : ProbabilityWeights x) :
    ∃ (D : FiniteGraph 3) (μ : Rooting Roots (Fin D.1))
      (K : RGraph (Roots ⊕ Data μ) 3) (z : Roots ⊕ Data μ → ℝ),
      D.1 ≤ Fintype.card V ∧
      RootedGraphPatterns.Free (RootedCompleteCompiler.family P E payload block L) (graph D.2 μ) ∧
      inner K = inner (graph D.2 μ) ∧
      NormalizedReduced (RootedCompleteCompiler.family P E payload block L) E block K z ∧
      (∀ a, μ.val a = none → z (Sum.inl a) = 0) ∧
      G.edgePolynomial x ≤ K.edgePolynomial z := by
  obtain ⟨D, μ, y, hD, hf, hy, hzero, hscore⟩ :=
    exists_rooted_presentation (RootedCompleteCompiler.family P E payload block L) G hG x hx
  obtain ⟨K, z, hi, hnormal, hroot, _, hfinal⟩ :=
    exists_normalized_reduced P E payload block L (graph D.2 μ) hpos hf y hy
  exact ⟨D, μ, K, z, hD, hf, hi, hnormal,
    fun a ha => (hroot a).trans (hzero a ha), hscore.trans hfinal⟩

/-- A genuine terminal estimate transfers through ordinary homomorphism,
exact partial rooting, and the full score-nondecreasing normalized reducer. -/
theorem score_le_of_normalized_reduced_bound {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G : RGraph V 3)
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (hG : Canonical (RootedCompleteCompiler.family P E payload block L) G)
    (x : V → ℝ) (hx : ProbabilityWeights x) (B : ℝ)
    (hB : ∀ (Data : Type) [Fintype Data] [DecidableEq Data]
      (K : RGraph (Roots ⊕ Data) 3) (z : Roots ⊕ Data → ℝ),
      NormalizedReduced (RootedCompleteCompiler.family P E payload block L) E block K z →
        K.edgePolynomial z ≤ B) :
    G.edgePolynomial x ≤ B := by
  obtain ⟨D, μ, K, z, _, _, _, hN, _, hscore⟩ :=
    exists_normalized_reduced_of_canonical P E payload block L G hpos hG x hx
  exact hscore.trans (hB (Data μ) K z hN)

theorem lagrangian_le_of_normalized_reduced_bound {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G : RGraph V 3)
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (hG : Canonical (RootedCompleteCompiler.family P E payload block L) G)
    (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ (Data : Type) [Fintype Data] [DecidableEq Data]
      (K : RGraph (Roots ⊕ Data) 3) (z : Roots ⊕ Data → ℝ),
      NormalizedReduced (RootedCompleteCompiler.family P E payload block L) E block K z →
        K.edgePolynomial z ≤ B) :
    G.lagrangian ≤ 6 * B := by
  apply (G.lagrangian_le_iff (mul_nonneg (by norm_num) hB0)).mpr
  intro x hx
  rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num]
  exact mul_le_mul_of_nonneg_left
    (score_le_of_normalized_reduced_bound P E payload block L G hpos hG x hx B hB)
    (show (0 : ℝ) ≤ 6 by norm_num)

end TuranUniversality.StructuralThree.RootedCanonicalReduction
