module

public import TuranUniversality.StructuralSuspension.Parameters
public import TuranUniversality.StructuralSuspension.VertexExtension
public import TuranUniversality.StructuralSuspension.SymmetrizedCanonical
public import TuranUniversality.StructuralSuspension.FreePolynomialBound
public import TuranUniversality.Stability.NearExtremal

@[expose] public section

/-! # Degree stability of the actual structural-suspension output family

Every hypothesis of the existing finite symmetrization/vertex-extension
theorem is supplied by a proved fact about the explicit output family.
In particular, neither vertex extendability nor a global density bound
is an input. Near-extremal ordinary graphs then lose only a vanishing
proportion of vertices before reaching a canonical induced subgraph.
-/

open Filter Topology

namespace TuranUniversality.StructuralSuspension

open Stability

universe u v

def freeClass (F : Finset (FiniteGraph 3)) (s : ℕ) : GraphClass.{u} (s + 3) :=
  fun {_} _ _ G => familyFree (outputFamily F s) G

def canonicalClass (F : Finset (FiniteGraph 3)) (s : ℕ) : GraphClass.{u} (s + 3) :=
  fun {_} _ _ G => Canonical F G

theorem freeClass_homClosed (F : Finset (FiniteGraph 3)) (s : ℕ) :
    HomClosed (freeClass.{u} F s) := by
  intro V W _ _ _ _ G H f hf hH
  exact canonicalFamily_free_of_hom F s (outputCutoff F s) G H hf hH

theorem canonicalClass_embeddingClosed (F : Finset (FiniteGraph 3)) (s : ℕ) :
    EmbeddingClosed (canonicalClass.{u} F s) := by
  intro V W _ _ _ _ G H f hf hH
  exact hH.of_embedding hf

theorem freeClass_polynomialBound (F : Finset (FiniteGraph 3)) (s : ℕ)
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty) :
    PolynomialBound (freeClass.{u} F s) (optimum F s) := by
  intro V _ _ G hG x hx
  exact canonicalFamily_free_polynomial_cap F s _ hedges
    (pairCutoff_le_outputCutoff F s) G hG x hx

theorem symmetrized_stable (F : Finset (FiniteGraph 3)) (s : ℕ)
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty) (Λ ε : ℝ) (N : ℕ) :
    SymmetrizedStable (freeClass.{u} F s) (canonicalClass F s) Λ ε N := by
  intro V _ _ G hG _ _ hsymm
  exact canonical_of_symmetrized_free F s _ hedges
    (pairCutoff_le_outputCutoff F s) G hG hsymm

theorem output_vertexExtendable (F : Finset (FiniteGraph 3)) (s : ℕ)
    {μ₀ : ℝ} (hμ₀ : (3 : ℝ) / 4 < μ₀) (hμ : μ₀ ≤ familyTuranDensity F) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ N : ℕ,
      VertexExtendable (freeClass.{u} F s) (canonicalClass F s)
        ((s + 3 : ℝ) * optimum F s - ζ) N :=
  canonicalFamily_vertexExtendable F s (Partition.failureEdgeBound F) _
    (Partition.one_le_failureEdgeBound F)
    (fun _ hA => Partition.edges_card_le_failureEdgeBound F hA)
    (extensionCutoff_le_outputCutoff F s) hμ₀ hμ

/-- Full finite degree stability, with all structural inputs discharged. -/
theorem degree_stable (F : Finset (FiniteGraph 3)) (s : ℕ)
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty)
    {μ₀ : ℝ} (hμ₀ : (3 : ℝ) / 4 < μ₀) (hμ : μ₀ ≤ familyTuranDensity F) :
    DegreeStable (freeClass.{u} F s) (canonicalClass F s) (optimum F s) := by
  apply degreeStable_of_symmetrized_vertexExtendable _ _ (by omega)
    (freeClass_homClosed F s) (canonicalClass_embeddingClosed F s)
    (optimum_pos F s (by linarith)) (freeClass_polynomialBound F s hedges)
  · exact ⟨1, zero_lt_one, 0, symmetrized_stable F s hedges _ 1 0⟩
  · simpa only [Nat.cast_add, Nat.cast_ofNat] using output_vertexExtendable F s hμ₀ hμ

/-- The actual low-degree set has vanishing relative order, and deleting
it leaves a nonempty canonical induced graph eventually. -/
theorem eventually_canonical_induced (F : Finset (FiniteGraph 3)) (s : ℕ)
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty)
    {μ₀ : ℝ} (hμ₀ : (3 : ℝ) / 4 < μ₀) (hμ : μ₀ ≤ familyTuranDensity F)
    {I : Type v} {V : I → Type u}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    (G : ∀ i, RGraph (V i) (s + 3))
    (hG : ∀ i, familyFree (outputFamily F s) (G i))
    (hn : ∀ i, 0 < Fintype.card (V i)) (l : Filter I)
    (hsize : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hlim : Tendsto (fun i => ((G i).edges.card : ℝ) /
      (Fintype.card (V i) : ℝ) ^ (s + 3)) l (𝓝 (optimum F s))) :
    ∃ δ : ℝ, 0 < δ ∧
      Tendsto (fun i => (((G i).lowDegreeSet (optimum F s) δ).card : ℝ) /
        Fintype.card (V i)) l (𝓝 0) ∧
      ∀ᶠ i in l, 0 < (goodVertices (G i) (optimum F s) δ).card ∧
        Canonical F ((G i).induced (goodVertices (G i) (optimum F s) δ)) :=
  eventually_good_induced_of_degreeStable (freeClass F s) (canonicalClass F s)
    (by omega) (freeClass_homClosed F s) (optimum_pos F s (by linarith))
    (freeClass_polynomialBound F s hedges) (degree_stable F s hedges hμ₀ hμ)
    G hG hn l hsize hlim

end TuranUniversality.StructuralSuspension
