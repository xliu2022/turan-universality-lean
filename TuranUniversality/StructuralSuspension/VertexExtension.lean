module

public import TuranUniversality.StructuralSuspension.FiniteExtension
public import TuranUniversality.StructuralSuspension.CanonicalFamily
public import TuranUniversality.StructuralSuspension.DeletedPresentation
public import TuranUniversality.StructuralSuspension.UniformReplacement
public import TuranUniversality.Stability.OneVertexDegree

@[expose] public section

/-! # Genuine one-vertex extendability of the direct canonical family

The minimum-degree hypothesis supplies a common replacement frame in the
actual deleted graph. All failed roles of the new vertex then give a small
noncanonical induced subgraph, contradicting ordinary output-family
avoidance. Both the frame threshold and the finite failure certificates
have been proved independently; neither is an input to the final theorem.
-/

namespace TuranUniversality.StructuralSuspension

open Partition Stability

universe u

/-- Finite extension from the concrete common-frame threshold. The cutoff
is precisely the bound of the retained actual obstruction. -/
theorem vertexExtendable_of_uniform_commonFrames
    (F : Finset (FiniteGraph 3)) (s d M : ℕ)
    (h1 : 1 ≤ d) (hF : ∀ A ∈ F, A.2.edges.card ≤ d)
    (hM : extensionCutoff s d ≤ M) (a : ℝ) (ha : 0 < a)
    (hframes : ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
      UniformCommonFrames.{u} F s
        ((s + 3) * extensionWitnessBound s d)
        ((s + 3) * extensionWitnessBound s d) (a - ε) N) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ N : ℕ,
      VertexExtendable.{u}
        (fun {_} _ _ G => familyFree (canonicalFamily F s M) G)
        (fun {_} _ _ G => Canonical F G) (a - ζ) N := by
  classical
  obtain ⟨ε, hε, Nf, hframes⟩ := hframes
  let δ : ℝ := min ε (a / 2)
  have hδ : 0 < δ := lt_min hε (half_pos ha)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδa : δ ≤ a / 2 := min_le_right _ _
  have haδ : 0 < a - δ := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / δ)
  let N := max (Nf + 1) (k + 2)
  refine ⟨δ / 2, half_pos hδ, N, ?_⟩
  intro V _ _ H hfree hN hmin v hcanonical
  have hn : 2 ≤ Fintype.card V := by
    have h := (le_max_right _ _).trans hN
    omega
  have hNf : Nf ≤ Fintype.card ↥(Finset.univ.erase v : Finset V) := by
    have h := (le_max_left _ _).trans hN
    simp only [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ]
    omega
  have hscale : 1 ≤ (δ / 2) * Fintype.card V := by
    have hkN : k ≤ Fintype.card V := by
      have h := (le_max_right _ _).trans hN
      omega
    have hkNR : (k : ℝ) ≤ Fintype.card V := by exact_mod_cast hkN
    have hkδ := (div_lt_iff₀ hδ).mp hk
    have hmul := mul_le_mul_of_nonneg_right hkNR hδ.le
    nlinarith
  have hminOld : MinimumDegree (H.induced (Finset.univ.erase v)) (a - δ) := by
    have h := hmin.induced_erase (by omega)
      (by linarith : 0 ≤ a - δ / 2 - δ / 2) hscale v
    convert h using 1; ring
  have hD : (Finset.univ.erase v : Finset V).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    omega
  obtain ⟨θD, hθD⟩ := hcanonical
  obtain ⟨θ, hθ, hag⟩ := exists_retained_presentation_extension
    F H (Finset.univ.erase v) hD θD hθD
  by_contra hbad
  have haway : ∀ e ∈ (H.keepVertices (Finset.univ.erase v)).edges, v ∉ e := by
    intro e he hv
    exact (Finset.mem_erase.mp (((H.mem_keepVertices _ e).mp he).2 hv)).1 rfl
  have hincident : ∀ x, x ≠ v → θ x = .inr () →
      ∃ e ∈ (H.keepVertices (Finset.univ.erase v)).edges, x ∈ e := by
    intro x hx _
    exact incident_keepVertices_erase H v
      (fun y => incident_edge_of_minimumDegree haδ hminOld y) hx
  obtain ⟨Y, hvY, hY, hfail⟩ := exists_extension_obstruction_support
    F (H.keepVertices (Finset.univ.erase v)) H θ hθ
    (H.keepVertices_subset _) v haway hincident d h1 hF hbad
  obtain ⟨f, hf⟩ := hframes (H.induced (Finset.univ.erase v)) θD hθD hNf
    (hminOld.mono (by linarith))
    (retainedSet (Finset.univ.erase v) Y) (retainedSet (Finset.univ.erase v) Y)
    ((retainedSet_card_le _ _).trans hY) ((retainedSet_card_le _ _).trans hY)
  obtain ⟨hsmall, hnoncan⟩ := hfail (Subtype.val ∘ f)
    (commonFrame_of_induced_erase H v θD θ hag Y hvY f hf)
  exact hnoncan (canonical_induced_of_familyFree F s M H hfree _ (hsmall.trans hM))

/-- Actual one-vertex extendability at the suspension optimum. The only
analytic assumption is the supplied strict lower bound for the inner
Turán density; common frames and all local role witnesses are discharged. -/
theorem canonicalFamily_vertexExtendable
    (F : Finset (FiniteGraph 3)) (s d M : ℕ)
    (h1 : 1 ≤ d) (hF : ∀ A ∈ F, A.2.edges.card ≤ d)
    (hM : extensionCutoff s d ≤ M)
    {μ₀ : ℝ} (hμ₀ : (3 : ℝ) / 4 < μ₀) (hμ : μ₀ ≤ familyTuranDensity F) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ N : ℕ,
      VertexExtendable.{u}
        (fun {_} _ _ G => familyFree (canonicalFamily F s M) G)
        (fun {_} _ _ G => Canonical F G)
        ((s + 3 : ℝ) * (MassConvergence.cap s * (familyTuranDensity F / 6)) - ζ) N := by
  apply vertexExtendable_of_uniform_commonFrames F s d M h1 hF hM
  · have hμpos : 0 < familyTuranDensity F := by linarith
    exact mul_pos (by positivity) (MassConvergence.cap_mul_pos s (by positivity))
  · exact uniform_commonFrames F s _ _ hμ₀ hμ

end TuranUniversality.StructuralSuspension
