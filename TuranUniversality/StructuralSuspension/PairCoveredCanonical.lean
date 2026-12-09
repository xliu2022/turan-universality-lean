module

public import TuranUniversality.StructuralSuspension.AdmissibleCanonical
public import TuranUniversality.StructuralSuspension.FamilyObstruction
public import TuranUniversality.StructuralSuspension.CanonicalFamily
public import TuranUniversality.Uniformity.Extensions

@[expose] public section

/-! # Pair-covered free graphs have canonical presentations

The actual bounded obstruction basis for common-core admissibility is
converted to the direct family of bounded noncanonical graphs. For each
basis member, every pair-covering extension is noncanonical: a presentation
of the extension would map its pair-covered core injectively into an actual
suspension, making that core admissible.

The covering extensions are retained as ordinary embedded subgraphs of a
pair-covered host. Their explicit order bound supplies a sufficient cutoff
for the direct canonical family. No homomorphism-existence or size conclusion
is added as an assumption, and isolated input vertices are retained.
-/

namespace TuranUniversality

theorem Uniformity.extensionBound_mono (r : ℕ) {m n : ℕ} (h : m ≤ n) :
    Uniformity.extensionBound r m ≤ Uniformity.extensionBound r n := by
  exact Nat.add_le_add h (Nat.mul_le_mul_left (r - 2) (Nat.choose_le_choose 2 h))

namespace StructuralSuspension

universe u v
variable {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W]
  [Fintype V] [Fintype W] {s : ℕ}

/-- Pair coverage of the embedded core forces its collapse map to be
injective, even when the full extension is not pair-covered. -/
theorem admissibleFamily_of_extension_canonical
    {F : Finset (FiniteGraph 3)} {A : RGraph V (s + 3)}
    {E : RGraph W (s + 3)} (hext : Uniformity.IsExtension A E)
    (hE : Canonical F E) : AdmissibleFamily F A := by
  obtain ⟨θ, hθ⟩ := hE
  obtain ⟨f, hf⟩ := hext.core_embedding_of_hom hθ.hom
  exact (admissibleFamily_suspension F (Partition.projected E θ) hθ.free s).of_embedding hf

theorem not_canonical_of_nonadmissible_extension
    {F : Finset (FiniteGraph 3)} {A : RGraph V (s + 3)}
    {E : RGraph W (s + 3)} (hA : ¬ AdmissibleFamily F A)
    (hext : Uniformity.IsExtension A E) : ¬ Canonical F E :=
  fun hE => hA (admissibleFamily_of_extension_canonical hext hE)

/-- Every actual pair-covering extension of a bounded admissibility
obstruction belongs to the direct bounded canonical family. -/
theorem extension_mem_canonicalFamily_of_mem_basis
    (F : Finset (FiniteGraph 3)) (s M : ℕ)
    (hM : Uniformity.extensionBound (s + 3) (familyObstructionBound (s + 3) F) ≤ M)
    {A E : FiniteGraph (s + 3)} (hA : A ∈ admissibleFamilyBasis F (s + 3))
    (hE : E ∈ Uniformity.extensions A) : E ∈ canonicalFamily F s M := by
  obtain ⟨hAsize, hAbad⟩ := (mem_admissibleFamilyBasis F (s + 3) A).mp hA
  obtain ⟨hEsize, hext⟩ := (Uniformity.mem_extensions A E).mp hE
  refine (mem_canonicalFamily F s M E).mpr ⟨?_, ?_⟩
  · exact hEsize.trans ((Uniformity.extensionBound_mono (s + 3) hAsize).trans hM)
  · exact not_canonical_of_nonadmissible_extension hAbad hext

/-- Freeness from the direct family excludes the entire admissibility
basis in any pair-covered finite host. -/
theorem admissibleFamilyBasis_free_of_pairCovered_free
    (F : Finset (FiniteGraph 3)) (s M : ℕ)
    (hM : Uniformity.extensionBound (s + 3) (familyObstructionBound (s + 3) F) ≤ M)
    (G : RGraph V (s + 3)) (hfree : familyFree (canonicalFamily F s M) G)
    (hcov : G.CoversPairs) : familyFree (admissibleFamilyBasis F (s + 3)) G := by
  intro A hA ⟨f, hf⟩
  obtain ⟨E, hE, g, hg⟩ := Uniformity.exists_embedded_extension A G (by omega)
    (admissibleFamilyBasis_has_edges F (s + 3) hA) hcov hf
  exact hfree E (extension_mem_canonicalFamily_of_mem_basis F s M hM hA hE) ⟨g, hg⟩

/-- The finite obstruction theorem now gives one genuine common core,
whose full complement link avoids the entire input family. -/
theorem admissibleFamily_of_pairCovered_free
    (F : Finset (FiniteGraph 3)) (s M : ℕ)
    (hM : Uniformity.extensionBound (s + 3) (familyObstructionBound (s + 3) F) ≤ M)
    (G : RGraph V (s + 3)) (hfree : familyFree (canonicalFamily F s M) G)
    (hcov : G.CoversPairs) : AdmissibleFamily F G := by
  apply (admissibleFamilyBasis_spec_finite F (s + 3) (by omega) G).mpr
  exact admissibleFamilyBasis_free_of_pairCovered_free F s M hM G hfree hcov

/-- A sufficient explicit cutoff makes every pair-covered free graph
canonical, on an arbitrary finite vertex carrier. -/
theorem canonical_of_pairCovered_free
    (F : Finset (FiniteGraph 3)) (s M : ℕ)
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty)
    (hM : Uniformity.extensionBound (s + 3) (familyObstructionBound (s + 3) F) ≤ M)
    (G : RGraph V (s + 3)) (hfree : familyFree (canonicalFamily F s M) G)
    (hcov : G.CoversPairs) : Canonical F G :=
  (admissibleFamily_of_pairCovered_free F s M hM G hfree hcov).canonical hedges

theorem canonicalFamily_free_iff_canonical_of_pairCovered
    (F : Finset (FiniteGraph 3)) (s M : ℕ)
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty)
    (hM : Uniformity.extensionBound (s + 3) (familyObstructionBound (s + 3) F) ≤ M)
    (G : RGraph V (s + 3)) (hcov : G.CoversPairs) :
    familyFree (canonicalFamily F s M) G ↔ Canonical F G :=
  ⟨fun hfree => canonical_of_pairCovered_free F s M hedges hM G hfree hcov,
    fun hcan => hcan.familyFree M⟩

end StructuralSuspension
end TuranUniversality
