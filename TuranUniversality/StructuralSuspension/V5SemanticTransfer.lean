module

public import TuranUniversality.StructuralSuspension.ExactPhaseTransfer
public import TuranUniversality.StructuralSuspension.DensityBounds

@[expose] public section

/-!
# All semantic V5 conclusions transfer from rank three to every higher rank

The base input consists of a three-uniform family with a fixed algebraic
threshold above three quarters, the prescribed actual edit stability on
nonhalting inputs, and exact compact phases on halting inputs. These are
explicit remaining obligations for the three-uniform construction.

The theorem produces the literal finite output family `outputFamily`, the
fixed suspended pattern and proportions, a fixed algebraic threshold, and
the exact individual test coordinates. It does not assume any of those
conclusions at the output rank. Coded computability and primitive
recursiveness are separate from this semantic transfer theorem.
-/

namespace TuranUniversality.StructuralSuspension

open Registry.Structural Registry.StructuralV5 SuspensionProfiles

/-- Once the stated three-uniform base data are proved, the complete
semantic specification is proved for the actual family in rank `s+3`.
The input does not separately assume singleton extremal-space classification:
that conclusion is derived from its original-vertex edit stability. -/
theorem familyRankSpecification_suspension
    (inner : Computation.BinaryWord → Effective.GraphCode)
    (F : Computation.BinaryWord → Finset (FiniteGraph 3))
    (hedges : ∀ β, ∀ A ∈ F β, A.2.edges.Nonempty)
    (θ : ℝ) (hθ : (3 : ℝ)/4 < θ) (hθone : θ < 1) (hθalg : IsAlgebraic ℚ θ)
    {k : ℕ} (hk : 0 < k) (P : FiniteRolePattern (Fin k) 3) (z : Fin k → ℝ)
    (d : ℕ → Fin k → ℕ) (hz : ProbabilityWeights z) (hd : BalancedCounts z d)
    (A B : FiniteGraph 3)
    (hA : A.2.NoExactTransversal) (hAno : Uniformity.NoIsolates A.2)
    (hB : B.2.NoExactTransversal) (hBno : Uniformity.NoIsolates B.2)
    (horder : A.1 = B.1)
    (hbase : ∀ β,
      (¬ Computation.WordHalts β →
        familyTuranDensity (F β) = θ ∧ StableWithPattern (F β) P d ∧
          P.profile z A = 0 ∧ P.profile z B = 0) ∧
      (Computation.WordHalts β →
        θ < familyTuranDensity (F β) ∧
          ExactTwoPhases (F β) (Effective.decodeGraphCode (inner β)) A B))
    (s : ℕ) :
    FamilyRankSpecification (s+3) inner (fun β => outputFamily (F β) s) := by
  have hθpos : 0 < θ := (by norm_num : (0 : ℝ) < 3/4).trans hθ
  have hμ (β : Computation.BinaryWord) : θ ≤ familyTuranDensity (F β) := by
    by_cases hh : Computation.WordHalts β
    · exact ((hbase β).2 hh).1.le
    · exact le_of_eq ((hbase β).1 hh).1.symm
  unfold FamilyRankSpecification
  refine ⟨densityFactor s * θ, s+k, numberedSuspension P s,
    numberedSuspensionWeight s z, numberedSuspensionCounts s z hz,
    suspensionTest s A, suspensionTest s B,
    mul_pos (densityFactor_pos s) hθpos, ?_,
    (densityFactor_isAlgebraic s).mul hθalg, by omega,
    numberedSuspensionWeight_probability s z hz,
    numberedSuspensionCounts_balanced s z hz, ?_⟩
  · calc
      densityFactor s * θ < densityFactor s * 1 :=
        mul_lt_mul_of_pos_left hθone (densityFactor_pos s)
      _ = densityFactor s := mul_one _
      _ ≤ 1 := densityFactor_le_one s
  · intro β
    dsimp only
    constructor
    · intro hnonhalt
      obtain ⟨hvalue, hstable, hzeroA, hzeroB⟩ := (hbase β).1 hnonhalt
      have hprofiles := (stableProfile_suspension_identification (F β) s (hedges β)
        hθ (hμ β) P z d hz hd hstable).2
      have hzeros := stableProfile_zero_coordinates_suspension (F β) s (hedges β)
        hθ (hμ β) P z d hz hd hstable A B hA hAno hB hBno hzeroA hzeroB
      refine ⟨?_, hprofiles, hzeros.1, hzeros.2,
        stableWithPattern_suspension (F β) s (hedges β) hθ (hμ β) P z d hz hd hstable⟩
      rw [outputFamily_density_factor (F β) (hedges β) s, hvalue]
    · intro hhalt
      obtain ⟨hvalue, hphases⟩ := (hbase β).2 hhalt
      refine ⟨?_, exactTwoPhases_suspension (F β) s (hedges β) hθ (hμ β)
        (Effective.decodeGraphCode (inner β)) A B hA hAno hB hBno horder hphases⟩
      rw [outputFamily_density_factor (F β) (hedges β) s]
      exact mul_lt_mul_of_pos_left hvalue (densityFactor_pos s)

end TuranUniversality.StructuralSuspension
