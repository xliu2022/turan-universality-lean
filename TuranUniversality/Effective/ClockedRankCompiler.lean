module

public import TuranUniversality.Effective.SuspensionFamilyCompiler
public import TuranUniversality.StructuralThree.ClockedBaselineProfile
public import TuranUniversality.StructuralSuspension.DensityBounds

@[expose] public section

/-! # The actual clocked construction in every rank

A single primitive-recursive compiler varies jointly with the rank and
the literal binary input.  At rank `s+3` it decodes exactly to the proved
structural suspension of the entire actual ordinary clocked family.
The fixed algebraic thresholds and both halting-density equivalences
therefore hold in every rank at least three.  Extremal classification and
edit stability are separate structural conclusions.
-/

namespace TuranUniversality.Effective.ClockedRankCompiler

open StructuralThree ClockedFixedParameters TuranUniversality.Computation

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 600000

theorem base_density_lower (p : Parameters) (β : BinaryWord) :
    p.theta ≤ familyTuranDensity (ClockedOrdinaryCompiler.family p β) := by
  rw [← p.baselineProfile_edge]
  exact SetFamily.edge_le_density_of_freeLimit _ p.baselineProfile (p.baselineProfile_free β)

theorem base_has_edges (p : Parameters) (β : BinaryWord) :
    ∀ A ∈ ClockedOrdinaryCompiler.family p β, A.2.edges.Nonempty := by
  intro A hA
  by_contra he
  have hz := SetFamily.turanDensity_eq_zero_of_edgeless
    (ClockedOrdinaryCompiler.family p β : Set (FiniteGraph 3)) hA
    (Finset.not_nonempty_iff_eq_empty.mp he)
  rw [SetFamily.turanDensity_finset] at hz
  have hb := base_density_lower p β
  have hp := p.theta_gt_three_quarters
  linarith

theorem base_nonhalting_density (p : Parameters) (β : BinaryWord) (hβ : ¬ WordHalts β) :
    familyTuranDensity (ClockedOrdinaryCompiler.family p β) = p.theta := by
  apply le_antisymm _ (base_density_lower p β)
  rw [ClockedOrdinaryCompiler.density_eq]
  exact ClockedWordHalting.density_le_of_not_wordHalts p.padding p.scalar p.modules
    (2*p.moduleHalf) (2*p.moduleHalf) p.thresholds β hβ

theorem base_halting_density_iff (p : Parameters) (β : BinaryWord) :
    p.theta < familyTuranDensity (ClockedOrdinaryCompiler.family p β) ↔ WordHalts β := by
  rw [ClockedOrdinaryCompiler.density_eq]
  exact ⟨ClockedWordHalting.wordHalts_of_density_gt p.padding p.scalar p.modules
    (2*p.moduleHalf) (2*p.moduleHalf) p.thresholds β,
    ClockedHaltingLower.density_gt_of_wordHalts p β⟩

theorem base_nonhalting_density_iff (p : Parameters) (β : BinaryWord) :
    familyTuranDensity (ClockedOrdinaryCompiler.family p β) = p.theta ↔ ¬ WordHalts β := by
  constructor
  · intro he hβ
    have hh := (base_halting_density_iff p β).mpr hβ
    rw [he] at hh
    exact lt_irrefl _ hh
  · exact base_nonhalting_density p β

noncomputable def compiler (p : Parameters) (r : ℕ) (β : BinaryWord) : List Uniform.Code :=
  if r < 3 then []
  else SuspensionFamilyCompiler.compiler (r-3) (ClockedOrdinaryCompiler.compiler p β)

theorem compiler_primrec (p : Parameters) : Primrec₂ (compiler p) :=
  Primrec.ite (Primrec.nat_lt.comp Primrec.fst (Primrec.const 3)) (Primrec.const [])
    (SuspensionFamilyCompiler.compiler_primrec.comp
      (Primrec.nat_sub.comp Primrec.fst (Primrec.const 3))
      ((ClockedOrdinaryCompiler.compiler_primrec p).comp Primrec.snd))

theorem compiler_computable (p : Parameters) : Computable₂ (compiler p) :=
  (compiler_primrec p).to_comp

theorem compiler_fixed_primrec (p : Parameters) (r : ℕ) : Primrec (compiler p r) :=
  (compiler_primrec p).comp (Primrec.const r) Primrec.id

noncomputable def family (p : Parameters) (r : ℕ) (β : BinaryWord) : Finset (FiniteGraph r) :=
  Uniform.decodeFamily r (compiler p r β)

theorem family_add (p : Parameters) (s : ℕ) (β : BinaryWord) :
    family p (s+3) β = StructuralSuspension.outputFamily (ClockedOrdinaryCompiler.family p β) s := by
  unfold family compiler
  rw [ite_eq_right (by omega),Nat.add_sub_cancel]
  exact SuspensionFamilyCompiler.compiler_decode s (ClockedOrdinaryCompiler.compiler p β)
    (base_has_edges p β)

noncomputable def theta (p : Parameters) (r : ℕ) : ℝ :=
  StructuralSuspension.densityFactor (r-3) * p.theta

@[simp] theorem theta_add (p : Parameters) (s : ℕ) :
    theta p (s+3) = StructuralSuspension.densityFactor s * p.theta := by
  simp only [theta,Nat.add_sub_cancel]

theorem theta_algebraic (p : Parameters) (r : ℕ) : IsAlgebraic ℚ (theta p r) :=
  (StructuralSuspension.densityFactor_isAlgebraic (r-3)).mul p.theta_algebraic

theorem theta_bounds (p : Parameters) (r : ℕ) : 0 < theta p r ∧ theta p r < 1 := by
  have hp : 0 < p.theta := (by norm_num : (0:ℝ) < 3/4).trans p.theta_gt_three_quarters
  have hpone : p.theta < 1 := by
    apply p.scalar.six_macroMaximum_lt_one
    have h := p.thresholds.ambiguity.reference_size
    have hm := p.thresholds.ambiguity.kinds_pos
    unfold referenceErrorConstant at h
    omega
  refine ⟨mul_pos (StructuralSuspension.densityFactor_pos _) hp,?_⟩
  calc
    theta p r < StructuralSuspension.densityFactor (r-3) * 1 :=
      mul_lt_mul_of_pos_left hpone (StructuralSuspension.densityFactor_pos _)
    _ = StructuralSuspension.densityFactor (r-3) := mul_one _
    _ ≤ 1 := StructuralSuspension.densityFactor_le_one _

theorem density_formula_add (p : Parameters) (s : ℕ) (β : BinaryWord) :
    familyTuranDensity (family p (s+3) β) =
      StructuralSuspension.densityFactor s * familyTuranDensity (ClockedOrdinaryCompiler.family p β) := by
  rw [family_add,StructuralSuspension.outputFamily_density_factor _ (base_has_edges p β)]

theorem nonhalting_density_iff_add (p : Parameters) (s : ℕ) (β : BinaryWord) :
    familyTuranDensity (family p (s+3) β) = theta p (s+3) ↔ ¬ WordHalts β := by
  rw [density_formula_add,theta_add]
  constructor
  · intro he
    exact (base_nonhalting_density_iff p β).mp
      (mul_left_cancel₀ (ne_of_gt (StructuralSuspension.densityFactor_pos s)) he)
  · intro hβ
    rw [(base_nonhalting_density_iff p β).mpr hβ]

theorem halting_density_iff_add (p : Parameters) (s : ℕ) (β : BinaryWord) :
    theta p (s+3) < familyTuranDensity (family p (s+3) β) ↔ WordHalts β := by
  rw [density_formula_add,theta_add,mul_lt_mul_iff_right₀ (StructuralSuspension.densityFactor_pos s)]
  exact base_halting_density_iff p β

theorem nonhalting_density_iff (p : Parameters) (r : ℕ) (hr : 3 ≤ r) (β : BinaryWord) :
    familyTuranDensity (family p r β) = theta p r ↔ ¬ WordHalts β := by
  have he : r = (r-3)+3 := by omega
  rw [he]
  exact nonhalting_density_iff_add p (r-3) β

theorem halting_density_iff (p : Parameters) (r : ℕ) (hr : 3 ≤ r) (β : BinaryWord) :
    theta p r < familyTuranDensity (family p r β) ↔ WordHalts β := by
  have he : r = (r-3)+3 := by omega
  rw [he]
  exact halting_density_iff_add p (r-3) β

/-- All numerical and effective conclusions are fully instantiated,
jointly across ranks. The full structural specification is not asserted. -/
theorem primitive_recursive_density_dichotomy :
    ∃ C : ℕ → BinaryWord → List Uniform.Code, ∃ τ : ℕ → ℝ,
      Primrec₂ C ∧ Computable₂ C ∧ (∀ r, Primrec (C r)) ∧
      (∀ r, IsAlgebraic ℚ (τ r) ∧ 0 < τ r ∧ τ r < 1) ∧
      (∀ r, 3 ≤ r → ∀ β,
        (familyTuranDensity (Uniform.decodeFamily r (C r β)) = τ r ↔ ¬ WordHalts β) ∧
        (τ r < familyTuranDensity (Uniform.decodeFamily r (C r β)) ↔ WordHalts β)) := by
  refine ⟨compiler fixed,theta fixed,compiler_primrec fixed,compiler_computable fixed,
    compiler_fixed_primrec fixed,fun r => ⟨theta_algebraic fixed r,(theta_bounds fixed r).1,
      (theta_bounds fixed r).2⟩,?_⟩
  intro r hr β
  exact ⟨nonhalting_density_iff fixed r hr β,halting_density_iff fixed r hr β⟩

end TuranUniversality.Effective.ClockedRankCompiler
