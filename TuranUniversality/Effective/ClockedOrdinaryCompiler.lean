module

public import TuranUniversality.Effective.ClockedRootedChecker
public import TuranUniversality.Effective.ClockedGraphCodeChecker
public import TuranUniversality.Effective.RootedSemanticCompiler
public import TuranUniversality.Effective.ClockedCompilerBounds
public import TuranUniversality.Effective.UniformEncoding
public import TuranUniversality.StructuralThree.ClockedHaltingLower

/-! # The actual primitive-recursive ordinary clocked compiler

The input is the literal binary word. The padded machine, rigid multiblock
codes, and all fixed scalar data are chosen once. An explicit bounded
numeric legality test supplies an enlarged rooted catalogue with exactly
the original rooted and canonical classes. Its sufficient ordinary cutoff
is proved to dominate the original one. The output contains the old
ordinary family, retains every actual canonical finite approximant, and
has the same ordinary density, including both directions of the halting
dichotomy. No compiler-effectivity assumption is used.
-/

@[expose] public section

namespace TuranUniversality.Effective.ClockedOrdinaryCompiler

open StructuralThree ClockedFixedParameters Weighted StructuralPhysicalTypes
  TuranUniversality.Computation RootedPatternCodes

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 65536
set_option maxHeartbeats 300000

attribute [local irreducible] forbiddenCompiler Parameters.scalar StatePadding.universalMachine

noncomputable def numbering (p : Parameters) : Fin (Fintype.card p.Roots) ≃ p.Roots :=
  (Fintype.equivFin p.Roots).symm

noncomputable def legal (p : Parameters) (β : BinaryWord) (c : Code) : Bool :=
  ClockedRootedChecker.legal (numbering p) (StatePadding.universalMachine p.padding)
    (codePairs p.scalar.codes) p.scalar.rootBlock (Interpreter.input β)
    (Uniform.liftThree (forbiddenCompiler β)) c

noncomputable def numberedFamily (p : Parameters) (β : BinaryWord) :
    Finset (RootedGraphPatterns.Packed (Fin (Fintype.card p.Roots))) :=
  RootedRootRelabel.family (numbering p) (p.rootedFamily β)

theorem legal_primrec (p : Parameters) : Primrec₂ (legal p) := by
  let : Primcodable p.Roots :=
    Primcodable.ofEquiv (Fin (Fintype.card p.Roots)) (Fintype.equivFin _)
  let : Primcodable Block :=
    Primcodable.ofEquiv (Fin (Fintype.card Block)) (Fintype.equivFin _)
  exact ClockedRootedChecker.legal_primrec (numbering p)
    (StatePadding.universalMachine p.padding) (codePairs p.scalar.codes) p.scalar.rootBlock
    (interpreterInput_primrec.comp Primrec.fst)
    (Uniform.liftThree_primrec.comp (forbiddenCompiler_primrec.comp Primrec.fst)) Primrec.snd

theorem legal_iff (p : Parameters) (β : BinaryWord) (c : Code) :
    legal p β c = true ↔ RootedGraphPatterns.Free (numberedFamily p β)
      (decode (Fintype.card p.Roots) c) :=
  ClockedGraphCodeChecker.legal_iff (numbering p) (StatePadding.universalMachine p.padding)
    (codePairs p.scalar.codes) p.scalar.rootBlock (Interpreter.input β) (forbiddenCompiler β) c

theorem numbered_bound (p : Parameters) (β : BinaryWord)
    (A : RootedGraphPatterns.Packed (Fin (Fintype.card p.Roots)))
    (hA : A ∈ numberedFamily p β) : A.1 ≤ ClockedCompilerBounds.bound p β := by
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
  exact ClockedCompilerBounds.rooted_data_le p β B hB

noncomputable def compiler (p : Parameters) (β : BinaryWord) : List Code :=
  RootedSemanticCompiler.output (Fintype.card p.Roots) (ClockedCompilerBounds.bound p β) (legal p β)

theorem compiler_primrec (p : Parameters) : Primrec (compiler p) :=
  RootedSemanticCompiler.output_primrec (Primrec.const (Fintype.card p.Roots))
    (ClockedCompilerBounds.bound_primrec p) (legal_primrec p)

noncomputable def family (p : Parameters) (β : BinaryWord) : Finset (FiniteGraph 3) :=
  Uniform.decodeFamily 3 (compiler p β)

noncomputable def compiledRootedFamily (p : Parameters) (β : BinaryWord) :
    Finset (RootedGraphPatterns.Packed (Fin (Fintype.card p.Roots))) :=
  RootedPatternCodes.family (Fintype.card p.Roots)
    (RootedSemanticCompiler.badCodes (Fintype.card p.Roots) (ClockedCompilerBounds.bound p β)
      (legal p β))

noncomputable def cutoff (p : Parameters) (β : BinaryWord) : ℕ :=
  RootedCanonicalFamily.cutoff (compiledRootedFamily p β)

theorem rooted_free_iff (p : Parameters) (β : BinaryWord) {V : Type*} [DecidableEq V]
    (H : RGraph (Fin (Fintype.card p.Roots) ⊕ V) 3) :
    RootedGraphPatterns.Free (compiledRootedFamily p β) H ↔
      RootedGraphPatterns.Free (numberedFamily p β) H :=
  RootedSemanticCompiler.free_iff _ _ (legal_iff p β) (numbered_bound p β) H

theorem canonical_iff (p : Parameters) (β : BinaryWord) {V : Type*} [DecidableEq V]
    (G : RGraph V 3) :
    RootedCanonicalClass.Canonical (compiledRootedFamily p β) G ↔
      RootedCanonicalClass.Canonical (p.rootedFamily β) G :=
  (RootedSemanticCompiler.canonical_iff _ _ (legal_iff p β) (numbered_bound p β) G).trans
    (RootedRootRelabel.canonical_iff (numbering p) (p.rootedFamily β) G)

theorem old_cutoff_le (p : Parameters) (β : BinaryWord) :
    RootedCanonicalFamily.cutoff (p.rootedFamily β) ≤ cutoff p β := by
  have h := RootedSemanticCompiler.cutoff_ge _ _ (legal_iff p β) (numbered_bound p β)
  rwa [numberedFamily, RootedRootRelabel.cutoff_eq] at h

theorem family_eq (p : Parameters) (β : BinaryWord) :
    family p β = RootedCanonicalFamily.family (p.rootedFamily β) (cutoff p β) := by
  have h := RootedSemanticCompiler.output_decode _ _ (legal_iff p β) (numbered_bound p β)
  rw [numberedFamily, RootedRootRelabel.ordinaryFamily_eq] at h
  exact h

theorem original_family_eq (p : Parameters) (β : BinaryWord) :
    ClockedWordHalting.family p.padding p.scalar β =
      RootedCanonicalFamily.family (p.rootedFamily β) (RootedCanonicalFamily.cutoff (p.rootedFamily β)) := rfl

/-- The finite output actually contains every old ordinary obstruction. -/
theorem original_subset (p : Parameters) (β : BinaryWord) :
    ClockedWordHalting.family p.padding p.scalar β ⊆ family p β := by
  rw [original_family_eq, family_eq]
  exact RootedCanonicalFamily.family_mono _ (old_cutoff_le p β)

/-- The enlarged sufficient ordinary cutoff has exactly the same density. -/
theorem density_eq (p : Parameters) (β : BinaryWord) :
    familyTuranDensity (family p β) =
      familyTuranDensity (ClockedWordHalting.family p.padding p.scalar β) := by
  rw [family_eq, original_family_eq]
  exact RootedCanonicalDensity.density_independent_cutoff _ _ _ (old_cutoff_le p β) le_rfl

/-- In particular, all the actual core/reservoir/inner finite approximants
remain hom-free for the primitive-recursive output. -/
theorem canonical_homFree (p : Parameters) (β : BinaryWord) {V : Type*} [DecidableEq V]
    (G : RGraph V 3) (hG : RootedCanonicalClass.Canonical (p.rootedFamily β) G) :
    familyHomFree (family p β) G := by
  rw [family_eq]
  exact RootedCanonicalFamily.canonical_familyHomFree _ _ G hG

theorem rooted_homFree (p : Parameters) (β : BinaryWord) {V : Type*}
    [Fintype V] [DecidableEq V] (G : RGraph (p.Roots ⊕ V) 3)
    (hG : RootedGraphPatterns.Free (p.rootedFamily β) G) : familyHomFree (family p β) G :=
  canonical_homFree p β G (RootedCanonicalPresentation.canonical_of_rooted_free _ G hG)

noncomputable def fixedCompiler : BinaryWord → List Code := compiler fixed

theorem fixedCompiler_primrec : Primrec fixedCompiler := compiler_primrec fixed

theorem halting_density_iff (β : BinaryWord) :
    ClockedOrdinaryUpper.theta < familyTuranDensity (Uniform.decodeFamily 3 (fixedCompiler β)) ↔
      WordHalts β := by
  change ClockedOrdinaryUpper.theta < familyTuranDensity (family fixed β) ↔ WordHalts β
  rw [density_eq]
  exact ClockedHaltingLower.density_strict_iff β

theorem nonhalting_density_iff (β : BinaryWord) :
    familyTuranDensity (Uniform.decodeFamily 3 (fixedCompiler β)) = ClockedOrdinaryUpper.theta ↔
      ¬WordHalts β := by
  change familyTuranDensity (family fixed β) = ClockedOrdinaryUpper.theta ↔ ¬WordHalts β
  rw [density_eq]
  exact ClockedHaltingLower.density_eq_iff β

/-- A fully instantiated primitive-recursive ordinary three-uniform family
with the actual fixed algebraic threshold and literal WordHalts predicate. -/
theorem primitive_recursive_density_dichotomy :
    ∃ (θ : ℝ) (F : BinaryWord → List Code), Primrec F ∧ IsAlgebraic ℚ θ ∧ 3/4 < θ ∧ θ < 1 ∧
      (∀ β, familyTuranDensity (Uniform.decodeFamily 3 (F β)) = θ ↔ ¬WordHalts β) ∧
      (∀ β, θ < familyTuranDensity (Uniform.decodeFamily 3 (F β)) ↔ WordHalts β) :=
  ⟨ClockedOrdinaryUpper.theta, fixedCompiler, fixedCompiler_primrec,
    ClockedOrdinaryUpper.theta_algebraic, ClockedOrdinaryUpper.theta_bounds.1,
    ClockedOrdinaryUpper.theta_bounds.2, nonhalting_density_iff, halting_density_iff⟩

end TuranUniversality.Effective.ClockedOrdinaryCompiler
