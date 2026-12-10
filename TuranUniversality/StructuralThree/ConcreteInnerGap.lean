module

public import TuranUniversality.Reduction.Universality
public import TuranUniversality.Density.CliqueBound
public import TuranUniversality.Density.UpperBridge
public import TuranUniversality.Density.FamilyLower

@[expose] public section

/-! # A fixed strict inner coefficient bound for the actual compiler

A fixed clique violates the old marker grammar for every input and contains
the fixed guard. Thus it contains a forbidden core. The actual singleton
code maps to that core's private-pair extension, which maps back into the
clique. Independent sampling then gives one coefficient bound below 1/6,
uniform in the input word. No colorability or density estimate is supplied
as an extra assumption.
-/

namespace TuranUniversality.StructuralThree.ConcreteInnerGap

open scoped BigOperators
open TuranUniversality.Computation Reduction Construction Selector Effective

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

noncomputable def cliqueOrder (U : Interpreter) : ℕ :=
  max (Fintype.card (RootLabels (alphabetSize TapeAlphabet U.State)) + 4)
    (guardGraph TapeAlphabet U.State).1

theorem cliqueOrder_ge_four (U : Interpreter) : 4 ≤ cliqueOrder U := by
  unfold cliqueOrder
  omega

theorem exists_core_in_clique (U : Interpreter) (β : BinaryWord) :
    ∃ A ∈ forbiddenCores U.machine (Interpreter.input β),
      A.Contains ⟨cliqueOrder U, RGraph.clique (Fin (cliqueOrder U)) 3⟩ := by
  classical
  by_contra hn
  push Not at hn
  have h := forbiddenCores_free_legal U.machine (Interpreter.input β) (cliqueOrder U)
    (RGraph.clique (Fin (cliqueOrder U)) 3) hn
  rcases h with hlegal | hguard
  · apply clique_not_admissible (compilerSignature (LocalSystem.Label TapeAlphabet U.State))
      (colorLabel (LocalSystem.background (Γ := TapeAlphabet) (Λ := U.State)))
      (LocalSystem.specification U.machine (Interpreter.input β)) ?_ hlegal
    simp only [Fintype.card_fin]
    exact le_max_left _ _
  · obtain ⟨f,hf⟩ := finiteGraph_contains_clique (guardGraph TapeAlphabet U.State)
      (cliqueOrder U) (le_max_right _ _)
    exact hguard ⟨_, hf.comp (FiniteGraph.embedding_ofRGraph _)⟩

/-- A genuine homomorphism from each actual compiled singleton into one
fixed complete three-graph. The order does not depend on the input. -/
theorem compiler_hom_clique (U : Interpreter) (β : BinaryWord) :
    ∃ f, (decodeGraph (compileWithChecker U (allowedCheck U) β)).IsHom
      (RGraph.clique (Fin (cliqueOrder U)) 3) f := by
  classical
  obtain ⟨A,hA,f,hf⟩ := exists_core_in_clique U β
  have hcov := RGraph.clique_coversPairs (V := Fin (cliqueOrder U))
    (by decide : 2 ≤ 3) (by simpa using (show 3 ≤ cliqueOrder U by
      have h := cliqueOrder_ge_four U; omega))
  obtain ⟨g,hg,_⟩ := RGraph.extension_hom_of_core_embedding A.2 _ hcov hf
  let F := forbiddenCores U.machine (Interpreter.input β)
  obtain ⟨j,hj⟩ := (singletonCode_mutual_hom (coreCodes U (allowedCheck U) β) F
    (coreCodes_decode U (allowedCheck U) (allowedCheck_correct U) β)
    (forbiddenCores_nonempty _ _)).1
  have hto := (FiniteGraph.ofRGraph_embedding
    (RGraph.product fun B : F => B.val.2.pairExtension)).isHom.comp hj
  have hproj := (RGraph.product_projection (fun B : F => B.val.2.pairExtension) ⟨A,hA⟩).comp hto
  exact ⟨_, hg.comp hproj⟩

noncomputable def upperCoefficient (U : Interpreter) : ℝ :=
  (1 - 1 / ((cliqueOrder U).choose 3 : ℝ)) / 6

theorem upperCoefficient_bounds (U : Interpreter) :
    0 < upperCoefficient U ∧ upperCoefficient U < 1/6 := by
  have hcNat := Nat.choose_le_choose 3 (cliqueOrder_ge_four U)
  norm_num at hcNat
  have hc : (1 : ℝ) < (cliqueOrder U).choose 3 := by exact_mod_cast (by omega : 1 < (cliqueOrder U).choose 3)
  have hcpos : (0 : ℝ) < (cliqueOrder U).choose 3 := lt_trans zero_lt_one hc
  have hinvpos : (0 : ℝ) < 1 / ((cliqueOrder U).choose 3 : ℝ) := div_pos zero_lt_one hcpos
  have hinvlt : 1 / ((cliqueOrder U).choose 3 : ℝ) < 1 := (div_lt_one hcpos).mpr hc
  unfold upperCoefficient
  constructor <;> linarith

theorem homFree_weighted_bound (U : Interpreter) (β : BinaryWord)
    {V : Type*} [Fintype V] [DecidableEq V] (G : RGraph V 3)
    (hG : (decodeGraph (compileWithChecker U (allowedCheck U) β)).HomFree G)
    (x : V → ℝ) (hx : ProbabilityWeights x) :
    G.edgePolynomial x ≤ upperCoefficient U := by
  obtain ⟨f,hf⟩ := compiler_hom_clique U β
  have h := G.clique_free_weighted_bound (by have h := cliqueOrder_ge_four U; omega)
    (hG.of_hom hf) x hx
  unfold upperCoefficient
  linarith

/-- The bound concerns ordinary Turan density, obtained through the
proved hom-free sampling bridge. -/
theorem density_le (U : Interpreter) (β : BinaryWord) :
    turanDensity (decodeGraph (compileWithChecker U (allowedCheck U) β)) / 6 ≤
      upperCoefficient U := by
  have hedge := compileWithChecker_has_edges U (allowedCheck U) (allowedCheck_correct U) β
  have hbound := turanDensity_upper_of_homFree
    (decodeGraph (compileWithChecker U (allowedCheck U) β))
    (Finset.card_pos.mpr hedge) (6 * upperCoefficient U)
    (mul_nonneg (by norm_num) (upperCoefficient_bounds U).1.le) ?_
  · linarith
  · intro m G hfree
    by_cases hm : m = 0
    · subst m
      rw [G.oneEdge_homDensity_polynomial]
      have hzero : G.edgePolynomial (fun _ : Fin 0 => ((Fintype.card (Fin 0) : ℝ)⁻¹)) = 0 := by
        rw [G.edgePolynomial_uniform]
        norm_num
      rw [hzero, mul_zero]
      exact mul_nonneg (by norm_num) (upperCoefficient_bounds U).1.le
    · have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
      rw [G.oneEdge_homDensity_polynomial]
      have h := homFree_weighted_bound U β G hfree _ probabilityWeights_uniform
      norm_num [Nat.factorial]
      simpa only [Fintype.card_fin] using h

noncomputable def uniformUpper : ℝ := upperCoefficient universalInterpreter

theorem uniformUpper_bounds : 0 < uniformUpper ∧ uniformUpper < 1/6 :=
  upperCoefficient_bounds universalInterpreter

theorem forbiddenCompiler_density_le (β : BinaryWord) :
    turanDensity (decodeGraph (forbiddenCompiler β)) / 6 ≤ uniformUpper :=
  density_le universalInterpreter β

theorem forbiddenCompiler_weighted_bound (β : BinaryWord)
    {V : Type*} [Fintype V] [DecidableEq V] (G : RGraph V 3)
    (hG : (decodeGraph (forbiddenCompiler β)).HomFree G)
    (x : V → ℝ) (hx : ProbabilityWeights x) : G.edgePolynomial x ≤ uniformUpper :=
  homFree_weighted_bound universalInterpreter β G hG x hx

end TuranUniversality.StructuralThree.ConcreteInnerGap
