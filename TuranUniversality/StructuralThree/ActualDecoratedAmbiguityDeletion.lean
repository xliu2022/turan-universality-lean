module

public import TuranUniversality.StructuralThree.ActualAmbiguityEnvelope
public import TuranUniversality.StructuralThree.PhysicalDeletionNormalization

@[expose] public section

/-! # Deleting ambiguity from an actual decorated outer score

Only the numerical localization thresholds and an upper bound for the
actual retained graph are used. The comparison cubic has the actual deleted
score at its zero endpoint. Its monotonicity therefore proves a gain for
deletion on the original graph, without claiming that filled mixed links
form a legal model.
-/

namespace TuranUniversality.StructuralThree.ActualDecoratedAmbiguityDeletion

open scoped BigOperators
open Weighted AmbiguityDeletion AmbiguityHomogeneity

universe u v w a m

variable {Declared : Type w} {Amb : Type a}

noncomputable def retainedReward (κ : ℝ) (active : Option (Declared ⊕ Amb))
    (x : Declared → ℝ) : ℝ :=
  match active with
  | some (Sum.inl p) => κ * (x p)^3
  | _ => 0

noncomputable def removedReward (κ : ℝ) (active : Option (Declared ⊕ Amb))
    (a : Amb → ℝ) : ℝ :=
  match active with
  | some (Sum.inr p) => κ * (a p)^3
  | _ => 0

theorem retainedReward_scale (κ c : ℝ) (active : Option (Declared ⊕ Amb))
    (x : Declared → ℝ) :
    retainedReward κ active (fun d => c*x d) = c^3 * retainedReward κ active x := by
  cases active with
  | none => simp [retainedReward]
  | some p => cases p <;> simp only [retainedReward] <;> ring

theorem removedReward_scale (κ c : ℝ) (active : Option (Declared ⊕ Amb))
    (a : Amb → ℝ) :
    removedReward κ active (fun d => c*a d) = c^3 * removedReward κ active a := by
  cases active with
  | none => simp [removedReward]
  | some p => cases p <;> simp only [removedReward] <;> ring

variable [Fintype Declared] [Fintype Amb]

omit [Fintype Amb] in
theorem retainedReward_le (κ u : ℝ) (active : Option (Declared ⊕ Amb))
    (x : Declared → ℝ) (hx : ∀ d, 0 ≤ x d) (hu : 0 ≤ u) (hκ : κ ≤ u) :
    retainedReward κ active x ≤ u * (∑ d, x d)^3 := by
  have hzero : 0 ≤ u * (∑ d, x d)^3 :=
    mul_nonneg hu (pow_nonneg (Finset.sum_nonneg fun d _ => hx d) 3)
  cases active with
  | none => exact hzero
  | some p =>
    cases p with
    | inr p => exact hzero
    | inl p =>
      apply mul_le_mul hκ _ (pow_nonneg (hx p) 3) hu
      exact pow_le_pow_left₀ (hx p) (Finset.single_le_sum (fun d _ => hx d) (Finset.mem_univ p)) 3

omit [Fintype Declared] in
theorem removedReward_le (κ u : ℝ) (active : Option (Declared ⊕ Amb))
    (a : Amb → ℝ) (ha : ∀ d, 0 ≤ a d) (hu : 0 ≤ u) (hκ : κ ≤ u) :
    removedReward κ active a ≤ u * (∑ d, a d)^3 := by
  have hzero : 0 ≤ u * (∑ d, a d)^3 :=
    mul_nonneg hu (pow_nonneg (Finset.sum_nonneg fun d _ => ha d) 3)
  cases active with
  | none => exact hzero
  | some p =>
    cases p with
    | inl p => exact hzero
    | inr p =>
      apply mul_le_mul hκ _ (pow_nonneg (ha p) 3) hu
      exact pow_le_pow_left₀ (ha p) (Finset.single_le_sum (fun d _ => ha d) (Finset.mem_univ p)) 3

variable {Roots : Type u} [DecidableEq Roots] [DecidableEq Declared] [DecidableEq Amb]

noncomputable def score (G : RGraph (Roots ⊕ (Declared ⊕ Amb)) 3)
    (κ : ℝ) (active : Option (Declared ⊕ Amb)) (z : Roots → ℝ)
    (x : Declared → ℝ) (a : Amb → ℝ) : ℝ :=
  G.edgePolynomial (Sum.elim z (Sum.elim x a)) +
    retainedReward κ active x + removedReward κ active a

omit [Fintype Declared] [Fintype Amb] in
theorem score_eq (G : RGraph (Roots ⊕ (Declared ⊕ Amb)) 3)
    (κ : ℝ) (active : Option (Declared ⊕ Amb)) (z : Roots → ℝ)
    (x : Declared → ℝ) (a : Amb → ℝ) :
    score G κ active z x a = G.edgePolynomial (Sum.elim z (Sum.elim x a)) +
      match active with | none => 0 | some p => κ*(Sum.elim x a p)^3 := by
  cases active with
  | none => simp [score, retainedReward, removedReward]
  | some p => cases p <;> simp [score, retainedReward, removedReward]

variable [Fintype Roots] {Kinds : Type v} [Fintype Kinds] [DecidableEq Kinds]
  {Modules : Type m} [Fintype Modules] [DecidableEq Modules]

theorem score_le_cappedScore (S : ScalarData Roots Kinds Modules)
    (G : RGraph (Roots ⊕ (Declared ⊕ Amb)) 3) (kind : Declared → Kinds)
    (houter : RootShadow.IsOuter G)
    (hamb : ∀ b, 2 ≤ (GuardedRootCode.candidates (codePairs S.codes) G (Sum.inr b)).card)
    (z : Roots → ℝ) (x : Declared → ℝ) (a : Amb → ℝ) (κ u ε : ℝ)
    (active : Option (Declared ⊕ Amb)) (hq : 0 < Fintype.card Roots)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (ha : ∀ b, 0 ≤ a b)
    (hu : 0 ≤ u) (huε : u ≤ 1/6-ε) (hκ : κ ≤ u)
    (hretained : G.edgePolynomial (Sum.elim z (Sum.elim x (fun _ => 0))) ≤
      S.phi z ((typePartition kind).mass x)) :
    score G κ active z x a ≤
      S.cappedScore z ((typePartition kind).mass x) (∑ b, a b) 0 ε := by
  have hraw := ActualAmbiguityEnvelope.edgePolynomial_le S.codes G houter hamb z x a hq hz hx ha
  have hret := retainedReward_le κ u active x hx hu hκ
  have hambreward := removedReward_le κ u active a ha hu hκ
  have ht : 0 ≤ ∑ d, x d := Finset.sum_nonneg fun d _ => hx d
  have hw : 0 ≤ ∑ b, a b := Finset.sum_nonneg fun b _ => ha b
  have hcube : (∑ d, x d)^3 + (∑ b, a b)^3 ≤ ((∑ d, x d) + ∑ b, a b)^3 := by
    nlinarith [mul_nonneg (sq_nonneg (∑ d, x d)) hw,
      mul_nonneg ht (sq_nonneg (∑ b, a b))]
  have hreward := mul_le_mul huε hcube
    (add_nonneg (pow_nonneg ht 3) (pow_nonneg hw 3)) (by linarith : 0 ≤ 1/6-ε)
  unfold score ScalarData.cappedScore ScalarData.cappedPhi
  rw [typeMass_mass]
  nlinarith only [hraw, hretained, hret, hambreward, hreward]

variable [Nonempty (Roots ⊕ Kinds)]

/-- Positive retained mass follows from the numerical localization theorem;
it is not assumed in order to define a normalized deletion path. -/
theorem ambiguous_mass_lt_one (S : ScalarData Roots Kinds Modules)
    (G : RGraph (Roots ⊕ (Declared ⊕ Amb)) 3) (kind : Declared → Kinds)
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (houter : RootShadow.IsOuter G)
    (hamb : ∀ b, 2 ≤ (GuardedRootCode.candidates (codePairs S.codes) G (Sum.inr b)).card)
    (z : Roots → ℝ) (x : Declared → ℝ) (a : Amb → ℝ) (κ u : ℝ)
    (active : Option (Declared ⊕ Amb))
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (ha : ∀ b, 0 ≤ a b)
    (hu : 0 ≤ u) (huε : u ≤ 1/6-ε) (hκ : κ ≤ u)
    (hmass : rootMass z + ((∑ d, x d) + ∑ b, a b) = 1)
    (hretained : G.edgePolynomial (Sum.elim z (Sum.elim x (fun _ => 0))) ≤
      S.phi z ((typePartition kind).mass x))
    (hnear : S.macroMaximum - 1/(Fintype.card Roots : ℝ)^3 ≤ score G κ active z x a) :
    (∑ b, a b) < 1 := by
  have hcap := score_le_cappedScore S G kind houter hamb z x a κ u ε active h.roots_pos
    hz hx ha hu huε hκ hretained
  have hm := S.ambiguity_direction_margin ε L h z ((typePartition kind).mass x)
    (∑ b, a b) 0 (score G κ active z x a) hz (mass_nonneg kind x hx)
    (Finset.sum_nonneg fun b _ => ha b) (by norm_num)
    (by simpa only [typeMass_mass] using hmass) hcap hnear
  have hq : (0:ℝ) < Fintype.card Roots := by exact_mod_cast h.roots_pos
  have ht : 0 < ∑ d, x d := by
    simpa only [typeMass_mass] using
      (by positivity : (0:ℝ) < 3/((Fintype.card Roots:ℝ)+3)).trans hm.1
  have hzsum : 0 ≤ rootMass z := Finset.sum_nonneg fun r _ => hz r
  linarith

/-- The endpoint of the comparison cubic equals the deleted actual score.
Thus a high original score forces a quantitative gain after deletion. -/
theorem path_deletion_gain (S : ScalarData Roots Kinds Modules)
    (G : RGraph (Roots ⊕ (Declared ⊕ Amb)) 3) (kind : Declared → Kinds)
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (houter : RootShadow.IsOuter G)
    (hamb : ∀ b, 2 ≤ (GuardedRootCode.candidates (codePairs S.codes) G (Sum.inr b)).card)
    (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ) (κ u w : ℝ)
    (active : Option (Declared ⊕ Amb))
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (hb : ∀ i, 0 ≤ b i)
    (hu : 0 ≤ u) (huε : u ≤ 1/6-ε) (hκ : κ ≤ u)
    (hmass : rootMass z + (∑ d, x d) = 1) (hsum : (∑ i, b i) = 1)
    (hw : w ∈ Set.Ico (0:ℝ) 1)
    (hretained : G.edgePolynomial (Sum.elim z (Sum.elim x (fun _ => 0))) ≤
      S.phi z ((typePartition kind).mass x))
    (hnear : S.macroMaximum - 1/(Fintype.card Roots : ℝ)^3 ≤
      score G κ active (fun r => (1-w)*z r) (fun d => (1-w)*x d) (fun i => w*b i)) :
    -S.ambiguityGap * Real.log (1-w) ≤
      (G.edgePolynomial (Sum.elim z (Sum.elim x (fun _ => 0))) + retainedReward κ active x) -
        score G κ active (fun r => (1-w)*z r) (fun d => (1-w)*x d) (fun i => w*b i) ∧
      S.ambiguityGap * w ≤ -S.ambiguityGap * Real.log (1-w) := by
  let A := G.edgePolynomial (Sum.elim z (Sum.elim x (fun _ : Amb => 0))) +
    retainedReward κ active x
  let B := ambiguityCap z + rootMass z * ∑ d, x d
  let C := rootMass z
  let U := removedReward κ active b
  have hbound : score G κ active (fun r => (1-w)*z r) (fun d => (1-w)*x d)
      (fun i => w*b i) ≤ AmbiguityDeletion.cubic A B C U w := by
    have hraw := ActualAmbiguityEnvelope.path_score_le_cubic S.codes G houter hamb z x b w
      h.roots_pos hz hx hb hsum ⟨hw.1, hw.2.le⟩
    unfold score
    rw [retainedReward_scale, removedReward_scale]
    change G.edgePolynomial (PhysicalDeletionPolynomial.pathWeights z x b w) + _ + _ ≤ _
    dsimp only [A, B, C, U]
    unfold AmbiguityDeletion.cubic at hraw ⊢
    nlinarith only [hraw]
  have hA : A ≤ S.phi z ((typePartition kind).mass x) +
      u * (typeMass ((typePartition kind).mass x))^3 := by
    rw [typeMass_mass]
    exact add_le_add hretained (retainedReward_le κ u active x hx hu hκ)
  have hU : U ≤ u := by
    simpa only [U, hsum, one_pow, mul_one] using removedReward_le κ u active b hb hu hκ
  have hdel := S.controlled_cubic_ambiguity_deletion ε L h z ((typePartition kind).mass x)
    A B C U u w hz (mass_nonneg kind x hx)
    (by simpa only [typeMass_mass] using hmass) hw.1 hw.2 hu huε hA
    (by simp only [B, typeMass_mass, le_refl]) le_rfl hU (hnear.trans hbound)
  exact ⟨hdel.2.1.trans (sub_le_sub_left hbound A), hdel.2.2⟩

/-- The actual score after deleting ambiguous vertices. An ambiguous
decoration is deleted; a declared decoration keeps its full coefficient. -/
noncomputable def deletedScore (G : RGraph (Roots ⊕ (Declared ⊕ Amb)) 3)
    (κ : ℝ) (active : Option (Declared ⊕ Amb)) (z : Roots → ℝ)
    (x : Declared → ℝ) (w : ℝ) : ℝ :=
  G.edgePolynomial (PhysicalDeletionPolynomial.deletedWeights z x w) +
    retainedReward κ active (normalize x w)

/-- Full deletion on the original weights, including zero ambiguous mass.
The only structural estimate requested is the independently provable macro
upper bound for the actual retained graph, at arbitrary nonnegative weights. -/
theorem deletion_gain (S : ScalarData Roots Kinds Modules)
    (G : RGraph (Roots ⊕ (Declared ⊕ Amb)) 3) (kind : Declared → Kinds)
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (houter : RootShadow.IsOuter G)
    (hamb : ∀ b, 2 ≤ (GuardedRootCode.candidates (codePairs S.codes) G (Sum.inr b)).card)
    (hretained : ∀ (z : Roots → ℝ) (x : Declared → ℝ),
      (∀ r, 0 ≤ z r) → (∀ d, 0 ≤ x d) →
      G.edgePolynomial (Sum.elim z (Sum.elim x (fun _ => 0))) ≤
        S.phi z ((typePartition kind).mass x))
    (z : Roots → ℝ) (x : Declared → ℝ) (a : Amb → ℝ) (κ u : ℝ)
    (active : Option (Declared ⊕ Amb))
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (ha : ∀ b, 0 ≤ a b)
    (hu : 0 ≤ u) (huε : u ≤ 1/6-ε) (hκ : κ ≤ u)
    (hmass : rootMass z + ((∑ d, x d) + ∑ b, a b) = 1)
    (hnear : S.macroMaximum - 1/(Fintype.card Roots : ℝ)^3 ≤ score G κ active z x a) :
    (∑ b, a b) < 1 ∧
      ProbabilityWeights (PhysicalDeletionPolynomial.deletedWeights (Amb := Amb) z x (∑ b, a b)) ∧
      -S.ambiguityGap * Real.log (1-∑ b, a b) ≤
        deletedScore G κ active z x (∑ b, a b) - score G κ active z x a ∧
      S.ambiguityGap * (∑ b, a b) ≤ -S.ambiguityGap * Real.log (1-∑ b, a b) ∧
      score G κ active z x a ≤ deletedScore G κ active z x (∑ b, a b) := by
  have hwlt := ambiguous_mass_lt_one S G kind ε L h houter hamb z x a κ u active
    hz hx ha hu huε hκ hmass (hretained z x hz hx) hnear
  have hw0 : 0 ≤ ∑ b, a b := Finset.sum_nonneg fun b _ => ha b
  have hprob := PhysicalDeletionPolynomial.deletedWeights_probability (Amb := Amb)
    z x (∑ b, a b) hz hx hwlt hmass
  have hgain : -S.ambiguityGap * Real.log (1-∑ b, a b) ≤
      deletedScore G κ active z x (∑ b, a b) - score G κ active z x a ∧
      S.ambiguityGap * (∑ b, a b) ≤ -S.ambiguityGap * Real.log (1-∑ b, a b) := by
    by_cases hw : (∑ b, a b) = 0
    · have hazero (b : Amb) : a b = 0 := by
        apply le_antisymm _ (ha b)
        simpa only [hw] using Finset.single_le_sum (fun b _ => ha b) (Finset.mem_univ b)
      have hrem : removedReward κ active a = 0 := by
        cases active with
        | none => rfl
        | some p => cases p <;> simp [removedReward, hazero]
      have hnorm : normalize x 0 = x := by funext d; simp [AmbiguityDeletion.normalize]
      simp only [hw, sub_zero, Real.log_one, mul_zero, deletedScore,
        PhysicalDeletionPolynomial.deletedWeights_at_zero z x a hazero, hnorm,
        score, hrem, add_zero, sub_self, le_refl, and_self]
    · have hwpos : 0 < ∑ b, a b := lt_of_le_of_ne hw0 (Ne.symm hw)
      have hz' := normalize_nonneg z (∑ b, a b) hz hwlt
      have hx' := normalize_nonneg x (∑ b, a b) hx hwlt
      have ha' : ∀ b, 0 ≤ a b / (∑ i, a i) := fun b => div_nonneg (ha b) hw0
      have hzn : (fun r => (1-∑ b, a b) * normalize z (∑ b, a b) r) = z := by
        funext r
        exact mul_div_cancel₀ (z r) (ne_of_gt (sub_pos.mpr hwlt))
      have hxn : (fun d => (1-∑ b, a b) * normalize x (∑ b, a b) d) = x := by
        funext d
        exact mul_div_cancel₀ (x d) (ne_of_gt (sub_pos.mpr hwlt))
      have han : (fun b => (∑ i, a i) * (a b / (∑ i, a i))) = a := by
        funext b
        exact mul_div_cancel₀ (a b) hw
      have hdel := path_deletion_gain S G kind ε L h houter hamb
        (normalize z (∑ b, a b)) (normalize x (∑ b, a b))
        (fun b => a b / (∑ i, a i)) κ u (∑ b, a b) active hz' hx' ha' hu huε hκ
        (normalize_mass z x (∑ b, a b) hwlt hmass)
        (PhysicalDeletionPolynomial.normalized_ambiguous_mass a hw) ⟨hw0, hwlt⟩
        (hretained _ _ hz' hx')
        (by simpa only [hzn, hxn, han] using hnear)
      simpa only [hzn, hxn, han, deletedScore,
        PhysicalDeletionPolynomial.deletedWeights, PhysicalDeletionPolynomial.deletedData] using hdel
  have hgap : 0 < S.ambiguityGap := by
    apply AmbiguityDirectionArithmetic.d_pos
    · exact_mod_cast h.roots_pos
    · exact_mod_cast h.kinds_ge_twelve
  refine ⟨hwlt, hprob, hgain.1, hgain.2, ?_⟩
  have hnonneg := mul_nonneg hgap.le hw0
  linarith [hgain.1, hgain.2]

end TuranUniversality.StructuralThree.ActualDecoratedAmbiguityDeletion
