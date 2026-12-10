module

public import TuranUniversality.StructuralThree.ActualDeclaredNormalization

/-!
# Quantitative gain on the actual singleton declaration carrier

The actual normalization theorem already identifies the surviving active
payload.  Keeping the proved logarithmic deletion estimate shows that its
score improves by at least the ambiguity gap times the original ambiguous
mass.  This is a statement about the original graph and original weights.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ActualDeclaredNormalization

open scoped BigOperators
open Weighted RootedGraphSplit DecodedMatchingExtraction StructuralPhysicalTypes
  ActualCandidatePartition AmbiguityDeletion

universe u v w
set_option backward.isDefEq.respectTransparency false

variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  {Data : Type w} [Fintype Data] [DecidableEq Data]
  {n : ℕ} (P : RGraph (Fin n) 3)
  (S : ScalarData Roots (Kind State terminal) Module)
  [Nonempty (Roots ⊕ Kind State terminal)]

local notation "E" => codePairs S.codes

theorem gap_of_positive_gain
    (hmodules : ∀ e, S.modules e = modules terminal initial seed e)
    (G : RGraph (Roots ⊕ Data) 3) (houter : RootShadow.IsOuter G)
    (hG : RootedGraphPatterns.Free
      (StructuralLocalCompiler.rootedFamily terminal initial seed P E S.rootBlock) G)
    (hcover : Covered (outer G) Finset.univ)
    (hlegal : ∀ a, (GuardedRootCode.candidates E G a).Nonempty)
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (z : Roots → ℝ) (x : Data → ℝ) (κ u : ℝ) (active : Option Data)
    (hprob : ProbabilityWeights (Sum.elim z x))
    (hu : 0 ≤ u) (huε : u ≤ 1 / 6 - ε) (hκ : κ ≤ u)
    (hgain : S.macroMaximum < coarseScore G κ active z x) :
    ∃ a : Declared E G, active = some a.val ∧
      ProbabilityWeights (Sum.elim (normalize z (ambiguousMass E G x))
        (normalize (fun d : Declared E G => x d.val) (ambiguousMass E G x))) ∧
      S.ambiguityGap * ambiguousMass E G x ≤
        ((declaredGraph E G).edgePolynomial
          (Sum.elim (normalize z (ambiguousMass E G x))
            (normalize (fun d : Declared E G => x d.val) (ambiguousMass E G x))) +
          κ * (normalize (fun d : Declared E G => x d.val) (ambiguousMass E G x) a)^3) -
        coarseScore G κ active z x := by
  classical
  obtain ⟨_, hprob', a, hactive, _, _⟩ := normalize_of_positive_gain terminal initial seed P S
    hmodules G houter hG hcover hlegal ε L h z x κ u active hprob hu huε hκ hgain
  let H := splitGraph E G
  let d : Declared E G → ℝ := fun a => x a.val
  let b : Ambiguous E G → ℝ := fun a => x a.val
  let act := active.map (equiv E G).symm
  let w := ambiguousMass E G x
  have hz : ∀ r, 0 ≤ z r := fun r => hprob.1 (Sum.inl r)
  have hd : ∀ a, 0 ≤ d a := fun a => hprob.1 (Sum.inr a.val)
  have hb : ∀ a, 0 ≤ b a := fun a => hprob.1 (Sum.inr a.val)
  have hsum : (∑ a, d a) + (∑ a, b a) = ∑ a : Data, x a := by
    calc
      _ = ∑ a : Declared E G ⊕ Ambiguous E G, Sum.elim d b a := by
        rw [Fintype.sum_sum_type]
        rfl
      _ = _ := Fintype.sum_equiv (equiv E G) _ _ (by intro a; cases a <;> rfl)
  have hmass : rootMass z + ((∑ a, d a) + ∑ a, b a) = 1 := by
    rw [hsum]
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, rootMass] using hprob.2
  have ho : RootShadow.IsOuter H := RootedDataEmbedding.isOuter G _ houter
  have hf : RootedGraphPatterns.Free
      (StructuralLocalCompiler.rootedFamily terminal initial seed P E S.rootBlock) H :=
    RootedDataEmbedding.free _ _ _ hG
  have hc : Covered (outer H) Finset.univ := by
    rw [RootedDataRestriction.outer_eq H ho]
    apply RootedDataEmbedding.covered G _ Finset.univ
    · simpa only [RootedDataRestriction.outer_eq G houter] using hcover
    · exact fun _ => Finset.mem_univ _
  have hdecl : ∀ a, GuardedRootCode.candidates E (outer H) (Sum.inl a) = {kind E G a} := by
    intro a
    rw [RootedDataRestriction.candidates_outer, split_candidates]
    exact candidates_declared E G a
  have hamb : ∀ a, 2 ≤ (GuardedRootCode.candidates E H (Sum.inr a)).card := by
    intro a
    rw [split_candidates]
    exact candidates_ambiguous E G hlegal a
  have hscore : ActualDecoratedAmbiguityDeletion.score H κ act z d b = coarseScore G κ active z x :=
    split_score E G κ active z x
  have hnear : S.macroMaximum - 1 / (Fintype.card Roots : ℝ)^3 ≤
      ActualDecoratedAmbiguityDeletion.score H κ act z d b := by
    rw [hscore]
    exact (sub_le_self _ (by positivity)).trans hgain.le
  have hdel := StructuralAmbiguityDeletion.deletion_gain terminal initial seed P S hmodules
    H ho hf hc (kind E G) hdecl ε L h hamb z d b κ u act hz hd hb hu huε hκ hmass hnear
  have hgap := hdel.2.2.2.1.trans hdel.2.2.1
  have hact : act = some (Sum.inl a) := by
    change active.map (equiv E G).symm = some (Sum.inl a)
    rw [hactive, Option.map_some]
    apply congrArg some
    simpa only [equiv_inl] using (equiv E G).symm_apply_apply (Sum.inl a)
  have hpoly : (declaredGraph E G).edgePolynomial (Sum.elim (normalize z w) (normalize d w)) =
      H.edgePolynomial (PhysicalDeletionPolynomial.deletedWeights z d w) := by
    apply RootedDataEmbedding.edgePolynomial H Function.Embedding.inl
      (normalize z w) (Sum.elim (normalize d w) (fun _ => 0))
    intro q hq
    cases q with
    | inl a => exact False.elim (hq ⟨a, rfl⟩)
    | inr b => rfl
  change S.ambiguityGap * w ≤ ActualDecoratedAmbiguityDeletion.deletedScore H κ act z d w - _ at hgap
  rw [hscore, ActualDecoratedAmbiguityDeletion.deletedScore, hact,
    ActualDecoratedAmbiguityDeletion.retainedReward, ← hpoly] at hgap
  exact ⟨a, hactive, hprob', hgap⟩

end TuranUniversality.StructuralThree.ActualDeclaredNormalization
