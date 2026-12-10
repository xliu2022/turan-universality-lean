module

public import TuranUniversality.StructuralThree.ActualDeclaredGap

@[expose] public section

/-! # Actual declaration normalization at the macro boundary

The retained active decoration is allowed to be absent. This makes the
actual ambiguity-deletion comparison usable near the macro maximum,
including zero inner mass. The score improves by the real ambiguity
penalty on the original candidate partition.
-/

namespace TuranUniversality.StructuralThree.ActualDeclaredNormalization

open scoped BigOperators
open Weighted RootedGraphSplit DecodedMatchingExtraction StructuralPhysicalTypes
  ActualCandidatePartition AmbiguityDeletion

set_option backward.isDefEq.respectTransparency false

universe u v w
variable {Roots : Type v} {Data : Type w} {Kinds : Type u}
  [Fintype Roots] [DecidableEq Roots] [Fintype Data] [DecidableEq Data]
  [Fintype Kinds] [DecidableEq Kinds]

noncomputable def retainedActive (E : Kinds → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (active : Option Data) : Option (Declared E G) :=
  (active.map (equiv E G).symm).bind (Sum.elim some (fun _ => none))

omit [Fintype Roots] [Fintype Data] in
theorem retainedActive_some (E : Kinds → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (active : Option Data) (a : Declared E G)
    (ha : retainedActive E G active = some a) : active = some a.val := by
  unfold retainedActive at ha
  cases hact : active.map (equiv E G).symm with
  | none => simp [hact] at ha
  | some q =>
    cases q with
    | inr b => simp [hact] at ha
    | inl b =>
      have hb : b = a := by simpa only [hact,Option.bind_some,Sum.elim_inl,Option.some.injEq] using ha
      subst b
      have h := congrArg (Option.map (equiv E G)) hact
      simpa [Function.comp_def] using h

omit [Fintype Roots] [Fintype Data] in
theorem retainedReward_eq_coarse (E : Kinds → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (active : Option Data) (κ : ℝ) (x : Declared E G → ℝ) :
    ActualDecoratedAmbiguityDeletion.retainedReward κ (active.map (equiv E G).symm) x =
      match retainedActive E G active with
      | none => 0
      | some a => κ*(x a)^3 := by
  unfold retainedActive
  cases hact : active.map (equiv E G).symm with
  | none => rfl
  | some q => cases q <;> rfl

theorem deletedScore_eq_coarse (E : Kinds → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (active : Option Data) (κ : ℝ)
    (z : Roots → ℝ) (x : Data → ℝ) (w : ℝ) :
    ActualDecoratedAmbiguityDeletion.deletedScore (splitGraph E G) κ
      (active.map (equiv E G).symm) z (fun a : Declared E G => x a.val) w =
    coarseScore (declaredGraph E G) κ (retainedActive E G active)
      (normalize z w) (normalize (fun a : Declared E G => x a.val) w) := by
  have hpoly : (declaredGraph E G).edgePolynomial
      (Sum.elim (normalize z w) (normalize (fun a : Declared E G => x a.val) w)) =
      (splitGraph E G).edgePolynomial (PhysicalDeletionPolynomial.deletedWeights z
        (fun a : Declared E G => x a.val) w) := by
    apply RootedDataEmbedding.edgePolynomial (splitGraph E G) Function.Embedding.inl
      (normalize z w) (Sum.elim (normalize (fun a : Declared E G => x a.val) w) (fun _ => 0))
    intro q hq
    cases q with
    | inl a => exact False.elim (hq ⟨a,rfl⟩)
    | inr b => rfl
  rw [ActualDecoratedAmbiguityDeletion.deletedScore,← hpoly,retainedReward_eq_coarse]
  cases retainedActive E G active <;> simp only [coarseScore]

variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {n : ℕ} (P : RGraph (Fin n) 3)
  (S : ScalarData Roots (Kind State terminal) Module)
  [Nonempty (Roots ⊕ Kind State terminal)]

local notation "E" => codePairs S.codes

/-- The real candidate deletion, with its exact linear gain, already
works below the macro maximum. No active payload is invented if none
survives the singleton declaration restriction. -/
theorem normalize_of_near
    (hmodules : ∀ e,S.modules e = modules terminal initial seed e)
    (G : RGraph (Roots ⊕ Data) 3) (houter : RootShadow.IsOuter G)
    (hG : RootedGraphPatterns.Free
      (StructuralLocalCompiler.rootedFamily terminal initial seed P E S.rootBlock) G)
    (hcover : Covered (outer G) Finset.univ)
    (hlegal : ∀ a,(GuardedRootCode.candidates E G a).Nonempty)
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (z : Roots → ℝ) (x : Data → ℝ) (κ u : ℝ) (active : Option Data)
    (hprob : ProbabilityWeights (Sum.elim z x))
    (hu : 0 ≤ u) (huε : u ≤ 1/6-ε) (hκ : κ ≤ u)
    (hnear : S.macroMaximum-1/(Fintype.card Roots : ℝ)^3 ≤ coarseScore G κ active z x) :
    let w := ambiguousMass E G x
    let z' := normalize z w
    let x' := normalize (fun a : Declared E G => x a.val) w
    w < 1 ∧ ProbabilityWeights (Sum.elim z' x') ∧
      S.ambiguityGap*w ≤ coarseScore (declaredGraph E G) κ (retainedActive E G active) z' x' -
        coarseScore G κ active z x ∧
      coarseScore G κ active z x ≤ coarseScore (declaredGraph E G) κ (retainedActive E G active) z' x' := by
  classical
  let H := splitGraph E G
  let d : Declared E G → ℝ := fun a => x a.val
  let b : Ambiguous E G → ℝ := fun a => x a.val
  let act := active.map (equiv E G).symm
  let w := ambiguousMass E G x
  have hz : ∀ r,0 ≤ z r := fun r => hprob.1 (.inl r)
  have hd : ∀ a,0 ≤ d a := fun a => hprob.1 (.inr a.val)
  have hb : ∀ a,0 ≤ b a := fun a => hprob.1 (.inr a.val)
  have hsum : (∑ a,d a)+(∑ a,b a) = ∑ a : Data,x a := by
    calc
      _ = ∑ a : Declared E G ⊕ Ambiguous E G,Sum.elim d b a := by
        rw [Fintype.sum_sum_type]
        rfl
      _ = _ := Fintype.sum_equiv (equiv E G) _ _ (by intro a;cases a <;> rfl)
  have hmass : rootMass z+((∑ a,d a)+(∑ a,b a)) = 1 := by
    rw [hsum]
    simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,rootMass] using hprob.2
  have ho : RootShadow.IsOuter H := RootedDataEmbedding.isOuter G _ houter
  have hf := RootedDataEmbedding.free _ G (equiv E G).toEmbedding hG
  have hc : Covered (outer H) Finset.univ := by
    rw [RootedDataRestriction.outer_eq H ho]
    apply RootedDataEmbedding.covered G _ Finset.univ
    · simpa only [RootedDataRestriction.outer_eq G houter] using hcover
    · exact fun _ => Finset.mem_univ _
  have hdecl : ∀ a,GuardedRootCode.candidates E (outer H) (Sum.inl a) = {kind E G a} := by
    intro a
    rw [RootedDataRestriction.candidates_outer,split_candidates]
    exact candidates_declared E G a
  have hamb : ∀ a,2 ≤ (GuardedRootCode.candidates E H (Sum.inr a)).card := by
    intro a
    rw [split_candidates]
    exact candidates_ambiguous E G hlegal a
  have hscore : ActualDecoratedAmbiguityDeletion.score H κ act z d b = coarseScore G κ active z x :=
    split_score E G κ active z x
  have hdel := StructuralAmbiguityDeletion.deletion_gain terminal initial seed P S hmodules
    H ho hf hc (kind E G) hdecl ε L h hamb z d b κ u act hz hd hb hu huε hκ hmass
    (by rwa [hscore])
  have hdp : ProbabilityWeights (Sum.elim (normalize z w) (normalize d w)) := by
    exact RootedDataEmbedding.probability Function.Embedding.inl
      (normalize z w) (Sum.elim (normalize d w) (fun _ : Ambiguous E G => 0))
      (fun a ha => by cases a with
        | inl a => exact False.elim (ha ⟨a,rfl⟩)
        | inr b => rfl) hdel.2.1
  refine ⟨hdel.1,hdp,?_,?_⟩
  · have hg := hdel.2.2.2.1.trans hdel.2.2.1
    simpa only [H,act,d,b,ambiguousMass,hscore,deletedScore_eq_coarse] using hg
  · simpa only [H,act,d,b,ambiguousMass,hscore,deletedScore_eq_coarse] using hdel.2.2.2.2

end TuranUniversality.StructuralThree.ActualDeclaredNormalization
