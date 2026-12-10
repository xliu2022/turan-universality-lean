module

public import TuranUniversality.StructuralThree.ActualCandidatePartition
public import TuranUniversality.StructuralThree.StructuralAmbiguityDeletion

@[expose] public section

/-! # A fully declared actual outer model from positive decorated gain

Singleton and ambiguous carriers are the actual candidate partition. The
numerical deletion theorem changes only weights, then an induced graph
removes the zero ambiguous coordinates. Positive gain forces the original
active decoration to survive on the singleton side.
-/

namespace TuranUniversality.StructuralThree.ActualDeclaredNormalization

open scoped BigOperators
open Weighted RootedGraphSplit DecodedMatchingExtraction StructuralPhysicalTypes
  ActualCandidatePartition AmbiguityDeletion

universe u v w t
variable {Roots : Type u} {Data : Type v} {Kind : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Data] [DecidableEq Data]
  [Fintype Kind] [DecidableEq Kind]

noncomputable def splitGraph (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) :
    RGraph (Roots ⊕ (Declared E G ⊕ Ambiguous E G)) 3 :=
  RootedDataEmbedding.graph G (equiv E G).toEmbedding

noncomputable def declaredGraph (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) : RGraph (Roots ⊕ Declared E G) 3 :=
  RootedDataEmbedding.graph (splitGraph E G) Function.Embedding.inl

noncomputable def ambiguousMass (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (x : Data → ℝ) : ℝ :=
  ∑ b : Ambiguous E G, x b.val

noncomputable def coarseScore (G : RGraph (Roots ⊕ Data) 3) (κ : ℝ)
    (active : Option Data) (z : Roots → ℝ) (x : Data → ℝ) : ℝ :=
  G.edgePolynomial (Sum.elim z x) + match active with
    | none => 0
    | some p => κ*(x p)^3

theorem split_candidates (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (a : Declared E G ⊕ Ambiguous E G) :
    GuardedRootCode.candidates E (splitGraph E G) a =
      GuardedRootCode.candidates E G (equiv E G a) :=
  RootedDataEmbedding.candidates E G (equiv E G).toEmbedding a

theorem declared_candidates (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (a : Declared E G) :
    GuardedRootCode.candidates E (outer (declaredGraph E G)) a = {kind E G a} := by
  rw [RootedDataRestriction.candidates_outer, declaredGraph,
    RootedDataEmbedding.candidates, split_candidates]
  exact candidates_declared E G a

theorem declared_isOuter (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (houter : RootShadow.IsOuter G) :
    RootShadow.IsOuter (declaredGraph E G) :=
  RootedDataEmbedding.isOuter _ _ (RootedDataEmbedding.isOuter _ _ houter)

theorem declared_free (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (F : Finset (RootedGraphPatterns.Packed Roots))
    (hG : RootedGraphPatterns.Free F G) : RootedGraphPatterns.Free F (declaredGraph E G) :=
  RootedDataEmbedding.free _ _ _ (RootedDataEmbedding.free _ _ _ hG)

theorem declared_covered (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (houter : RootShadow.IsOuter G)
    (hcover : Covered (outer G) Finset.univ) :
    Covered (outer (declaredGraph E G)) Finset.univ := by
  rw [RootedDataRestriction.outer_eq _ (declared_isOuter E G houter)]
  apply RootedDataEmbedding.covered _ _ Finset.univ
  · apply RootedDataEmbedding.covered _ _ Finset.univ
    · simpa only [RootedDataRestriction.outer_eq G houter] using hcover
    · exact fun _ => Finset.mem_univ _
  · exact fun _ => Finset.mem_univ _

theorem split_score (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (κ : ℝ) (active : Option Data)
    (z : Roots → ℝ) (x : Data → ℝ) :
    ActualDecoratedAmbiguityDeletion.score (splitGraph E G) κ
      (active.map (equiv E G).symm) z
      (fun d : Declared E G => x d.val) (fun b : Ambiguous E G => x b.val) =
      coarseScore G κ active z x := by
  have hweights : Sum.elim (fun d : Declared E G => x d.val)
      (fun b : Ambiguous E G => x b.val) = x ∘ (equiv E G).toEmbedding := by
    funext d
    cases d <;> rfl
  rw [ActualDecoratedAmbiguityDeletion.score_eq, hweights]
  have hpoly := RootedDataEmbedding.edgePolynomial G (equiv E G).toEmbedding z x
    (fun a ha => False.elim (ha ((equiv E G).surjective a)))
  rw [splitGraph, hpoly]
  cases active with
  | none => rfl
  | some p => simp [coarseScore]

variable {State : Type t} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {n : ℕ} (P : RGraph (Fin n) 3)
  (S : ScalarData Roots (StructuralPhysicalTypes.Kind State terminal) Module)
  [Nonempty (Roots ⊕ StructuralPhysicalTypes.Kind State terminal)]

local notation "E" => codePairs S.codes

/-- Every high positive score has an actual fully declared induced model
with at least the same score and the original active decoration. Every
candidate, every one-root edge, and the inner coefficient remain literal. -/
theorem normalize_of_positive_gain
    (hmodules : ∀ e, S.modules e = modules terminal initial seed e)
    (G : RGraph (Roots ⊕ Data) 3) (houter : RootShadow.IsOuter G)
    (hG : RootedGraphPatterns.Free
      (StructuralLocalCompiler.rootedFamily terminal initial seed P E S.rootBlock) G)
    (hcover : Covered (outer G) Finset.univ)
    (hlegal : ∀ a, (GuardedRootCode.candidates E G a).Nonempty)
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (z : Roots → ℝ) (x : Data → ℝ) (κ u : ℝ) (active : Option Data)
    (hprob : ProbabilityWeights (Sum.elim z x))
    (hu : 0 ≤ u) (huε : u ≤ 1/6-ε) (hκ : κ ≤ u)
    (hgain : S.macroMaximum < coarseScore G κ active z x) :
    ambiguousMass E G x < 1 ∧
      ProbabilityWeights (Sum.elim (normalize z (ambiguousMass E G x))
        (normalize (fun d : Declared E G => x d.val) (ambiguousMass E G x))) ∧
      ∃ p : Declared E G, active = some p.val ∧
        0 < normalize (fun d : Declared E G => x d.val) (ambiguousMass E G x) p ∧
        coarseScore G κ active z x ≤
          (declaredGraph E G).edgePolynomial
            (Sum.elim (normalize z (ambiguousMass E G x))
              (normalize (fun d : Declared E G => x d.val) (ambiguousMass E G x))) +
          κ * (normalize (fun d : Declared E G => x d.val) (ambiguousMass E G x) p)^3 := by
  classical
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
  have hnear : S.macroMaximum - 1/(Fintype.card Roots : ℝ)^3 ≤
      ActualDecoratedAmbiguityDeletion.score H κ act z d b := by
    rw [hscore]
    exact (sub_le_self _ (by positivity)).trans hgain.le
  have hdel := StructuralAmbiguityDeletion.deletion_gain terminal initial seed P S hmodules
    H ho hf hc (kind E G) hdecl ε L h hamb z d b κ u act hz hd hb hu huε hκ hmass hnear
  have hw : w < 1 := hdel.1
  have hdp : ProbabilityWeights (Sum.elim (normalize z w) (normalize d w)) := by
    have hp := RootedDataEmbedding.probability Function.Embedding.inl
      (normalize z w) (Sum.elim (normalize d w) (fun _ : Ambiguous E G => 0))
      (fun a ha => by cases a with
        | inl a => exact False.elim (ha ⟨a,rfl⟩)
        | inr b => rfl) hdel.2.1
    exact hp
  have hpoly : (declaredGraph E G).edgePolynomial (Sum.elim (normalize z w) (normalize d w)) =
      H.edgePolynomial (PhysicalDeletionPolynomial.deletedWeights z d w) := by
    apply RootedDataEmbedding.edgePolynomial H Function.Embedding.inl
      (normalize z w) (Sum.elim (normalize d w) (fun _ => 0))
    intro a ha
    cases a with
    | inl a => exact False.elim (ha ⟨a,rfl⟩)
    | inr b => rfl
  have hret := StructuralAmbiguityDeletion.retained_score_le_phi terminal initial seed P S hmodules
    H ho hf hc (kind E G) hdecl (normalize z w) (normalize d w)
      (normalize_nonneg z w hz hw) (normalize_nonneg d w hd hw)
  have hmacro : S.phi (normalize z w) ((typePartition (kind E G)).mass (normalize d w)) ≤
      S.macroMaximum := by
    apply S.jointPhi_le_macroMaximum (Sum.elim _ _)
    constructor
    · intro a
      cases a with
      | inl r => exact hdp.1 (Sum.inl r)
      | inr A => exact mass_nonneg _ _ (normalize_nonneg d w hd hw) A
    · rw [Fintype.sum_sum_type]
      change rootMass (normalize z w) + typeMass ((typePartition (kind E G)).mass (normalize d w)) = 1
      rw [typeMass_mass]
      simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, rootMass] using hdp.2
  have houtmax : H.edgePolynomial (PhysicalDeletionPolynomial.deletedWeights z d w) ≤
      S.macroMaximum := hret.trans hmacro
  have hnondecrease : coarseScore G κ active z x ≤
      ActualDecoratedAmbiguityDeletion.deletedScore H κ act z d w := by
    simpa only [hscore, w, ambiguousMass, b] using hdel.2.2.2.2
  have hex : ∃ p : Declared E G, act = some (Sum.inl p) := by
    cases ha : act with
    | none =>
      have hh := hnondecrease
      simp only [ActualDecoratedAmbiguityDeletion.deletedScore, ha,
        ActualDecoratedAmbiguityDeletion.retainedReward, add_zero] at hh
      exact False.elim (not_lt_of_ge (hh.trans houtmax) hgain)
    | some p =>
      cases p with
      | inl p => exact ⟨p,rfl⟩
      | inr p =>
        have hh := hnondecrease
        simp only [ActualDecoratedAmbiguityDeletion.deletedScore, ha,
          ActualDecoratedAmbiguityDeletion.retainedReward, add_zero] at hh
        exact False.elim (not_lt_of_ge (hh.trans houtmax) hgain)
  obtain ⟨p,hp⟩ := hex
  have hactive : active = some p.val := by
    have hh := congrArg (Option.map (equiv E G)) hp
    simpa [act, Function.comp_def] using hh
  have hbound : coarseScore G κ active z x ≤
      (declaredGraph E G).edgePolynomial (Sum.elim (normalize z w) (normalize d w)) +
        κ*(normalize d w p)^3 := by
    rw [hpoly]
    simpa only [ActualDecoratedAmbiguityDeletion.deletedScore, hp,
      ActualDecoratedAmbiguityDeletion.retainedReward] using hnondecrease
  have hpositive : 0 < normalize d w p := by
    have hnonneg := hdp.1 (Sum.inr p)
    by_contra hn
    have heq : normalize d w p = 0 := le_antisymm (le_of_not_gt hn) hnonneg
    have hh := hbound
    simp only [heq, zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero, hpoly] at hh
    exact not_lt_of_ge (hh.trans houtmax) hgain
  exact ⟨hw, hdp, p, hactive, hpositive, hbound⟩

end TuranUniversality.StructuralThree.ActualDeclaredNormalization
