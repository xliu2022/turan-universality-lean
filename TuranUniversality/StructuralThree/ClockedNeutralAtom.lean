module

public import TuranUniversality.StructuralThree.ClockedResultSelection
public import TuranUniversality.StructuralThree.ClockedCoveredExtras

/-! # A covered neutral class is one actual atom -/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedNeutralAtom

open scoped BigOperators
open TuranUniversality.Computation Effective Weighted ClockedFixedParameters ClockedCompletedUpper
  ClockedClosedCore CompletedProfile ClockedResultAmbiguity ClockedResultClosedCore
  StructuralPhysicalTypes RootedGraphSplit DecodedGuardedPatterns

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32000

universe u
variable (p : Parameters) (β : BinaryWord)
  {Data : Type u} [Fintype Data] [DecidableEq Data]

local notation "term" => StructuralClockedMachine.terminal p.padding
local notation "init" => StructuralClockedMachine.initial p.padding
local notation "seed" => StructuralClockedMachine.seed p.padding
local notation "P" => decodeGraph (forbiddenCompiler β)
local notation "E" => codePairs p.scalar.codes
local notation "rules" => StructuralClockedMachine.rules p.padding β

theorem eq_of_declared_neutral (G : RGraph (p.Roots ⊕ Data) 3)
    (hG : RootedGraphPatterns.Free (p.rootedFamily β) G)
    (hcover : DecodedMatchingExtraction.Covered (outer G) Finset.univ)
    (a b : Data)
    (ha : GuardedRootCode.candidates E (outer G) a = {neutral term})
    (hb : GuardedRootCode.candidates E (outer G) b = {neutral term}) : a = b := by
  by_contra hab
  obtain ⟨r,hr⟩ := hcover a (Finset.mem_univ _) b (Finset.mem_univ _) hab
  have hC := StructuralWindowCompiler.causal_avoidance term init seed P E p.scalar.rootBlock rules G hG
  have hL := StructuralCausalRules.local_avoidance term init seed P E p.scalar.rootBlock G hC
  have hallowed := StructuralLocalGrammar.allowed_of_free term init seed E p.scalar.rootBlock
    (outer G) (inner G) (StructuralLocalCompiler.rules_of_free term init seed P E p.scalar.rootBlock G hL)
    (p.scalar.rootBlock r) (neutral term) (neutral term) a b ha hb ⟨r,rfl,hr⟩
  rcases hallowed with hne | hm
  · exact hne rfl
  · cases hh : p.scalar.rootBlock r with
    | none => simp only [hh] at hm
    | some e =>
      rw [hh] at hm
      exact ClockedCoveredExtras.neutral_not_domain p e hm.1

variable (R : ReductionResult p β (Data := Data)) (A : History p β)
  (C : Selection p β R A) (hC : C.HasBounds)

theorem declared_neutral_unique (a b : Carrier p β R)
    (ha : declaredKind p β R a = neutral term)
    (hb : declaredKind p β R b = neutral term) : a = b :=
  eq_of_declared_neutral p β (graph p β R) (graph_free p β R) (graph_covered p β R) a b
    (by rw [graph_declared,ha]) (by rw [graph_declared,hb])

include hC in
/-- The positive neutral reservoir is the weight of one actual original
terminal vertex, not only a positive total of many small atoms. -/
theorem exists_original_neutral_atom (η : ℝ) (hη : 0 ≤ η)
    (hmargin : η < ActualCandidateMass.mass E R.outerGraph
      (fun c => c = {neutral term}) (fun b => R.terminal.weights (.inr b))) :
    ∃ d : Carrier p β R, declaredKind p β R d = neutral term ∧
      ActualCandidateMass.mass E R.outerGraph
        (fun c => c = {neutral term}) (fun b => R.terminal.weights (.inr b)) =
          R.terminal.weights (.inr (toOriginal p β R d)) ∧
      η < R.terminal.weights (.inr (toOriginal p β R d)) := by
  have ht : (typePartition (declaredKind p β R)).mass (dataWeight p β R) (neutral term) =
      reservoir C.weights (neutral term) := by
    have hh := congrFun C.comparison.aggregate_eq (neutral term)
    rw [aggregate, ClockedOptimizers.neutral_core_mass_zero, zero_add] at hh
    exact hh.symm
  have hmass : 0 < (typePartition (declaredKind p β R)).mass (dataWeight p β R) (neutral term) := by
    have hm := hmargin
    rw [C.neutral_original_eq hC, ← ht] at hm
    have hr := sub_pos.mpr (C.retained hC)
    nlinarith
  obtain ⟨d,hd,_⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun d _ => (C.normalized_probability hC).1 (.inr d))).mp hmass
  have hkind : declaredKind p β R d = neutral term := (mem_typePartition _ _ _).mp hd
  have hs : (typePartition (declaredKind p β R)).mass (dataWeight p β R) (neutral term) =
      dataWeight p β R d := by
    unfold TypePartition.mass
    apply Finset.sum_eq_single d
    · intro b hb hbd
      exact (hbd (declared_neutral_unique p β R b d ((mem_typePartition _ _ _).mp hb) hkind)).elim
    · exact fun hn => (hn hd).elim
  have hdret : (1 - ambiguity p β R) * dataWeight p β R d =
      R.terminal.weights (.inr (toOriginal p β R d)) :=
    ActualCandidateNormalization.retained_root
      (fun a : Carrier p β R => OrdinaryDecoratedSupport.dataWeight R a.val)
      (ambiguity p β R) (C.retained hC) d
  have he : ActualCandidateMass.mass E R.outerGraph
      (fun c => c = {neutral term}) (fun b => R.terminal.weights (.inr b)) =
        R.terminal.weights (.inr (toOriginal p β R d)) := by
    rw [C.neutral_original_eq hC, ← ht, hs, hdret]
  exact ⟨d,hkind,he,he ▸ hmargin⟩

end TuranUniversality.StructuralThree.ClockedNeutralAtom
