module

public import TuranUniversality.StructuralThree.StructuralScoreLocalization
public import TuranUniversality.StructuralThree.MacroUniqueness
public import TuranUniversality.Construction.BlockCodes

@[expose] public section

/-! # Actual block-code data with fixed indexed blocks and growing root count

The seven module blocks have `2n` vertices each. Only the unindexed block
grows with `N`, so every localization constant depending on module length
stays fixed while the total number of roots tends to infinity. These are
actual pairwise disjoint perfect-matching codes. No rigid-frame property
of the code permutations is asserted by this construction.
-/

namespace TuranUniversality.StructuralThree.StructuralBlockParameters

open scoped BigOperators
open Weighted StructuralPhysicalTypes

def half (n N : ℕ) : Option Module → ℕ
  | none => N
  | some _ => n

abbrev Roots (n N : ℕ) := Construction.BlockRoots (half n N)

instance half_neZero (n N : ℕ) [NeZero n] [NeZero N] (b : Option Module) :
    NeZero (half n N b) := by
  cases b <;> dsimp [half] <;> infer_instance

theorem roots_card (n N : ℕ) (hn0 : 0 < n) (hN0 : 0 < N) :
    Fintype.card (Roots n N) = 2*(N+7*n) := by
  let : NeZero n := ⟨Nat.ne_of_gt hn0⟩
  let : NeZero N := ⟨Nat.ne_of_gt hN0⟩
  rw [Construction.card_blockRoots]
  simp [half, StructuralPhysicalTypes.Module, mul_comm]

universe u
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)

noncomputable def codeEmbedding (n N : ℕ)
    (hn : Fintype.card (Kind State terminal) ≤ n)
    (hN : Fintype.card (Kind State terminal) ≤ N) (b : Option Module) :
    Kind State terminal ↪ Fin (half n N b) := by
  apply (Fintype.equivFin (Kind State terminal)).toEmbedding.trans
  apply Fin.castLEEmb
  cases b with
  | none => exact hN
  | some e => exact hn

noncomputable def scalar (n N : ℕ) (hn0 : 0 < n) (hN0 : 0 < N)
    (hn : Fintype.card (Kind State terminal) ≤ n)
    (hN : Fintype.card (Kind State terminal) ≤ N) :
    ScalarData (Roots n N) (Kind State terminal) Module := by
  let : NeZero n := ⟨Nat.ne_of_gt hn0⟩
  let : NeZero N := ⟨Nat.ne_of_gt hN0⟩
  exact {
    codes := Construction.blockCodeSystem (half n N) (codeEmbedding terminal n N hn hN)
    rootBlock := Construction.blockLabel (half n N)
    modules := modules terminal initial seed
    missing_block := fun A p hp i hi j hj =>
      Construction.blockCodeSystem_inside (half n N) (codeEmbedding terminal n N hn hN) A p hp hi hj }

theorem scalar_modules (n N : ℕ) (hn0 : 0 < n) (hN0 : 0 < N)
    (hn : Fintype.card (Kind State terminal) ≤ n)
    (hN : Fintype.card (Kind State terminal) ≤ N) (e : Module) :
    (scalar terminal initial seed n N hn0 hN0 hn hN).modules e = modules terminal initial seed e := rfl

theorem moduleRoots_card (n N : ℕ) (hn0 : 0 < n) (hN0 : 0 < N)
    (hn : Fintype.card (Kind State terminal) ≤ n)
    (hN : Fintype.card (Kind State terminal) ≤ N) (e : Module) :
    ((scalar terminal initial seed n N hn0 hN0 hn hN).moduleRoots e).card = 2*n := by
  let : NeZero n := ⟨Nat.ne_of_gt hn0⟩
  let : NeZero N := ⟨Nat.ne_of_gt hN0⟩
  exact Construction.blockFiber_card (half n N) (some e)

theorem rootFiber_card (n N : ℕ) (hn0 : 0 < n) (hN0 : 0 < N)
    (hn : Fintype.card (Kind State terminal) ≤ n)
    (hN : Fintype.card (Kind State terminal) ≤ N) (b : Option Module) :
    ((scalar terminal initial seed n N hn0 hN0 hn hN).rootFiber b).card = 2*half n N b := by
  let : NeZero n := ⟨Nat.ne_of_gt hn0⟩
  let : NeZero N := ⟨Nat.ne_of_gt hN0⟩
  exact Construction.blockFiber_card (half n N) b

/-- A finite real threshold list has one strictly larger natural number. -/
theorem exists_nat_above (s : Finset ℝ) : ∃ N : ℕ, ∀ x ∈ s, x < (N:ℝ) := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨N,hN⟩ := exists_nat_gt (s.sup' hs id)
    exact ⟨N,fun x hx => (Finset.le_sup' id hx).trans_lt hN⟩
  · exact ⟨0,fun x hx => False.elim (hs ⟨x,hx⟩)⟩

/-- Fixed conditions for ambiguity deletion, actual cylinder extraction,
and the already proved uniqueness of the finite macro optimizer. -/
structure Conditions {Root : Type*} [Fintype Root] [DecidableEq Root]
    (S : ScalarData Root (Kind State terminal) Module) (ε u : ℝ) (L : ℕ) : Prop where
  score : StructuralScoreLocalization.Thresholds terminal S ε u L L
  blocks : ∀ b, (S.rootFiber b).Nonempty → 8 ≤ (S.rootFiber b).card
  curvature_base : 64*(Fintype.card (Kind State terminal):ℝ)+16 ≤ (Fintype.card Root:ℝ)
  curvature_modules : 4*(Fintype.card Module:ℝ)*((Fintype.card (Kind State terminal):ℝ)+1)*
    (5*(L:ℝ)+(Fintype.card (Kind State terminal):ℝ)) ≤ (Fintype.card Root:ℝ)

/-- After the required type-count gap has been established, actual cyclic
block codes satisfy every numerical condition. The indexed blocks are
chosen first; the unused baseline block alone absorbs the root thresholds. -/
theorem exists_parameters (ε u : ℝ) (hε : 0 < ε) (hεupper : ε ≤ 1/6)
    (hεmass : 2 ≤ ε*(Fintype.card (Kind State terminal):ℝ)) :
    ∃ (n N : ℕ) (hn0 : 0 < n) (hN0 : 0 < N)
      (hn : Fintype.card (Kind State terminal) ≤ n)
      (hN : Fintype.card (Kind State terminal) ≤ N),
      Conditions terminal (scalar terminal initial seed n N hn0 hN0 hn hN) ε u (2*n) := by
  classical
  let m := Fintype.card (Kind State terminal)
  let k := Fintype.card Module
  obtain ⟨n,hnB⟩ := exists_nat_above {(m:ℝ),4,256*u*(m:ℝ)}
  have hn : m ≤ n := by exact_mod_cast (hnB (m:ℝ) (by simp)).le
  have hn4 : 4 ≤ n := by exact_mod_cast (hnB 4 (by simp)).le
  have hncore : 256*u*(m:ℝ) < (n:ℝ) := hnB _ (by simp)
  have hn0 : 0 < n := by omega
  let L : ℕ := 2*n
  let C : ℕ := referenceErrorConstant m k L
  let R : ℝ := LocalizationBootstrap.radius ε ((C:ℝ)+1) (2+(k:ℝ)*(L:ℝ))
  let D : ℝ := LocalizationBootstrap.budget ε ((C:ℝ)+1) (2+(k:ℝ)*(L:ℝ))
  let bounds : Finset ℝ := {
    (n:ℝ), 16*(C:ℝ), 3456/ε, 6144*((k:ℝ)*(L:ℝ))^4/ε^3,
    2048*(m:ℝ)*D, 32*(16*D+3*((C:ℝ)+1)),
    256*(64*D+2*R^2), 256*(64*D+4*D/(m:ℝ)),
    64*(m:ℝ)+16, 4*(k:ℝ)*((m:ℝ)+1)*(5*(L:ℝ)+(m:ℝ)) }
  obtain ⟨N,hNbig⟩ := exists_nat_above bounds
  have hnN : n ≤ N := by exact_mod_cast (hNbig (n:ℝ) (by simp [bounds])).le
  have hN0 : 0 < N := lt_of_lt_of_le hn0 hnN
  have hN : m ≤ N := hn.trans hnN
  let S := scalar terminal initial seed n N hn0 hN0 hn hN
  have hqN : (N:ℝ) ≤ (Fintype.card (Roots n N):ℝ) := by
    rw [roots_card n N hn0 hN0]
    exact_mod_cast (show N ≤ 2*(N+7*n) by omega)
  have hbound (r : ℝ) (hr : r ∈ bounds) : r < (Fintype.card (Roots n N):ℝ) :=
    (hNbig r hr).trans_le hqN
  have hD : S.localizationBudget L ε = D := rfl
  have hR : S.localizationRadius L ε = R := rfl
  have hblocks (e : Module) : (S.moduleRoots e).card = L :=
    moduleRoots_card terminal initial seed n N hn0 hN0 hn hN e
  have hamb : AmbiguityThresholds S ε L := by
    constructor
    · have hh := kind_card_ge_three terminal
      omega
    · exact hε
    · exact hεupper
    · exact hεmass
    · intro e
      exact (hblocks e).le
    · have hh := (hbound (16*(C:ℝ)) (by simp [bounds])).le
      exact_mod_cast hh
    · have hh := (div_lt_iff₀ hε).mp (hbound (3456/ε) (by simp [bounds]))
      nlinarith
    · have hh := (div_lt_iff₀ (pow_pos hε 3)).mp
        (hbound (6144*((k:ℝ)*(L:ℝ))^4/ε^3) (by simp [bounds]))
      change 6144*((k:ℝ)*(L:ℝ))^4 ≤ ε^3*(Fintype.card (Roots n N):ℝ)
      nlinarith only [hh]
    · rw [hD]
      exact (hbound (2048*(m:ℝ)*D) (by simp [bounds])).le
    · rw [hD]
      exact (hbound _ (by simp [bounds, C, m, k])).le
  refine ⟨n,N,hn0,hN0,hn,hN,?_,?_,?_,?_⟩
  · refine ⟨hamb,?_,?_,?_,?_⟩
    · rw [hD,hR]
      exact hbound _ (by simp [bounds])
    · rw [hD]
      exact hbound _ (by simp [bounds,m])
    · intro e
      exact (hblocks e).ge
    · change 512*u*(m:ℝ) < (2*n:ℕ)
      push_cast
      nlinarith only [hncore]
  · intro b _
    rw [rootFiber_card terminal initial seed n N hn0 hN0 hn hN]
    cases b <;> dsimp [half] <;> omega
  · exact (hbound _ (by simp [bounds,m])).le
  · exact (hbound (4*(k:ℝ)*((m:ℝ)+1)*(5*(L:ℝ)+(m:ℝ))) (by simp [bounds])).le

theorem Conditions.unique_positive_maximizer {Root : Type*} [Fintype Root] [DecidableEq Root]
    (S : ScalarData Root (Kind State terminal) Module) (ε u : ℝ) (L : ℕ)
    (h : Conditions terminal S ε u L) :
    ∃! p : Root ⊕ Kind State terminal → ℝ, ProbabilityWeights p ∧
      S.jointPhi p = S.macroMaximum ∧ (∀ a, 0 < p a) ∧
      S.BlockConstant (fun r => p (Sum.inl r)) := by
  exact S.existsUnique_positive_phi_maximizer ε L h.score.ambiguity.kinds_pos
    h.score.ambiguity.epsilon_pos h.score.ambiguity.epsilon_le h.score.ambiguity.epsilon_mass
    h.score.ambiguity.module_bound h.score.ambiguity.reference_size
    h.score.ambiguity.localization_size h.score.ambiguity.quartic_size
    h.score.root_size h.score.type_size h.blocks h.curvature_base h.curvature_modules

end TuranUniversality.StructuralThree.StructuralBlockParameters
