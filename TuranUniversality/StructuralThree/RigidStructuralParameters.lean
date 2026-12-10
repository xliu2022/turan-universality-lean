module

public import TuranUniversality.StructuralThree.RigidScalarConstruction

@[expose] public section

/-! # Actual rigid structural parameters

The three rigid codes and all RigidScalarConstruction.scalar localization/curvature inequalities
hold simultaneously for one fixed root system. The module blocks are
chosen first; only the baseline block grows to satisfy root thresholds.
-/

namespace TuranUniversality.StructuralThree.RigidStructuralParameters

open scoped BigOperators
open Weighted StructuralPhysicalTypes StructuralBlockParameters RigidScalarConstruction

universe u
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)

theorem exists_rigid_parameters (ε u : ℝ) (hε : 0 < ε) (hεupper : ε ≤ 1/6)
    (hεmass : 2 ≤ ε*(Fintype.card (Kind State terminal):ℝ)) :
    ∃ (n N : ℕ) (C : IndexedCodes terminal n N) (hC : Inside terminal C),
      RigidBlockCodes.ThreeCodeRigid (kind_card_ge_three terminal) C ∧
      Conditions terminal (RigidScalarConstruction.scalar terminal initial seed C hC) ε u (2*n) := by
  classical
  let m := Fintype.card (Kind State terminal)
  let k := Fintype.card Module
  obtain ⟨n,hnB⟩ := exists_nat_above {8*(m:ℝ)+32,4,256*u*(m:ℝ)}
  have hn : 8*m+32 ≤ n := by exact_mod_cast (hnB (8*(m:ℝ)+32) (by simp)).le
  have hn4 : 4 ≤ n := by exact_mod_cast (hnB 4 (by simp)).le
  have hncore : 256*u*(m:ℝ) < (n:ℝ) := hnB _ (by simp)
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
  have hN : 8*m+32 ≤ N := hn.trans hnN
  obtain ⟨C₀, hC₀, hr⟩ := exists_codes terminal n N hn hN
  let S := RigidScalarConstruction.scalar terminal initial seed C₀ hC₀
  have hqN : (N:ℝ) ≤ (Fintype.card (RigidScalarConstruction.Roots n N):ℝ) := by
    rw [RigidScalarConstruction.roots_card n N]
    exact_mod_cast (show N ≤ 2*(N+7*n) by omega)
  have hbound (r : ℝ) (hr : r ∈ bounds) : r < (Fintype.card (RigidScalarConstruction.Roots n N):ℝ) :=
    (hNbig r hr).trans_le hqN
  have hD : S.localizationBudget L ε = D := rfl
  have hR : S.localizationRadius L ε = R := rfl
  have hblocks (e : Module) : (S.moduleRoots e).card = L :=
    RigidScalarConstruction.moduleRoots_card terminal initial seed C₀ hC₀ e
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
      change 6144*((k:ℝ)*(L:ℝ))^4 ≤ ε^3*(Fintype.card (RigidScalarConstruction.Roots n N):ℝ)
      nlinarith only [hh]
    · rw [hD]
      exact (hbound (2048*(m:ℝ)*D) (by simp [bounds])).le
    · rw [hD]
      exact (hbound _ (by simp [bounds, C, m, k])).le
  refine ⟨n,N,C₀,hC₀,hr,?_,?_,?_,?_⟩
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
    rw [RigidScalarConstruction.rootFiber_card terminal initial seed C₀ hC₀]
    cases b <;> dsimp <;> omega
  · exact (hbound _ (by simp [bounds,m])).le
  · exact (hbound (4*(k:ℝ)*((m:ℝ)+1)*(5*(L:ℝ)+(m:ℝ))) (by simp [bounds])).le

end TuranUniversality.StructuralThree.RigidStructuralParameters
