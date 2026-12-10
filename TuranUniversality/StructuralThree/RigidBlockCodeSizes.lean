module

public import TuranUniversality.StructuralThree.RigidBlockCodes

@[expose] public section

/-! # Exact carrier sizes for the constructed rigid block codes -/

namespace TuranUniversality.StructuralThree.RigidBlockCodeSizes

open Weighted MarkedMatchingCatalogue BlockMatchingCatalogue RigidBlockCodes
open scoped BigOperators

def fiberEquiv {k : ℕ} (n : Fin k → ℕ) (b : Fin k) :
    {a : DisjointCycleBlocks.BlockRoots n // a.fst=b} ≃ Roots (n b) where
  toFun a := a.property ▸ a.val.snd
  invFun x := ⟨⟨b,x⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨c,x⟩,h⟩
    cases h
    rfl
  right_inv := by intro x; rfl

theorem block_card {k : ℕ} (n : Fin k → ℕ) (b : Fin k) :
    (Finset.univ.filter fun a : DisjointCycleBlocks.BlockRoots n => a.fst=b).card=2*n b := by
  rw [← Fintype.card_subtype]
  simpa only [Roots,Fintype.card_sum,Fintype.card_fin,two_mul] using
    Fintype.card_congr (fiberEquiv n b)

theorem total_card {k : ℕ} (n : Fin k → ℕ) :
    Fintype.card (DisjointCycleBlocks.BlockRoots n)=2*∑ b,n b := by
  simp [DisjointCycleBlocks.BlockRoots,Roots,Fintype.card_sigma,Fintype.card_sum,
    Finset.sum_add_distrib,two_mul]

/-- The complete local matching/marker certificate remains available
alongside the proved global rigidity. -/
theorem exists_rigid_blocks (k r : ℕ) (n : Fin k → ℕ) [∀ b, NeZero (n b)]
    (hk : 0<k) (hsize : ∀ b, 16*(r+3)+64≤2*n b) (hblocks : ∀ b, 8*k+40≤2*n b) :
    ∃ C : BlockMatchingCatalogue.Blocks k r n, ThreeCodeRigid (by omega) C.codes := by
  have hlarge : ∀ b : Fin k, 8+2*b.val<n b := by
    intro b
    have hb := b.isLt
    have hs := hblocks b
    omega
  obtain ⟨C⟩ := exists_blocks k r n hlarge hsize
  refine ⟨C,?_⟩
  intro f h₀ h₁ h₂
  obtain ⟨i₀,h₀⟩ := h₀
  obtain ⟨i₁,h₁⟩ := h₁
  obtain ⟨i₂,h₂⟩ := h₂
  exact RigidBlockCodes.Blocks.rigid_of_code_images C hk f i₀ i₁ i₂ h₀ h₁ h₂

theorem exists_rigid_block_codes_of_max (k m : ℕ) (n : Fin k → ℕ) (hk : 0<k) (hm : 3≤m)
    (hsize : ∀ b, max (16*m+64) (8*k+40)≤2*n b) :
    ∃ C : CodeSystem (DisjointCycleBlocks.BlockRoots n) (Fin m),
      (∀ i p, p∈(C.missing i).pairs → ∀ a∈p, ∀ b∈p, a.fst=b.fst) ∧
      ThreeCodeRigid hm C ∧
      ∀ b : Fin k,
        (((C.missing ⟨0,by omega⟩).graph ⊔ (C.missing ⟨1,by omega⟩).graph).comap (Sigma.mk b)).IsHamiltonian :=
  exists_rigid_block_codes k m n hk hm
    (fun b => (le_max_left _ _).trans (hsize b)) (fun b => (le_max_right _ _).trans (hsize b))

end TuranUniversality.StructuralThree.RigidBlockCodeSizes
