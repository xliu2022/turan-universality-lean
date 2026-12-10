module

public import TuranUniversality.StructuralThree.BlockMatchingCatalogue

@[expose] public section

/-! # Rigid root codes for arbitrary prescribed block sizes

The construction assumes only numerical lower bounds on each block.
Its global rigidity proof derives the permutation of the actual cycle
blocks and then uses the unequal three-chord markers to fix each block
and every root. Neither a code-system existence assumption nor a
block-preservation assumption is present.
-/

namespace TuranUniversality.StructuralThree.RigidBlockCodes

open Weighted MarkedMatchingCatalogue BlockMatchingCatalogue AlternatingCycleHamiltonian
open MarkedCyclePairings CycleChordSemantics MarkedChordRigidity

theorem distanceTwo_map_mixed (n m : ℕ) [NeZero n] [NeZero m]
    (f : Roots n ≃ Roots m)
    (hcycle : ∀ a b, (cycleUnion n).Adj a b → (cycleUnion m).Adj (f a) (f b))
    {a b : Roots n} (hab : (distanceTwo n).Adj a b) :
    (distanceTwo m).Adj (f a) (f b) := by
  obtain ⟨hne,c,h₁,h₂⟩ := (distanceTwo_iff n a b).mp hab
  exact (distanceTwo_iff m (f a) (f b)).mpr
    ⟨fun h => hne (f.injective h),f c,hcycle _ _ h₁,hcycle _ _ h₂⟩

theorem mixed_marker_rigidity (n m e e' : ℕ) [NeZero n] [NeZero m]
    (he : 8+2*e<n) (he' : 8+2*e'<m)
    (f : Roots n ≃ Roots m)
    (hcycle : ∀ a b, (cycleUnion n).Adj a b → (cycleUnion m).Adj (f a) (f b))
    (hmarks : ∀ p ∈ markerPairs n e (by omega), p.image f∈markerPairs m e' (by omega)) :
    (∀ a, HEq (f a) a) ∧ e=e' := by
  have hcard := Fintype.card_congr f
  simp only [Roots,Fintype.card_sum,Fintype.card_fin] at hcard
  have hnm : n=m := by omega
  subst m
  obtain ⟨hfix,heq⟩ := rigid_of_chord_images n e e' he he' f hcycle hmarks
  exact ⟨fun a => heq_of_eq (hfix a),heq⟩

namespace Blocks

variable {k r : ℕ} {n : Fin k → ℕ} [∀ b, NeZero (n b)] (C : BlockMatchingCatalogue.Blocks k r n)

theorem restrict_markers
    (f : DisjointCycleBlocks.BlockRoots n ≃ DisjointCycleBlocks.BlockRoots n)
    (hf : ∀ a b, (DisjointCycleBlocks.cycle n).Adj a b ↔
      (DisjointCycleBlocks.cycle n).Adj (f a) (f b))
    (hmap : PerfectPairing.Maps f (C.matching ⟨2,by omega⟩) (C.matching ⟨2,by omega⟩))
    (b : Fin k) :
    ∀ p∈markerPairs (n b) b.val (by have := C.large b; omega),
      p.image (DisjointCycleBlocks.restrict n f hf b) ∈
        markerPairs (n (DisjointCycleBlocks.blockEquiv n f hf b))
          (DisjointCycleBlocks.blockEquiv n f hf b).val
          (by have := C.large (DisjointCycleBlocks.blockEquiv n f hf b); omega) := by
  intro p hpMark
  have hp := (C.block b).contains_marks hpMark
  obtain ⟨x,hx,y,hy,hD⟩ := ((C.block b).exactly_marks p hp).mpr hpMark
  have hlocal := C.restrict_third f hf hmap b
  apply ((C.block (DisjointCycleBlocks.blockEquiv n f hf b)).exactly_marks _
    (hlocal.image_mem hp)).mp
  refine ⟨_,Finset.mem_image.mpr ⟨x,hx,rfl⟩,_,Finset.mem_image.mpr ⟨y,hy,rfl⟩,?_⟩
  exact distanceTwo_map_mixed _ _ (DisjointCycleBlocks.restrict n f hf b)
    (DisjointCycleBlocks.restrict_cycle n f hf b) hD

theorem rigid_of_matching_images (hk : 0<k)
    (f : DisjointCycleBlocks.BlockRoots n ≃ DisjointCycleBlocks.BlockRoots n)
    (i₀ i₁ i₂ : Fin (r+3))
    (h₀ : PerfectPairing.Maps f (C.matching ⟨0,by omega⟩) (C.matching i₀))
    (h₁ : PerfectPairing.Maps f (C.matching ⟨1,by omega⟩) (C.matching i₁))
    (h₂ : PerfectPairing.Maps f (C.matching ⟨2,by omega⟩) (C.matching i₂)) :
    ∀ a, f a=a := by
  have hf := C.cycle_map hk f i₀ i₁ h₀ h₁
  have hi₂ : i₂=⟨2,by omega⟩ := Fin.ext (C.third_index hk f hf i₂ h₂)
  rw [hi₂] at h₂
  rintro ⟨b,x⟩
  let b' := DisjointCycleBlocks.blockEquiv n f hf b
  let g := DisjointCycleBlocks.restrict n f hf b
  have hlocal := mixed_marker_rigidity (n b) (n b') b.val b'.val
    (C.large b) (C.large b') g (DisjointCycleBlocks.restrict_cycle n f hf b)
    (restrict_markers C f hf h₂ b)
  have hb : b'=b := Fin.ext hlocal.2.symm
  calc
    f ⟨b,x⟩=Sigma.mk b' (g x) := (DisjointCycleBlocks.restrict_eq n f hf b x).symm
    _=Sigma.mk b x := Sigma.ext hb (hlocal.1 x)

theorem rigid_of_code_images (hk : 0<k)
    (f : DisjointCycleBlocks.BlockRoots n ≃ DisjointCycleBlocks.BlockRoots n)
    (i₀ i₁ i₂ : Fin (r+3))
    (h₀ : (C.matching ⟨0,by omega⟩).code.image (fun p => p.image f)=(C.matching i₀).code)
    (h₁ : (C.matching ⟨1,by omega⟩).code.image (fun p => p.image f)=(C.matching i₁).code)
    (h₂ : (C.matching ⟨2,by omega⟩).code.image (fun p => p.image f)=(C.matching i₂).code) :
    f=Equiv.refl _ :=
  Equiv.ext (rigid_of_matching_images C hk f i₀ i₁ i₂ (PerfectPairing.Maps.of_code_image h₀)
    (PerfectPairing.Maps.of_code_image h₁) (PerfectPairing.Maps.of_code_image h₂))

theorem hamiltonian_in_block (b : Fin k) :
    (((C.matching ⟨0,by omega⟩).graph ⊔ (C.matching ⟨1,by omega⟩).graph).comap (Sigma.mk b)).IsHamiltonian := by
  have heq : ((C.matching ⟨0,by omega⟩).graph ⊔
      (C.matching ⟨1,by omega⟩).graph).comap (Sigma.mk b)=cycleUnion (n b) := by
    ext x y
    change (_ ∨ _) ↔ (_ ∨ _)
    rw [C.graph_same,C.graph_same,(C.block b).first_eq,(C.block b).second_eq]
    rfl
  rw [heq]
  exact AlternatingCycleHamiltonian.isHamiltonian (n b) (by have := C.large b; omega)

end Blocks

def ThreeCodeRigid {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (hm : 3≤m) (C : CodeSystem V (Fin m)) : Prop :=
  ∀ f : V ≃ V,
    (∃ i, (C.missing ⟨0,by omega⟩).code.image (fun p => p.image f)=(C.missing i).code) →
    (∃ i, (C.missing ⟨1,by omega⟩).code.image (fun p => p.image f)=(C.missing i).code) →
    (∃ i, (C.missing ⟨2,by omega⟩).code.image (fun p => p.image f)=(C.missing i).code) →
    f=Equiv.refl _

/-- A multi-block rigid code system under the precise numerical margins
from the root-code lemma. Each prescribed block has exactly `2*n b`
roots. Only positivity of the number of blocks and `m ≥ 3` are needed
besides the two displayed lower bounds. -/
theorem exists_rigid_block_codes (k m : ℕ) (n : Fin k → ℕ) (hk : 0<k) (hm : 3≤m)
    (hsize : ∀ b, 16*m+64≤2*n b) (hblocks : ∀ b, 8*k+40≤2*n b) :
    ∃ C : CodeSystem (DisjointCycleBlocks.BlockRoots n) (Fin m),
      (∀ i p, p∈(C.missing i).pairs → ∀ a∈p, ∀ b∈p, a.fst=b.fst) ∧
      ThreeCodeRigid hm C ∧
      ∀ b : Fin k,
        (((C.missing ⟨0,by omega⟩).graph ⊔ (C.missing ⟨1,by omega⟩).graph).comap (Sigma.mk b)).IsHamiltonian := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hm
  have hmEq : m=r+3 := by omega
  clear hr
  subst m
  let _ : ∀ b, NeZero (n b) := fun b => ⟨by have h := hsize b; omega⟩
  have hlarge : ∀ b : Fin k, 8+2*b.val<n b := by
    intro b
    have hb := b.isLt
    have hs := hblocks b
    omega
  obtain ⟨C⟩ := exists_blocks k r n hlarge hsize
  refine ⟨C.codes,?_,?_,?_⟩
  · intro i p hp a ha b hb
    exact C.inside i p hp ha hb
  · intro f h₀ h₁ h₂
    obtain ⟨i₀,h₀⟩ := h₀
    obtain ⟨i₁,h₁⟩ := h₁
    obtain ⟨i₂,h₂⟩ := h₂
    exact Blocks.rigid_of_code_images C hk f i₀ i₁ i₂ h₀ h₁ h₂
  · exact Blocks.hamiltonian_in_block C

end TuranUniversality.StructuralThree.RigidBlockCodes
