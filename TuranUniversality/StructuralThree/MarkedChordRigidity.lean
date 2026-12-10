module

public import TuranUniversality.StructuralThree.AlternatingCycleCoordinates
public import TuranUniversality.StructuralThree.PairingPermutation

@[expose] public section

/-! # Rigidity from the actual three marked root chords -/

namespace TuranUniversality.StructuralThree.MarkedChordRigidity

open Weighted Construction AlternatingCycleHamiltonian AlternatingCycleCoordinates
open MarkedCyclePairings

theorem center_adj (n : ℕ) [NeZero n] (c : Fin (2*n)) (a : Fin n ⊕ Fin n)
    (ha : a ∈ chord n c) : (cycleUnion n).Adj (vertex c) a := by
  rcases (show a=vertex (c-1) ∨ a=vertex (c+1) by
    simpa only [chord,Finset.mem_insert,Finset.mem_singleton] using ha) with rfl | rfl
  · simpa only [sub_add_cancel] using (next_adj n (c-1)).symm
  · exact next_adj n c

theorem center_unique (n : ℕ) [NeZero n] (hn : 2<n) (c : Fin (2*n))
    (x : Fin n ⊕ Fin n) (hx : ∀ a ∈ chord n c, (cycleUnion n).Adj x a) :
    x=vertex c := by
  obtain ⟨d,rfl⟩ := (vertex_bijective n).surjective x
  have hleft := (adjacency_iff n hn d (c-1)).mp (hx _ (by simp [chord]))
  have hright := (adjacency_iff n hn d (c+1)).mp (hx _ (by simp [chord]))
  have hdc : d=c := by
    rcases hleft with hleft | hleft
    · rcases hright with hright | hright
      · exact (add_right_cancel hright).symm
      · have hbad : c-1=((c+1)+1)+1 := by rw [hright] at hleft; exact hleft
        have hbad' := congrArg (fun z : Fin (2*n) => z+1) hbad
        have hzero : ((1 : Fin (2*n))+1+1+1)=0 := by
          have heq : c+((1 : Fin (2*n))+1+1+1)=c+0 := by
            simpa only [sub_add_cancel,add_assoc,add_zero] using hbad'.symm
          exact add_left_cancel heq
        have hv := congrArg Fin.val hzero
        change (((1 % (2*n) + 1 % (2*n)) % (2*n) + 1 % (2*n)) % (2*n) +
          1 % (2*n)) % (2*n)=0 at hv
        rw [Nat.mod_eq_of_lt (show 1<2*n by omega)] at hv
        norm_num only [show (1+1 : ℕ)=2 by omega,Nat.mod_eq_of_lt (show 2<2*n by omega),
          show (2+1 : ℕ)=3 by omega,Nat.mod_eq_of_lt (show 3<2*n by omega),
          show (3+1 : ℕ)=4 by omega,Nat.mod_eq_of_lt (show 4<2*n by omega)] at hv
    · simpa only [sub_add_cancel] using hleft
  rw [hdc]

/-- An actual root permutation carrying cycle edges and the three
actual marked chords into another block of the same size fixes all
roots and identifies the block marker parameter. -/
theorem rigid_of_chord_images (n e e' : ℕ) [NeZero n]
    (he : 8+2*e<n) (he' : 8+2*e'<n)
    (f : (Fin n ⊕ Fin n) ≃ (Fin n ⊕ Fin n))
    (hcycle : ∀ a b, (cycleUnion n).Adj a b → (cycleUnion n).Adj (f a) (f b))
    (hmarks : ∀ p ∈ markerPairs n e (by omega),
      p.image f ∈ markerPairs n e' (by omega)) :
    (∀ a, f a=a) ∧ e=e' := by
  have hn : 2<n := by omega
  let g : Fin (2*n) ≃ Fin (2*n) :=
    (coordinates n).trans (f.trans (coordinates n).symm)
  have hg (a : Fin (2*n)) : vertex (g a)=f (vertex a) := by
    exact (coordinates n).apply_symm_apply _
  have hgstep : ∀ a, g (a+1)=g a+1 ∨ g a=g (a+1)+1 := by
    intro a
    apply (adjacency_iff n hn (g a) (g (a+1))).mp
    rw [hg,hg]
    exact hcycle _ _ (next_adj n a)
  have hgmarks : ∀ c ∈ CyclicMarkerRigidity.markers (2*n) (8+2*e) (by omega) (by omega),
      g c ∈ CyclicMarkerRigidity.markers (2*n) (8+2*e') (by omega) (by omega) := by
    intro c hc
    have hp : chord n c ∈ markerPairs n e (by omega) := by
      rw [marker_chords]
      exact Finset.mem_image.mpr ⟨c,hc,rfl⟩
    have hq := hmarks (chord n c) hp
    rw [marker_chords] at hq
    obtain ⟨d,hd,hdeq⟩ := Finset.mem_image.mp hq
    have hcenter : f (vertex c)=vertex d := by
      apply center_unique n hn d
      intro a ha
      rw [hdeq] at ha
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      exact hcycle _ _ (center_adj n c b hb)
    have heq : g c=d := vertex_injective n ((hg c).trans hcenter)
    simpa only [heq] using hd
  obtain ⟨hfix,hmarkEq⟩ := CyclicMarkerRigidity.rigid_markers (2*n) (8+2*e) (8+2*e')
    (by omega) (by omega) (by omega) (by omega) g g.injective hgstep hgmarks
  refine ⟨?_,by omega⟩
  intro a
  obtain ⟨c,rfl⟩ := (vertex_bijective n).surjective a
  rw [← hg,hfix]

end TuranUniversality.StructuralThree.MarkedChordRigidity
