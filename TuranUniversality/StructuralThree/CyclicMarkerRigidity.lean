module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

@[expose] public section

/-! # Rigidity of three unevenly spaced markers on a cyclic graph

An injective map preserving the two cyclic neighbors is a translation
or a reflection. The explicit marker sets `{1,4,M}`, with `8 ≤ M` and
the circle longer than twice the marker span, distinguish `M` and have
trivial stabilizer. These are the three centers used by the root code.
-/

namespace TuranUniversality.StructuralThree.CyclicMarkerRigidity

open scoped Fin.NatCast

theorem two_ne_zero (q : ℕ) [NeZero q] (hq : 2<q) : (2 : Fin q)≠0 := by
  intro h
  have hv := congrArg Fin.val h
  change 2%q=0 at hv
  rw [Nat.mod_eq_of_lt hq] at hv
  omega

theorem forward_of_first_step (q : ℕ) [NeZero q] (hq : 2<q)
    (f : Fin q → Fin q) (hinj : Function.Injective f)
    (hstep : ∀ a, f (a+1)=f a+1 ∨ f a=f (a+1)+1)
    (hfirst : f 1=f 0+1) : ∀ a, f a=f 0+a := by
  have hsucc (k : ℕ) : ((k+1 : ℕ) : Fin q)=(k : Fin q)+1 := Nat.cast_succ k
  have hseq (k : ℕ) : f (k : Fin q)=f 0+(k : Fin q) ∧
      f ((k+1 : ℕ) : Fin q)=f 0+((k+1 : ℕ) : Fin q) := by
    induction k with
    | zero =>
      constructor
      · simp
      · simpa using hfirst
    | succ k ih =>
      refine ⟨ih.2,?_⟩
      have hs := hstep (((k+1 : ℕ) : Fin q))
      rw [← hsucc (k+1)] at hs
      rcases hs with hs | hs
      · rw [hs,ih.2]
        rw [hsucc (k+1),add_assoc]
      · have heq : f ((k+1+1 : ℕ) : Fin q)=f (k : Fin q) := by
          apply add_right_cancel (b := (1 : Fin q))
          rw [← hs,ih.1,ih.2]
          simp [Nat.cast_add,add_assoc]
        have harg := hinj heq
        have htwo : (2 : Fin q)=0 := by
          have h' : (k : Fin q)+(2 : Fin q)=(k : Fin q)+0 := by
            simpa [Nat.cast_add,add_assoc] using harg
          exact add_left_cancel h'
        exact False.elim (two_ne_zero q hq htwo)
  intro a
  simpa only [Fin.cast_val_eq_self] using (hseq a.val).1

/-- Every injective cyclic-neighbor preserving map is dihedral. -/
theorem dihedral_form (q : ℕ) [NeZero q] (hq : 2<q)
    (f : Fin q → Fin q) (hinj : Function.Injective f)
    (hstep : ∀ a, f (a+1)=f a+1 ∨ f a=f (a+1)+1) :
    (∀ a, f a=f 0+a) ∨ (∀ a, f a=f 0-a) := by
  have hfirst := hstep 0
  simp only [zero_add] at hfirst
  rcases hfirst with hfirst | hfirst
  · exact Or.inl (forward_of_first_step q hq f hinj hstep hfirst)
  · let g : Fin q → Fin q := fun a => -(f a)
    have hginj : Function.Injective g := fun a b h => hinj (neg_injective h)
    have hgstep : ∀ a, g (a+1)=g a+1 ∨ g a=g (a+1)+1 := by
      intro a
      rcases hstep a with h | h
      · apply Or.inr
        dsimp [g]
        rw [h]
        abel
      · apply Or.inl
        dsimp [g]
        rw [h]
        abel
    have hgfirst : g 1=g 0+1 := by dsimp [g]; rw [hfirst]; abel
    have hg := forward_of_first_step q hq g hginj hgstep hgfirst
    apply Or.inr
    intro a
    have h := congrArg Neg.neg (hg a)
    dsimp [g] at h
    simpa [sub_eq_add_neg,add_comm] using h

def markers (q M : ℕ) (hM : M<q) (h4 : 4<M) : Finset (Fin q) :=
  {⟨1,by omega⟩,⟨4,by omega⟩,⟨M,hM⟩}

theorem mem_markers_iff (q M : ℕ) (hM : M<q) (h4 : 4<M) (a : Fin q) :
    a ∈ markers q M hM h4 ↔ a.val=1 ∨ a.val=4 ∨ a.val=M := by
  simp [markers,Fin.ext_iff]

theorem translation_markers (q M N : ℕ) [NeZero q]
    (hM : 8≤M) (hN : 8≤N) (hqM : 2*M<q) (hqN : 2*N<q)
    (a : Fin q)
    (h₁ : a+(⟨1,by omega⟩ : Fin q) ∈ markers q N (by omega) (by omega))
    (h₄ : a+(⟨4,by omega⟩ : Fin q) ∈ markers q N (by omega) (by omega))
    (hₘ : a+(⟨M,by omega⟩ : Fin q) ∈ markers q N (by omega) (by omega)) :
    a=0 ∧ M=N := by
  rw [mem_markers_iff] at h₁ h₄ hₘ
  change (a.val+1)%q=1 ∨ (a.val+1)%q=4 ∨ (a.val+1)%q=N at h₁
  change (a.val+4)%q=1 ∨ (a.val+4)%q=4 ∨ (a.val+4)%q=N at h₄
  change (a.val+M)%q=1 ∨ (a.val+M)%q=4 ∨ (a.val+M)%q=N at hₘ
  have hnowrap₁ : a.val+1<q := by
    by_contra h
    have heq : a.val+1=q := by have ha := a.isLt; omega
    rw [heq,Nat.mod_self] at h₁
    omega
  rw [Nat.mod_eq_of_lt hnowrap₁] at h₁
  have habound : a.val≤N-1 := by omega
  have hnowrap₄ : a.val+4<q := by omega
  have hnowrapₘ : a.val+M<q := by omega
  rw [Nat.mod_eq_of_lt hnowrap₄] at h₄
  rw [Nat.mod_eq_of_lt hnowrapₘ] at hₘ
  have ha : a.val=0 ∧ M=N := by omega
  exact ⟨Fin.ext (by simpa using ha.1),ha.2⟩

theorem reflection_not_markers (q M N : ℕ) [NeZero q]
    (hM : 8≤M) (hN : 8≤N) (hqM : 2*M<q) (hqN : 2*N<q)
    (a : Fin q)
    (h₁ : a-(⟨1,by omega⟩ : Fin q) ∈ markers q N (by omega) (by omega))
    (h₄ : a-(⟨4,by omega⟩ : Fin q) ∈ markers q N (by omega) (by omega))
    (hₘ : a-(⟨M,by omega⟩ : Fin q) ∈ markers q N (by omega) (by omega)) : False := by
  rw [mem_markers_iff] at h₁ h₄ hₘ
  have haM : M≤a.val := by
    by_contra h
    have hlt : a < (⟨M,by omega⟩ : Fin q) := by exact_mod_cast (show a.val<M by omega)
    rw [Fin.coe_sub_iff_lt.mpr hlt] at hₘ
    simp only at hₘ
    have ha := a.isLt
    omega
  rw [Fin.sub_val_of_le (show (⟨1,by omega⟩ : Fin q)≤a by exact_mod_cast (show 1≤a.val by omega))] at h₁
  rw [Fin.sub_val_of_le (show (⟨4,by omega⟩ : Fin q)≤a by exact_mod_cast (show 4≤a.val by omega))] at h₄
  rw [Fin.sub_val_of_le (show (⟨M,by omega⟩ : Fin q)≤a by exact_mod_cast haM)] at hₘ
  simp only at h₁ h₄ hₘ
  omega

/-- Cyclic maps carrying all three centers into another such triple
fix every vertex and identify the block marker parameter. -/
theorem rigid_markers (q M N : ℕ) [NeZero q]
    (hM : 8≤M) (hN : 8≤N) (hqM : 2*M<q) (hqN : 2*N<q)
    (f : Fin q → Fin q) (hinj : Function.Injective f)
    (hstep : ∀ a, f (a+1)=f a+1 ∨ f a=f (a+1)+1)
    (hmarks : ∀ a ∈ markers q M (by omega) (by omega),
      f a ∈ markers q N (by omega) (by omega)) :
    (∀ a, f a=a) ∧ M=N := by
  have h₁ := hmarks ⟨1,by omega⟩ (by simp [markers])
  have h₄ := hmarks ⟨4,by omega⟩ (by simp [markers])
  have hₘ := hmarks ⟨M,by omega⟩ (by simp [markers])
  rcases dihedral_form q (by omega) f hinj hstep with h | h
  · rw [h] at h₁ h₄ hₘ
    obtain ⟨ha,hMN⟩ := translation_markers q M N hM hN hqM hqN (f 0) h₁ h₄ hₘ
    exact ⟨fun a => by rw [h a,ha,zero_add],hMN⟩
  · rw [h] at h₁ h₄ hₘ
    exact False.elim (reflection_not_markers q M N hM hN hqM hqN (f 0) h₁ h₄ hₘ)

end TuranUniversality.StructuralThree.CyclicMarkerRigidity
