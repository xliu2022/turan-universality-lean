module

public import TuranUniversality.StructuralThree.ClockedResultHeavyAtoms

/-! # Every original terminal atom outside the named roles is quantitatively small -/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedResultClosedCore.Selection

open scoped BigOperators
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  ClockedClosedCore CompletedProfile StructuralPhysicalTypes ClockedResultAmbiguity

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000

universe u
variable {p : Parameters} {β : BinaryWord}
  {Data : Type u} [Fintype Data] [DecidableEq Data]
  {R : ReductionResult p β (Data := Data)} {A : History p β}
  (C : Selection p β R A) (d : Carrier p β R)
  (hd : declaredKind p β R d = neutral (StructuralClockedMachine.terminal p.padding))

theorem original_weight_le_of_not_named (ε : ℝ) (hε : 0 ≤ ε)
    (hamb : ambiguity p β R ≤ ε)
    (hsquares : ∀ I : Finset Data,
      (∀ b ∈ I,∃ k : p.PhysicalKinds,
        GuardedRootCode.candidates (codePairs p.scalar.codes) R.outerGraph b = {k} ∧
          k ≠ neutral (StructuralClockedMachine.terminal p.padding)) →
      ∑ b ∈ I,(C.originalExteriorWeight b)^2 ≤ ε)
    (b : Data) (hb : b ∉ Finset.univ.image (C.namedDataEmbedding d hd)) :
    R.terminal.weights (.inr b) ≤ ε + Real.sqrt ε := by
  classical
  by_cases hpos : 0 < R.terminal.weights (.inr b)
  swap
  · exact (le_of_not_gt hpos).trans (add_nonneg hε (Real.sqrt_nonneg ε))
  by_cases hc : (GuardedRootCode.candidates (codePairs p.scalar.codes) R.outerGraph b).card = 1
  swap
  · exact (original_weight_le_ambiguity p β R b hc).trans
      (hamb.trans (le_add_of_nonneg_right (Real.sqrt_nonneg ε)))
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp hc
  have hkn : k ≠ neutral (StructuralClockedMachine.terminal p.padding) := by
    intro he
    obtain ⟨b',hb',hkind⟩ := exists_declared_of_positive p β R b k hpos hk
    have hsame := ClockedNeutralAtom.declared_neutral_unique p β R b' d (hkind.trans he) hd
    apply hb
    exact Finset.mem_image.mpr ⟨.inr (),Finset.mem_univ _,by
      change toOriginal p β R d = b
      rwa [hsame] at hb'⟩
  have hcore : b ∉ Finset.univ.image C.originalEmbedding := by
    rintro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    exact hb (Finset.mem_image.mpr ⟨.inl i,Finset.mem_univ _,hi⟩)
  have hext : C.originalExteriorWeight b = R.terminal.weights (.inr b) := by
    change PhysicalSubcoreExterior.outsideWeight (Finset.univ.image C.originalEmbedding)
      (fun a => R.terminal.weights (.inr a)) b = R.terminal.weights (.inr b)
    exact PhysicalSubcoreExterior.outsideWeight_of_notMem _ _ hcore
  have hs := hsquares {b} (by
    intro a ha
    have hab := Finset.mem_singleton.mp ha
    subst a
    exact ⟨k,hk,hkn⟩)
  rw [Finset.sum_singleton,hext] at hs
  have hle : R.terminal.weights (.inr b) ≤ Real.sqrt ε := by
    nlinarith [Real.sq_sqrt hε,Real.sqrt_nonneg ε]
  exact hle.trans (le_add_of_nonneg_left hε)

end TuranUniversality.StructuralThree.ClockedResultClosedCore.Selection
