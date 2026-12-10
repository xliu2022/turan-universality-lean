module

public import TuranUniversality.StructuralThree.StructuralPhysicalDefect
public import TuranUniversality.StructuralThree.VerticalEffectiveEnergy
public import TuranUniversality.StructuralThree.CausalEnergyComparison
public import TuranUniversality.StructuralThree.StructuralCausalTermination

@[expose] public section

/-! # Full physical-to-effective energy bounds on actual compiled graphs

The global six-times vertical bound is specialized to actual extracted
matchings and the actual time-star forest. Every named missing incidence
is retained in the formal H/V/attachment defect. The resulting eight-times
physical bound controls both a full effective network and the earlier
outgoing-time causal network. No vertical or total energy bound is assumed.
-/

namespace TuranUniversality.StructuralThree.StructuralTimeEnergy

open scoped BigOperators
open StructuralPhysicalTypes DecodedMatchingExtraction RootedGraphSplit
  StructuralHorizontalEnergy StructuralTimeExtraction StructuralLocalCompiler
  StructuralPhysicalDefect Weighted EffectiveEnergy

universe u v w
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  {Data : Type w} [DecidableEq Data]
  {n : ℕ} (P : RGraph (Fin n) 3)
  (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
  (H : RGraph (Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block) H)
  (S : Finset Data) (hcover : Covered (outer H) S)

theorem timeDefect_eq (x : Data → ℝ) :
    VerticalEffectiveEnergy.timeDefect
      (timeHMatching terminal initial seed P E block H hH S hcover)
      (timeBMatching terminal initial seed P E block H hH S hcover) x x x =
    (timeSystem terminal initial seed P E block H hH S hcover).toStarForest.defect x :=
  (actual_star_defect terminal initial seed P E block H hH S hcover x).symm

/-- Full vertical error and both nonexempt missing-incidence sums are
controlled by the actual Jc, Kc and time-star defects. -/
theorem vertical_defect_le_six (x : Data → ℝ) :
    (typedVertical terminal initial seed P E block H hH S hcover).gainDefect 2 x x ≤
      6 * ((jcMatching terminal initial seed P E block H hH S hcover).defect x x +
        (kcMatching terminal initial seed P E block H hH S hcover).defect x x +
        (timeSystem terminal initial seed P E block H hH S hcover).toStarForest.defect x) := by
  have hv := VerticalEffectiveEnergy.complete_gainDefect_le_six
    (jcNonterminal terminal initial seed P E block H hH S hcover)
    (kcMatching terminal initial seed P E block H hH S hcover)
    (timeHMatching terminal initial seed P E block H hH S hcover)
    (timeBMatching terminal initial seed P E block H hH S hcover)
    (routeUnionMatching terminal initial seed P E block H hH S hcover)
    (routeUnionMatching_pairs terminal initial seed P E block H hH S hcover) x x x x
  rw [timeDefect_eq] at hv
  change (typedVertical terminal initial seed P E block H hH S hcover).gainDefect 2 x x ≤
    6 * ((jcNonterminal terminal initial seed P E block H hH S hcover).defect x x +
      (kcMatching terminal initial seed P E block H hH S hcover).defect x x +
      (timeSystem terminal initial seed P E block H hH S hcover).toStarForest.defect x) at hv
  have hj := jcNonterminal_defect_le terminal initial seed P E block H hH S hcover x
  linarith

/-- Named H, V and attachment incidences are each charged separately,
even when two formal roles belong to the same actual master. -/
noncomputable def formalDefect (x : Data → ℝ) : ℝ :=
  (typedHorizontal terminal initial seed P E block H hH S hcover).defect x x +
  (typedVertical terminal initial seed P E block H hH S hcover).gainDefect 2 x x +
  (PhaseAttachment.attachment (phaseSystem terminal initial seed P E block H hH S hcover)).defect x x

/-- The manuscript's full formal eight-times bound, including every
named nonexempt source and target ground. -/
theorem formalDefect_le_eight (x : Data → ℝ) :
    formalDefect terminal initial seed P E block H hH S hcover x ≤
      8 * totalDefect terminal initial seed P E block H hH S hcover x := by
  have hh := StructuralHorizontalEnergy.horizontal_defect_le terminal initial seed P E block H hH S hcover x
  have hv := vertical_defect_le_six terminal initial seed P E block H hH S hcover x
  have ha := PhaseAttachment.defect_le (phaseSystem terminal initial seed P E block H hH S hcover) x
  have hR := (rcMatching terminal initial seed P E block H hH S hcover).defect_nonneg x x
  have hK := (kcMatching terminal initial seed P E block H hH S hcover).defect_nonneg x x
  have hT := (timeSystem terminal initial seed P E block H hH S hcover).toStarForest.defect_nonneg x
  have hJ := (phaseSystem terminal initial seed P E block H hH S hcover).J.defect_nonneg x x
  have hF := (phaseSystem terminal initial seed P E block H hH S hcover).F.defect_nonneg x x
  have hG := (phaseSystem terminal initial seed P E block H hH S hcover).G.defect_nonneg x x
  unfold formalDefect totalDefect PhaseRelations.System.defect
  linarith

/-- The full network preserves separate H/V/attachment edge identifiers;
its ground set is the union of every required missing role. -/
noncomputable def fullNetwork :
    Network Data (((Data × Data) ⊕ (Data × Data)) ⊕ (Data × Data)) :=
  ((HorizontalEffectiveEnergy.unitNetwork
    (typedHorizontal terminal initial seed P E block H hH S hcover)).append
    (GainMatchingDefect.doublingNetwork
      (typedVertical terminal initial seed P E block H hH S hcover))).append
    (HorizontalEffectiveEnergy.attachmentNetwork
      (phaseSystem terminal initial seed P E block H hH S hcover))

theorem fullNetwork_energy_le_formal (x : Data → ℝ) :
    (fullNetwork terminal initial seed P E block H hH S hcover).energy x ≤
      formalDefect terminal initial seed P E block H hH S hcover x := by
  have hsum := ((HorizontalEffectiveEnergy.unitNetwork
    (typedHorizontal terminal initial seed P E block H hH S hcover)).append
    (GainMatchingDefect.doublingNetwork
      (typedVertical terminal initial seed P E block H hH S hcover))).append_energy_le
    (HorizontalEffectiveEnergy.attachmentNetwork
      (phaseSystem terminal initial seed P E block H hH S hcover)) x
  have hhv := (HorizontalEffectiveEnergy.unitNetwork
    (typedHorizontal terminal initial seed P E block H hH S hcover)).append_energy_le
    (GainMatchingDefect.doublingNetwork
      (typedVertical terminal initial seed P E block H hH S hcover)) x
  have hh := HorizontalEffectiveEnergy.unitNetwork_energy_le
    (typedHorizontal terminal initial seed P E block H hH S hcover) x
  have hv := GainMatchingDefect.doublingNetwork_energy_le
    (typedVertical terminal initial seed P E block H hH S hcover) x
  have ha := HorizontalEffectiveEnergy.unitNetwork_energy_le
    (PhaseAttachment.attachment (phaseSystem terminal initial seed P E block H hH S hcover)) x
  unfold fullNetwork formalDefect
  change (HorizontalEffectiveEnergy.attachmentNetwork
    (phaseSystem terminal initial seed P E block H hH S hcover)).energy x ≤ _ at ha
  linarith

theorem fullNetwork_energy_le_eight (x : Data → ℝ) :
    (fullNetwork terminal initial seed P E block H hH S hcover).energy x ≤
      8 * totalDefect terminal initial seed P E block H hH S hcover x :=
  (fullNetwork_energy_le_formal terminal initial seed P E block H hH S hcover x).trans
    (formalDefect_le_eight terminal initial seed P E block H hH S hcover x)

variable [Fintype Data]

/-- The earlier outgoing-time network is a smaller energy. A support
condition handles declared nonterminal positions outside the selected S. -/
theorem causalNetwork_energy_le_formal (x : Data → ℝ)
    (hsupport : ∀ a, a ∉ S → x a = 0) :
    (StructuralCausalTermination.arrows terminal initial seed P E block H hH S hcover).network.energy x ≤
      formalDefect terminal initial seed P E block H hH S hcover x := by
  have he := CausalEnergyComparison.network_energy_le
    (StructuralCausalTermination.arrows terminal initial seed P E block H hH S hcover)
    (typedHorizontal terminal initial seed P E block H hH S hcover)
    (PhaseAttachment.attachment (phaseSystem terminal initial seed P E block H hH S hcover))
    (typedVertical terminal initial seed P E block H hH S hcover) x
    (by simp only [StructuralCausalTermination.arrows,
      horizontal_pairs_eq terminal initial seed P E block H hH S hcover])
    (vertical_pairs_eq terminal initial seed P E block H hH S hcover).symm ?_
  · unfold formalDefect
    linarith
  · intro a ha
    obtain ⟨s,ht,hs⟩ := (StructuralCausalTermination.timeExempt_false_iff
      terminal E (outer H) a).mp ha
    by_cases haS : a ∈ S
    · apply Or.inl
      apply (mem_vertices E (outer H) (nonterminalMasters terminal) S a).mpr
      refine ⟨haS,master terminal s,?_,hs⟩
      exact Finset.mem_image.mpr ⟨⟨s,ht⟩,Finset.mem_univ _,rfl⟩
    · exact Or.inr (hsupport a haS)

theorem causalNetwork_energy_le_eight (x : Data → ℝ)
    (hsupport : ∀ a, a ∉ S → x a = 0) :
    (StructuralCausalTermination.arrows terminal initial seed P E block H hH S hcover).network.energy x ≤
      8 * totalDefect terminal initial seed P E block H hH S hcover x :=
  (causalNetwork_energy_le_formal terminal initial seed P E block H hH S hcover x hsupport).trans
    (formalDefect_le_eight terminal initial seed P E block H hH S hcover x)

end TuranUniversality.StructuralThree.StructuralTimeEnergy
