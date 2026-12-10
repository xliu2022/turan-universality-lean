module

public import TuranUniversality.StructuralThree.StructuralTimeExtraction
public import TuranUniversality.StructuralThree.TwoLeafTimeLinks

@[expose] public section

/-! # Actual time-root link completion from the compiled grammar

The finite leaf-pair rule excludes a time incidence between the two
actual leaves of one star. Together with the exact recorded incidences,
this places every actual time-block pair in the constructed saturated
star link. Its physical pair-weight identity then gives the actual graph
upper bound with the actual time defect.
-/

namespace TuranUniversality.StructuralThree.StructuralTimeLinks

open DecodedGuardedPatterns DecodedMatchingCatalogue DecodedMatchingRules
  DecodedMatchingExtraction ComputationalGrammar ComputationalSemantics ComputationalArrows
  StructuralPhysicalTypes RootedGraphSplit Weighted StructuralTimeExtraction
open scoped BigOperators

universe u v w

set_option backward.isDefEq.respectTransparency false

variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  {Data : Type w} [DecidableEq Data]
  {n : ℕ} (P : RGraph (Fin n) 3)
  (E : Kind State terminal → Finset (Finset Roots))
  (block : Roots → StructuralPhysicalTypes.Block)
  (H : RGraph (Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free
    (StructuralLocalCompiler.rootedFamily terminal initial seed P E block) H)
  (S : Finset Data) (hcover : Covered (outer H) S)

local notation "T" => timeSystem terminal initial seed P E block H hH S hcover

/-- The actual finite forbidden family excludes the edge between the
horizontal and output leaves of every actual common-center star. -/
theorem same_star_leaf_no_time (c h b : Data)
    (hh : (c,h) ∈ (timeHMatching terminal initial seed P E block H hH S hcover).pairs)
    (hb : (c,b) ∈ (timeBMatching terminal initial seed P E block H hH S hcover).pairs) :
    ¬ Relation block (outer H) (some 3) h b := by
  obtain ⟨_,_,hh⟩ := (mem_timeHMatching terminal initial seed P E block H hH S hcover c h).mp hh
  obtain ⟨_,_,hb⟩ := (mem_timeBMatching terminal initial seed P E block H hH S hcover c b).mp hb
  have hfit : Fits E (outer H) (leafPairRoles (schema terminal initial))
      (![c,h,b] : Fin 3 → Data) := by
    intro i
    fin_cases i
    · exact hh.1
    · exact hh.2.1
    · exact hb.2.1
  exact (StructuralLocalCompiler.computational_laws terminal initial seed P E block H hH).leafPair
    (![c,h,b] : Fin 3 → Data) hfit hh.2.2 hb.2.2

theorem sibling_no_time (h b : Data) (hp : (h,b) ∈ (T).siblings.pairs) :
    ¬ Relation block (outer H) (some 3) h b := by
  obtain ⟨c,hch,hcb⟩ := ((T).mem_siblings h b).mp hp
  exact same_star_leaf_no_time terminal initial seed P E block H hH S hcover c h b hch hcb

/-- Every actual center--leaf time incidence is in the constructed
forest; extraction retains the whole typed relation on the chosen support. -/
theorem center_leaf_recorded (c l : Data) (hc : c ∈ (T).X) (hl : l ∈ (T).H ∪ (T).B)
    (hcl : Relation block (outer H) (some 3) c l) : (c,l) ∈ (T).toStarForest.recorded := by
  obtain ⟨hcS,hc⟩ := (mem_vertices E (outer H) (timeCenters terminal initial) S c).mp hc
  apply (mem_actual_star_recorded terminal initial seed P E block H hH S hcover c l).mpr
  rcases Finset.mem_union.mp hl with hl | hl
  · obtain ⟨hlS,hl⟩ := (mem_vertices E (outer H) (timeHorizontals terminal) S l).mp hl
    exact ⟨hcS,hlS,Or.inl ⟨hc,hl,hcl⟩⟩
  · obtain ⟨hlS,hl⟩ := (mem_vertices E (outer H) (outputs terminal) S l).mp hl
    exact ⟨hcS,hlS,Or.inr ⟨hc,hl,hcl⟩⟩

/-- The actual union time-block pairs on the declared time-module domain. -/
noncomputable def timePairs : Finset (Finset Data) :=
  (T).relationPairs (Relation block (outer H) (some 3))

theorem mem_timePairs (p : Finset Data) :
    p ∈ timePairs terminal initial seed P E block H hH S hcover ↔
      ∃ a ∈ (T).X ∪ ((T).H ∪ (T).B), ∃ b ∈ (T).X ∪ ((T).H ∪ (T).B),
        Relation block (outer H) (some 3) a b ∧ {a,b} = p :=
  (T).mem_relationPairs _ p

/-- The actual graph pairs are contained in the physical saturated time
link. The forbidden-leaf rule has been discharged from complete avoidance. -/
theorem actual_time_pairs_subset :
    timePairs terminal initial seed P E block H hH S hcover ⊆ (T).toStarForest.pairs := by
  apply (T).relationPairs_subset
  · intro a b hab
    exact relation_symm block (outer H) (some 3) hab
  · intro a haa
    exact RootShadow.adjacent_irrefl (outer H) a (relation_shadow block (outer H) (some 3) haa)
  · intro c hc l hl hcl
    exact center_leaf_recorded terminal initial seed P E block H hH S hcover c l hc hl hcl
  · intro h b hp
    exact sibling_no_time terminal initial seed P E block H hH S hcover h b hp

/-- The actual time-block pair weight is controlled by the physical
star-forest identity, subtracting its actual time defect. -/
theorem actual_time_pairs_weight_le (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) :
    (∑ p ∈ timePairs terminal initial seed P E block H hH S hcover, ∏ a ∈ p, x a) ≤
      ((∑ c ∈ (T).X, x c)^2 + ((∑ h ∈ (T).H, x h) + (∑ b ∈ (T).B, x b))^2 -
        (T).toStarForest.defect x) / 2 := by
  calc
    _ ≤ ∑ p ∈ (T).toStarForest.pairs, ∏ a ∈ p, x a :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (actual_time_pairs_subset terminal initial seed P E block H hH S hcover)
        (fun p _ _ => Finset.prod_nonneg fun a _ => hx a)
    _ = _ := by
      rw [(T).toStarForest.pairs_weight, Finset.sum_union (T).leaves_disjoint]

/-- The same upper bound with the explicit two-leaf finite energy used
by the effective vertical energy comparison. -/
theorem actual_time_pairs_weight_le_explicit (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) :
    (∑ p ∈ timePairs terminal initial seed P E block H hH S hcover, ∏ a ∈ p, x a) ≤
      ((∑ c ∈ (T).X, x c)^2 + ((∑ h ∈ (T).H, x h) + (∑ b ∈ (T).B, x b))^2 - (T).defect x) / 2 := by
  simpa only [(T).toStarForest_defect] using
    actual_time_pairs_weight_le terminal initial seed P E block H hH S hcover x hx

/-- The literal one-root data pairs of the original graph restricted to
the declared time-module domain. -/
noncomputable def rootPairs (r : Roots) : Finset (Finset Data) :=
  (T).relationPairs (fun a b =>
    ({Sum.inl r, Sum.inr a, Sum.inr b} : Finset (Roots ⊕ Data)) ∈ (outer H).edges)

theorem rootPairs_subset_timePairs (r : Roots) (hr : block r = some 3) :
    rootPairs terminal initial seed P E block H hH S hcover r ⊆
      timePairs terminal initial seed P E block H hH S hcover := by
  intro p hp
  obtain ⟨a,ha,b,hb,he,hp⟩ := ((T).mem_relationPairs _ p).mp hp
  exact (mem_timePairs terminal initial seed P E block H hH S hcover p).mpr
    ⟨a,ha,b,hb,⟨r,hr,he⟩,hp⟩

theorem rootPairs_weight_le (r : Roots) (hr : block r = some 3)
    (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) :
    (∑ p ∈ rootPairs terminal initial seed P E block H hH S hcover r, ∏ a ∈ p, x a) ≤
      ((∑ c ∈ (T).X, x c)^2 + ((∑ h ∈ (T).H, x h) + (∑ b ∈ (T).B, x b))^2 - (T).defect x) / 2 := by
  exact (Finset.sum_le_sum_of_subset_of_nonneg
    (rootPairs_subset_timePairs terminal initial seed P E block H hH S hcover r hr)
    (fun p _ _ => Finset.prod_nonneg fun a _ => hx a)).trans
    (actual_time_pairs_weight_le_explicit terminal initial seed P E block H hH S hcover x hx)

/-- Summing the literal one-root links over a time block keeps the same
actual time defect, multiplied by that block's total root weight. -/
theorem weighted_rootPairs_le (R : Finset Roots) (hR : ∀ r ∈ R, block r = some 3)
    (z : Roots → ℝ) (hz : ∀ r ∈ R, 0 ≤ z r) (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) :
    (∑ r ∈ R, z r * (∑ p ∈ rootPairs terminal initial seed P E block H hH S hcover r,
      ∏ a ∈ p, x a)) ≤
      (∑ r ∈ R, z r) *
        (((∑ c ∈ (T).X, x c)^2 + ((∑ h ∈ (T).H, x h) + (∑ b ∈ (T).B, x b))^2 - (T).defect x) / 2) := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro r hr
  exact mul_le_mul_of_nonneg_left
    (rootPairs_weight_le terminal initial seed P E block H hH S hcover r (hR r hr) x hx) (hz r hr)

end TuranUniversality.StructuralThree.StructuralTimeLinks
