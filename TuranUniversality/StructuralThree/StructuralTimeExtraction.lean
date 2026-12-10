module

public import TuranUniversality.StructuralThree.StructuralHorizontalEnergy
public import TuranUniversality.StructuralThree.PhysicalComputationalArrows
public import TuranUniversality.StructuralThree.TwoLeafTimeStars

@[expose] public section

/-! # Actual typed time matchings and coherent routes

The three time-related physical matchings are extracted from the compiled
finite forbidden family on a covered support. The nonterminal restriction
of Jc removes whole same-state matching components, so it creates no new
missing incidences. The two actual unit-to-time routes satisfy both
coherence laws; their union is a partial matching and their intersection
is exactly the previously extracted complete vertical certificate.
-/

namespace TuranUniversality.StructuralThree.StructuralTimeExtraction

open DecodedGuardedPatterns DecodedMatchingCatalogue DecodedMatchingRules
  DecodedMatchingExtraction ComputationalGrammar ComputationalArrows
  StructuralPhysicalTypes RootedGraphSplit Weighted StructuralHorizontalEnergy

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

noncomputable def kcMatching :
    PartialMatching (vertices E (outer H) (nonterminalMasters terminal) S)
      (vertices E (outer H) (outputs terminal) S) :=
  capacityMatching E block (outer H) (inner H) (schema terminal initial) S
    (StructuralLocalCompiler.computational_free terminal initial seed P E block H hH) hcover
    (nonterminalMasters terminal) (outputs terminal) (some 2) 4 5 rfl rfl

noncomputable def timeHMatching :
    PartialMatching (vertices E (outer H) (timeCenters terminal initial) S)
      (vertices E (outer H) (timeHorizontals terminal) S) :=
  capacityMatching E block (outer H) (inner H) (schema terminal initial) S
    (StructuralLocalCompiler.computational_free terminal initial seed P E block H hH) hcover
    (timeCenters terminal initial) (timeHorizontals terminal) (some 3) 6 7 rfl rfl

noncomputable def timeBMatching :
    PartialMatching (vertices E (outer H) (timeCenters terminal initial) S)
      (vertices E (outer H) (outputs terminal) S) :=
  capacityMatching E block (outer H) (inner H) (schema terminal initial) S
    (StructuralLocalCompiler.computational_free terminal initial seed P E block H hH) hcover
    (timeCenters terminal initial) (outputs terminal) (some 3) 8 9 rfl rfl

theorem mem_kcMatching (a b : Data) :
    (a, b) ∈ (kcMatching terminal initial seed P E block H hH S hcover).pairs ↔
      a ∈ S ∧ b ∈ S ∧ UnitK E block (outer H) (schema terminal initial) a b := by
  change (a, b) ∈ pairs E block (outer H)
    (nonterminalMasters terminal) (outputs terminal) (some 2) S ↔ _
  rw [mem_pairs, mem_vertices, mem_vertices]
  unfold UnitK TypedRelation
  change (a ∈ S ∧ _) ∧ (b ∈ S ∧ _) ∧ _ ↔ a ∈ S ∧ b ∈ S ∧ _ ∧ _ ∧ _
  tauto

theorem mem_timeHMatching (a b : Data) :
    (a, b) ∈ (timeHMatching terminal initial seed P E block H hH S hcover).pairs ↔
      a ∈ S ∧ b ∈ S ∧ TimeH E block (outer H) (schema terminal initial) a b := by
  change (a, b) ∈ pairs E block (outer H)
    (timeCenters terminal initial) (timeHorizontals terminal) (some 3) S ↔ _
  rw [mem_pairs, mem_vertices, mem_vertices]
  unfold TimeH TypedRelation
  change (a ∈ S ∧ _) ∧ (b ∈ S ∧ _) ∧ _ ↔ a ∈ S ∧ b ∈ S ∧ _ ∧ _ ∧ _
  tauto

theorem mem_timeBMatching (a b : Data) :
    (a, b) ∈ (timeBMatching terminal initial seed P E block H hH S hcover).pairs ↔
      a ∈ S ∧ b ∈ S ∧ TimeB E block (outer H) (schema terminal initial) a b := by
  change (a, b) ∈ pairs E block (outer H)
    (timeCenters terminal initial) (outputs terminal) (some 3) S ↔ _
  rw [mem_pairs, mem_vertices, mem_vertices]
  unfold TimeB TypedRelation
  change (a ∈ S ∧ _) ∧ (b ∈ S ∧ _) ∧ _ ↔ a ∈ S ∧ b ∈ S ∧ _ ∧ _ ∧ _
  tauto

omit [Fintype Roots] in
/-- Membership in a declared type domain is read from the actual unique
candidate, with no additional labelling function. -/
theorem declaredIn_iff_of_candidate
    (T : Finset (Kind State terminal)) {a : Data} {k : Kind State terminal}
    (ha : GuardedRootCode.candidates E (outer H) a = {k}) :
    DeclaredIn E (outer H) T a ↔ k ∈ T := by
  constructor
  · rintro ⟨l, hl, hal⟩
    have hkl : k = l := Finset.singleton_inj.mp (ha.symm.trans hal)
    exact hkl.symm ▸ hl
  · intro hk
    exact ⟨k, hk, ha⟩

/-- An actual Jc pair is selected on its master side exactly when it is
selected on its horizontal side: the copy-error family forces one state. -/
theorem jc_domain_compat {a b : Data}
    (hab : (a, b) ∈ (jcMatching terminal initial seed P E block H hH S hcover).pairs) :
    a ∈ vertices E (outer H) (nonterminalMasters terminal) S ↔
      b ∈ vertices E (outer H) (timeHorizontals terminal) S := by
  obtain ⟨ha, hb, hj⟩ :=
    (mem_jcMatching terminal initial seed P E block H hH S hcover a b).mp hab
  obtain ⟨s, hca, hcb, _⟩ :=
    (PhysicalComputationalArrows.unitJ_iff_same_state terminal initial E block
      (outer H) (inner H)
      (StructuralLocalCompiler.computational_free terminal initial seed P E block H hH) a b).mp hj
  rw [mem_vertices, mem_vertices,
    declaredIn_iff_of_candidate terminal E H (nonterminalMasters terminal) hca,
    declaredIn_iff_of_candidate terminal E H (timeHorizontals terminal) hcb]
  simp [ha, hb, nonterminalMasters, timeHorizontals]

/-- The actual nonterminal Jc matching, restricted at both ends. -/
noncomputable def jcNonterminal :
    PartialMatching (vertices E (outer H) (nonterminalMasters terminal) S)
      (vertices E (outer H) (timeHorizontals terminal) S) :=
  (jcMatching terminal initial seed P E block H hH S hcover).restrict
    (vertices E (outer H) (nonterminalMasters terminal) S)
    (vertices E (outer H) (timeHorizontals terminal) S)

theorem mem_jcNonterminal (a b : Data) :
    (a, b) ∈ (jcNonterminal terminal initial seed P E block H hH S hcover).pairs ↔
      (a, b) ∈ (jcMatching terminal initial seed P E block H hH S hcover).pairs ∧
        a ∈ vertices E (outer H) (nonterminalMasters terminal) S := by
  rw [jcNonterminal, PartialMatching.mem_restrict]
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · rintro ⟨hab, ha⟩
    exact ⟨hab, ha, (jc_domain_compat terminal initial seed P E block H hH S hcover hab).mp ha⟩

theorem mem_jcNonterminal_iff_target (a b : Data) :
    (a, b) ∈ (jcNonterminal terminal initial seed P E block H hH S hcover).pairs ↔
      (a, b) ∈ (jcMatching terminal initial seed P E block H hH S hcover).pairs ∧
        b ∈ vertices E (outer H) (timeHorizontals terminal) S := by
  rw [mem_jcNonterminal]
  constructor
  · rintro ⟨hab, ha⟩
    exact ⟨hab, (jc_domain_compat terminal initial seed P E block H hH S hcover hab).mp ha⟩
  · rintro ⟨hab, hb⟩
    exact ⟨hab, (jc_domain_compat terminal initial seed P E block H hH S hcover hab).mpr hb⟩

/-- Nonterminal restriction deletes whole matching components. The full
defect, including both unmatched-endpoint sums, cannot increase. -/
theorem jcNonterminal_defect_le (x : Data → ℝ) :
    (jcNonterminal terminal initial seed P E block H hH S hcover).defect x x ≤
      (jcMatching terminal initial seed P E block H hH S hcover).defect x x := by
  apply PartialMatching.restrict_defect_le
  · exact vertices_mono E (outer H) _ _ S (nonterminalMasters_subset terminal)
  · exact vertices_mono E (outer H) _ _ S (timeHorizontals_subset terminal)
  · intro a b hab
    exact jc_domain_compat terminal initial seed P E block H hH S hcover hab

/-- The actual Jc--time-H route through one common horizontal port. -/
noncomputable def horizontalRoute :
    PartialMatching (vertices E (outer H) (nonterminalMasters terminal) S)
      (vertices E (outer H) (timeCenters terminal initial) S) :=
  (jcNonterminal terminal initial seed P E block H hH S hcover).compose
    (timeHMatching terminal initial seed P E block H hH S hcover)

/-- The actual Kc--time-B route through one common output port. -/
noncomputable def outputRoute :
    PartialMatching (vertices E (outer H) (nonterminalMasters terminal) S)
      (vertices E (outer H) (timeCenters terminal initial) S) :=
  (kcMatching terminal initial seed P E block H hH S hcover).compose
    (timeBMatching terminal initial seed P E block H hH S hcover)

theorem mem_horizontalRoute (a b : Data) :
    (a, b) ∈ (horizontalRoute terminal initial seed P E block H hH S hcover).pairs ↔
      HorizontalTimeRoute E block (outer H) (schema terminal initial) S a b := by
  rw [horizontalRoute, PartialMatching.mem_compose]
  constructor
  · rintro ⟨h, hj, ht⟩
    obtain ⟨hj, _⟩ :=
      (mem_jcNonterminal terminal initial seed P E block H hH S hcover a h).mp hj
    obtain ⟨ha, hh, hj⟩ :=
      (mem_jcMatching terminal initial seed P E block H hH S hcover a h).mp hj
    obtain ⟨hb, _, ht⟩ :=
      (mem_timeHMatching terminal initial seed P E block H hH S hcover b h).mp ht
    exact ⟨ha, hb, h, hh, hj, ht⟩
  · rintro ⟨ha, hb, h, hh, hj, ht⟩
    refine ⟨h, ?_, (mem_timeHMatching terminal initial seed P E block H hH S hcover b h).mpr
      ⟨hb, hh, ht⟩⟩
    apply (mem_jcNonterminal_iff_target terminal initial seed P E block H hH S hcover a h).mpr
    exact ⟨(mem_jcMatching terminal initial seed P E block H hH S hcover a h).mpr
      ⟨ha, hh, hj⟩, (mem_vertices E (outer H) (timeHorizontals terminal) S h).mpr ⟨hh, ht.2.1⟩⟩

theorem mem_outputRoute (a b : Data) :
    (a, b) ∈ (outputRoute terminal initial seed P E block H hH S hcover).pairs ↔
      OutputTimeRoute E block (outer H) (schema terminal initial) S a b := by
  rw [outputRoute, PartialMatching.mem_compose]
  simp only [mem_kcMatching, mem_timeBMatching, OutputTimeRoute]
  constructor
  · rintro ⟨h, ⟨ha, hh, hk⟩, ⟨hb, _, ht⟩⟩
    exact ⟨ha, hb, h, hh, hk, ht⟩
  · rintro ⟨ha, hb, h, hh, hk, ht⟩
    exact ⟨h, ⟨ha, hh, hk⟩, ⟨hb, hh, ht⟩⟩

/-- Forward coherence is supplied by the actual compiled family. -/
theorem route_same_target {a b c : Data}
    (hh : (a, b) ∈ (horizontalRoute terminal initial seed P E block H hH S hcover).pairs)
    (hb : (a, c) ∈ (outputRoute terminal initial seed P E block H hH S hcover).pairs) :
    b = c :=
  routes_same_target E block (outer H) (inner H) (schema terminal initial) S
    (StructuralLocalCompiler.computational_free terminal initial seed P E block H hH) hcover
    ((mem_horizontalRoute terminal initial seed P E block H hH S hcover a b).mp hh)
    ((mem_outputRoute terminal initial seed P E block H hH S hcover a c).mp hb)

/-- Reverse coherence is supplied by the actual compiled family. -/
theorem route_same_source {a b c : Data}
    (hh : (a, c) ∈ (horizontalRoute terminal initial seed P E block H hH S hcover).pairs)
    (hb : (b, c) ∈ (outputRoute terminal initial seed P E block H hH S hcover).pairs) :
    a = b :=
  routes_same_source E block (outer H) (inner H) (schema terminal initial) S
    (StructuralLocalCompiler.computational_free terminal initial seed P E block H hH) hcover
    ((mem_horizontalRoute terminal initial seed P E block H hH S hcover a c).mp hh)
    ((mem_outputRoute terminal initial seed P E block H hH S hcover b c).mp hb)

theorem route_union_right_unique {a b c : Data}
    (hb : (a, b) ∈
      (horizontalRoute terminal initial seed P E block H hH S hcover).pairs ∪
        (outputRoute terminal initial seed P E block H hH S hcover).pairs)
    (hc : (a, c) ∈
      (horizontalRoute terminal initial seed P E block H hH S hcover).pairs ∪
        (outputRoute terminal initial seed P E block H hH S hcover).pairs) : b = c := by
  rcases Finset.mem_union.mp hb with hb | hb <;> rcases Finset.mem_union.mp hc with hc | hc
  · exact congrArg Prod.snd
      ((horizontalRoute terminal initial seed P E block H hH S hcover).left_injective hb hc rfl)
  · exact route_same_target terminal initial seed P E block H hH S hcover hb hc
  · exact (route_same_target terminal initial seed P E block H hH S hcover hc hb).symm
  · exact congrArg Prod.snd
      ((outputRoute terminal initial seed P E block H hH S hcover).left_injective hb hc rfl)

theorem route_union_left_unique {a b c : Data}
    (ha : (a, c) ∈
      (horizontalRoute terminal initial seed P E block H hH S hcover).pairs ∪
        (outputRoute terminal initial seed P E block H hH S hcover).pairs)
    (hb : (b, c) ∈
      (horizontalRoute terminal initial seed P E block H hH S hcover).pairs ∪
        (outputRoute terminal initial seed P E block H hH S hcover).pairs) : a = b := by
  rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
  · exact congrArg Prod.fst
      ((horizontalRoute terminal initial seed P E block H hH S hcover).right_injective ha hb rfl)
  · exact route_same_source terminal initial seed P E block H hH S hcover ha hb
  · exact (route_same_source terminal initial seed P E block H hH S hcover hb ha).symm
  · exact congrArg Prod.fst
      ((outputRoute terminal initial seed P E block H hH S hcover).right_injective ha hb rfl)

/-- The union retains partial routes; coherence makes the actual union
a partial matching rather than merely two unrelated matchings. -/
noncomputable def routeUnionMatching :
    PartialMatching (vertices E (outer H) (nonterminalMasters terminal) S)
      (vertices E (outer H) (timeCenters terminal initial) S) where
  pairs := (horizontalRoute terminal initial seed P E block H hH S hcover).pairs ∪
    (outputRoute terminal initial seed P E block H hH S hcover).pairs
  left_mem := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (horizontalRoute terminal initial seed P E block H hH S hcover).left_mem p hp
    · exact (outputRoute terminal initial seed P E block H hH S hcover).left_mem p hp
  right_mem := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (horizontalRoute terminal initial seed P E block H hH S hcover).right_mem p hp
    · exact (outputRoute terminal initial seed P E block H hH S hcover).right_mem p hp
  left_injective := by
    rintro ⟨a, b⟩ hp ⟨c, d⟩ hq heq
    change a = c at heq
    subst c
    exact Prod.ext rfl (route_union_right_unique terminal initial seed P E block H hH S hcover hp hq)
  right_injective := by
    rintro ⟨a, b⟩ hp ⟨c, d⟩ hq heq
    change b = d at heq
    subst d
    exact Prod.ext (route_union_left_unique terminal initial seed P E block H hH S hcover hp hq) rfl

theorem routeUnionMatching_pairs :
    (routeUnionMatching terminal initial seed P E block H hH S hcover).pairs =
      (horizontalRoute terminal initial seed P E block H hH S hcover).pairs ∪
        (outputRoute terminal initial seed P E block H hH S hcover).pairs := rfl

/-- Complete typed time arrows retain exactly the intersection of the two
actual routes. Their source and target domains include all missing
nonterminal-master and noninitial-master incidences, respectively. -/
noncomputable def typedVertical :
    PartialMatching (vertices E (outer H) (nonterminalMasters terminal) S)
      (vertices E (outer H) (timeCenters terminal initial) S) where
  pairs := (horizontalRoute terminal initial seed P E block H hH S hcover).pairs ∩
    (outputRoute terminal initial seed P E block H hH S hcover).pairs
  left_mem := fun p hp =>
    (horizontalRoute terminal initial seed P E block H hH S hcover).left_mem p
      (Finset.mem_inter.mp hp).1
  right_mem := fun p hp =>
    (horizontalRoute terminal initial seed P E block H hH S hcover).right_mem p
      (Finset.mem_inter.mp hp).1
  left_injective := fun _ hp _ hq heq =>
    (horizontalRoute terminal initial seed P E block H hH S hcover).left_injective
      (Finset.mem_inter.mp hp).1 (Finset.mem_inter.mp hq).1 heq
  right_injective := fun _ hp _ hq heq =>
    (horizontalRoute terminal initial seed P E block H hH S hcover).right_injective
      (Finset.mem_inter.mp hp).1 (Finset.mem_inter.mp hq).1 heq

theorem typedVertical_pairs :
    (typedVertical terminal initial seed P E block H hH S hcover).pairs =
      (horizontalRoute terminal initial seed P E block H hH S hcover).pairs ∩
        (outputRoute terminal initial seed P E block H hH S hcover).pairs := rfl

theorem mem_typedVertical (a b : Data) :
    (a, b) ∈ (typedVertical terminal initial seed P E block H hH S hcover).pairs ↔
      Vertical E block (outer H) (schema terminal initial) S a b := by
  rw [typedVertical_pairs, Finset.mem_inter, mem_horizontalRoute, mem_outputRoute]
  exact (vertical_iff_routes E block (outer H) (schema terminal initial) S a b).symm

/-- Refining the physical domains changes no complete four-incidence
vertical certificate in the actual compiled graph. -/
theorem vertical_pairs_eq :
    (typedVertical terminal initial seed P E block H hH S hcover).pairs =
      (StructuralLocalCompiler.verticalMatching terminal initial seed P E block H hH S hcover).pairs := by
  ext p
  rcases p with ⟨a, b⟩
  rw [mem_typedVertical]
  exact (ComputationalArrows.mem_verticalMatching E block (outer H) (inner H)
    (schema terminal initial) S
    (StructuralLocalCompiler.computational_free terminal initial seed P E block H hH)
    hcover a b).symm

omit [Fintype Roots] in
theorem time_centers_leaves_disjoint :
    Disjoint (vertices E (outer H) (timeCenters terminal initial) S)
      (vertices E (outer H) (timeHorizontals terminal) S ∪
        vertices E (outer H) (outputs terminal) S) := by
  apply Finset.disjoint_union_right.mpr
  constructor
  · exact vertices_disjoint E (outer H) _ _ S
      (((masters_horizontals_disjoint terminal).mono_left
        (timeCenters_subset terminal initial)).mono_right (timeHorizontals_subset terminal))
  · exact vertices_disjoint E (outer H) _ _ S
      ((masters_outputs_disjoint terminal).mono_left (timeCenters_subset terminal initial))

omit [Fintype Roots] in
theorem time_leaves_disjoint :
    Disjoint (vertices E (outer H) (timeHorizontals terminal) S)
      (vertices E (outer H) (outputs terminal) S) := by
  apply vertices_disjoint E (outer H) _ _ S
  apply Finset.disjoint_left.mpr
  intro k hk hl
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hk
  simp [outputs, horizontal, output] at hl

/-- The actual physical time system. Its domains and incidences are all
read from the compiled graph; the star partition is then constructed. -/
noncomputable def timeSystem : TwoLeafTime.System Data where
  X := vertices E (outer H) (timeCenters terminal initial) S
  H := vertices E (outer H) (timeHorizontals terminal) S
  B := vertices E (outer H) (outputs terminal) S
  disjoint := time_centers_leaves_disjoint terminal initial E H S
  leaves_disjoint := time_leaves_disjoint terminal E H S
  TH := timeHMatching terminal initial seed P E block H hH S hcover
  TB := timeBMatching terminal initial seed P E block H hH S hcover

/-- The constructed star forest records exactly the actual two typed
time incidences, including one-leaf stars and no artificial incidences. -/
theorem actual_star_recorded :
    (timeSystem terminal initial seed P E block H hH S hcover).toStarForest.recorded =
      (timeHMatching terminal initial seed P E block H hH S hcover).pairs ∪
        (timeBMatching terminal initial seed P E block H hH S hcover).pairs :=
  (timeSystem terminal initial seed P E block H hH S hcover).toStarForest_recorded

theorem mem_actual_star_recorded (c l : Data) :
    (c, l) ∈
      (timeSystem terminal initial seed P E block H hH S hcover).toStarForest.recorded ↔
      c ∈ S ∧ l ∈ S ∧
        (TimeH E block (outer H) (schema terminal initial) c l ∨
          TimeB E block (outer H) (schema terminal initial) c l) := by
  rw [actual_star_recorded, Finset.mem_union, mem_timeHMatching, mem_timeBMatching]
  tauto

theorem actual_star_leaf_card_le_two
    (k : (timeSystem terminal initial seed P E block H hH S hcover).Components) :
    ((timeSystem terminal initial seed P E block H hH S hcover).toStarForest.leaves.block k).card ≤ 2 :=
  (timeSystem terminal initial seed P E block H hH S hcover).leaf_card_le_two k

/-- The physical component defect is exactly the two-leaf formula. Every
missing leaf has its own grounded square, and a one-leaf star keeps its
actual center-minus-leaf residual. No energy comparison is assumed. -/
theorem actual_star_defect (x : Data → ℝ) :
    (timeSystem terminal initial seed P E block H hH S hcover).toStarForest.defect x =
      (∑ c ∈ vertices E (outer H) (timeCenters terminal initial) S,
        (x c -
          (timeHMatching terminal initial seed P E block H hH S hcover).reverse.liftWeight x c -
          (timeBMatching terminal initial seed P E block H hH S hcover).reverse.liftWeight x c) ^ 2) +
      (∑ h ∈ vertices E (outer H) (timeHorizontals terminal) S \
        (timeHMatching terminal initial seed P E block H hH S hcover).rightMatched, (x h) ^ 2) +
      (∑ b ∈ vertices E (outer H) (outputs terminal) S \
        (timeBMatching terminal initial seed P E block H hH S hcover).rightMatched, (x b) ^ 2) :=
  (timeSystem terminal initial seed P E block H hH S hcover).toStarForest_defect x

end TuranUniversality.StructuralThree.StructuralTimeExtraction
