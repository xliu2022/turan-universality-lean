module

public import TuranUniversality.StructuralThree.StructuralLocalCompiler
public import TuranUniversality.StructuralThree.HorizontalEffectiveEnergy

@[expose] public section

/-! # Actual compiled horizontal arrows and their full physical energy

Jc and Rc are extracted from the compiled graph on their declared master
and horizontal-port domains. Composing these actual partial matchings gives
exactly the already extracted horizontal arrows. Their defect includes every
missing master incidence and is bounded by twice the actual Jc and Rc
defects. Unrelated support vertices are absent from these defect domains.
-/

namespace TuranUniversality.StructuralThree.StructuralHorizontalEnergy

open DecodedGuardedPatterns DecodedMatchingExtraction DecodedMatchingRules
  ComputationalGrammar ComputationalArrows StructuralPhysicalTypes RootedGraphSplit Weighted

universe u v w t

set_option backward.isDefEq.respectTransparency false

section Extraction

variable {Roots : Type u} {Data : Type v} {Kind : Type w} {Block : Type t}
  [DecidableEq Roots] [DecidableEq Data] [DecidableEq Kind] [DecidableEq Block] [Fintype Kind]

/-- The actual typed finite pair filter, with both injectivity statements
obtained from two specified entries of the computational capacity list. -/
noncomputable def capacityMatching
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G I : RGraph (Roots ⊕ Data) 3) (K : Schema Kind Block) (S : Finset Data)
    (hfree : Free E block (ComputationalGrammar.catalogue K) G I) (hcover : Covered G S)
    (sources targets : Finset Kind) (b : Block) (i j : Fin 10)
    (hi : capacitySpecs K i = ⟨sources, targets, b⟩)
    (hj : capacitySpecs K j = ⟨targets, sources, b⟩) :
    PartialMatching (vertices E G sources S) (vertices E G targets S) where
  pairs := pairs E block G sources targets b S
  left_mem := fun p hp => ((mem_pairs E block G sources targets b S p).mp hp).1
  right_mem := fun p hp => ((mem_pairs E block G sources targets b S p).mp hp).2.1
  left_injective := by
    intro p hp q hq heq
    obtain ⟨hpL, hpR, hpRel⟩ := (mem_pairs E block G sources targets b S p).mp hp
    obtain ⟨_, hqR, hqRel⟩ := (mem_pairs E block G sources targets b S q).mp hq
    obtain ⟨hpS, hpT⟩ := (mem_vertices E G sources S p.1).mp hpL
    obtain ⟨hpS', hpT'⟩ := (mem_vertices E G targets S p.2).mp hpR
    obtain ⟨hqS, hqT⟩ := (mem_vertices E G targets S q.2).mp hqR
    have hcap := capacity_unique E block G I K S hfree hcover i
    simp only [hi] at hcap
    exact Prod.ext heq (hcap p.1 p.2 q.2 hpS hpS' hqS hpT hpT' hqT hpRel (heq ▸ hqRel))
  right_injective := by
    intro p hp q hq heq
    obtain ⟨hpL, hpR, hpRel⟩ := (mem_pairs E block G sources targets b S p).mp hp
    obtain ⟨hqL, _, hqRel⟩ := (mem_pairs E block G sources targets b S q).mp hq
    obtain ⟨hpS, hpT⟩ := (mem_vertices E G sources S p.1).mp hpL
    obtain ⟨hpS', hpT'⟩ := (mem_vertices E G targets S p.2).mp hpR
    obtain ⟨hqS, hqT⟩ := (mem_vertices E G sources S q.1).mp hqL
    have hcap := capacity_unique E block G I K S hfree hcover j
    simp only [hj] at hcap
    exact Prod.ext (hcap p.2 p.1 q.1 hpS' hpS hqS hpT' hpT hqT
      (relation_symm block G b hpRel) (relation_symm block G b (heq ▸ hqRel))) heq

end Extraction

variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  {Data : Type w} [DecidableEq Data]

noncomputable def jcMatching {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → StructuralPhysicalTypes.Block)
    (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (StructuralLocalCompiler.rootedFamily terminal initial seed P E block) H)
    (S : Finset Data) (hcover : Covered (outer H) S) :
    PartialMatching (vertices E (outer H) (masters terminal) S)
      (vertices E (outer H) (horizontals terminal) S) :=
  capacityMatching E block (outer H) (inner H) (schema terminal initial) S
    (StructuralLocalCompiler.computational_free terminal initial seed P E block H hH) hcover
    (masters terminal) (horizontals terminal) (some 0) 0 1 rfl rfl

noncomputable def rcMatching {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → StructuralPhysicalTypes.Block)
    (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (StructuralLocalCompiler.rootedFamily terminal initial seed P E block) H)
    (S : Finset Data) (hcover : Covered (outer H) S) :
    PartialMatching (vertices E (outer H) (horizontals terminal) S)
      (vertices E (outer H) (masters terminal) S) :=
  capacityMatching E block (outer H) (inner H) (schema terminal initial) S
    (StructuralLocalCompiler.computational_free terminal initial seed P E block H hH) hcover
    (horizontals terminal) (masters terminal) (some 1) 2 3 rfl rfl

theorem mem_jcMatching {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → StructuralPhysicalTypes.Block)
    (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (StructuralLocalCompiler.rootedFamily terminal initial seed P E block) H)
    (S : Finset Data) (hcover : Covered (outer H) S) (a b : Data) :
    (a, b) ∈ (jcMatching terminal initial seed P E block H hH S hcover).pairs ↔
      a ∈ S ∧ b ∈ S ∧ UnitJ E block (outer H) (schema terminal initial) a b := by
  change (a, b) ∈ pairs E block (outer H) (masters terminal) (horizontals terminal) (some 0) S ↔ _
  rw [mem_pairs, mem_vertices, mem_vertices]
  unfold UnitJ TypedRelation
  change (a ∈ S ∧ _ ) ∧ (b ∈ S ∧ _) ∧ _ ↔ a ∈ S ∧ b ∈ S ∧ _ ∧ _ ∧ _
  tauto

theorem mem_rcMatching {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → StructuralPhysicalTypes.Block)
    (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (StructuralLocalCompiler.rootedFamily terminal initial seed P E block) H)
    (S : Finset Data) (hcover : Covered (outer H) S) (a b : Data) :
    (a, b) ∈ (rcMatching terminal initial seed P E block H hH S hcover).pairs ↔
      a ∈ S ∧ b ∈ S ∧ SuccessorR E block (outer H) (schema terminal initial) a b := by
  change (a, b) ∈ pairs E block (outer H) (horizontals terminal) (masters terminal) (some 1) S ↔ _
  rw [mem_pairs, mem_vertices, mem_vertices]
  unfold SuccessorR TypedRelation
  change (a ∈ S ∧ _) ∧ (b ∈ S ∧ _) ∧ _ ↔ a ∈ S ∧ b ∈ S ∧ _ ∧ _ ∧ _
  tauto

/-- The effective horizontal matching has exactly the master domain at
both ends, including every unmatched master incidence. -/
noncomputable def typedHorizontal {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → StructuralPhysicalTypes.Block)
    (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (StructuralLocalCompiler.rootedFamily terminal initial seed P E block) H)
    (S : Finset Data) (hcover : Covered (outer H) S) :
    PartialMatching (vertices E (outer H) (masters terminal) S)
      (vertices E (outer H) (masters terminal) S) :=
  HorizontalEffectiveEnergy.horizontalMatching
    (jcMatching terminal initial seed P E block H hH S hcover)
    (rcMatching terminal initial seed P E block H hH S hcover)

theorem mem_typedHorizontal {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → StructuralPhysicalTypes.Block)
    (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (StructuralLocalCompiler.rootedFamily terminal initial seed P E block) H)
    (S : Finset Data) (hcover : Covered (outer H) S) (a b : Data) :
    (a, b) ∈ (typedHorizontal terminal initial seed P E block H hH S hcover).pairs ↔
      Horizontal E block (outer H) (schema terminal initial) S a b := by
  change (a, b) ∈ (HorizontalEffectiveEnergy.horizontalMatching _ _).pairs ↔ _
  rw [HorizontalEffectiveEnergy.horizontal_mem]
  simp only [mem_jcMatching, mem_rcMatching, Horizontal]
  constructor
  · rintro ⟨h, ⟨ha, hh, hj⟩, ⟨_, hb, hr⟩⟩
    exact ⟨ha, hb, h, hh, hj, hr⟩
  · rintro ⟨ha, hb, h, hh, hj, hr⟩
    exact ⟨h, ⟨ha, hh, hj⟩, ⟨hh, hb, hr⟩⟩

/-- The refined physical domain changes no actual effective arrow. -/
theorem horizontal_pairs_eq {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → StructuralPhysicalTypes.Block)
    (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (StructuralLocalCompiler.rootedFamily terminal initial seed P E block) H)
    (S : Finset Data) (hcover : Covered (outer H) S) :
    (typedHorizontal terminal initial seed P E block H hH S hcover).pairs =
      (StructuralLocalCompiler.horizontalMatching terminal initial seed P E block H hH S hcover).pairs := by
  ext p
  rcases p with ⟨a, b⟩
  rw [mem_typedHorizontal]
  exact (ComputationalArrows.mem_horizontalMatching E block (outer H) (inner H)
    (schema terminal initial) S
    (StructuralLocalCompiler.computational_free terminal initial seed P E block H hH)
    hcover a b).symm

/-- The full horizontal physical comparison on an actual compiled graph.
No energy-bound premise or externally chosen matching is needed. -/
theorem horizontal_defect_le {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → StructuralPhysicalTypes.Block)
    (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (StructuralLocalCompiler.rootedFamily terminal initial seed P E block) H)
    (S : Finset Data) (hcover : Covered (outer H) S) (x : Data → ℝ) :
    (typedHorizontal terminal initial seed P E block H hH S hcover).defect x x ≤
      2 * ((jcMatching terminal initial seed P E block H hH S hcover).defect x x +
        (rcMatching terminal initial seed P E block H hH S hcover).defect x x) :=
  HorizontalEffectiveEnergy.horizontal_defect_le
    (jcMatching terminal initial seed P E block H hH S hcover)
    (rcMatching terminal initial seed P E block H hH S hcover) x x

end TuranUniversality.StructuralThree.StructuralHorizontalEnergy
