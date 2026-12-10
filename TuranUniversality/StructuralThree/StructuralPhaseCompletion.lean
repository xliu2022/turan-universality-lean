module

public import TuranUniversality.StructuralThree.StructuralLocalCompiler
public import TuranUniversality.StructuralThree.PhaseEnergy

@[expose] public section

/-! # Small-defect phase completion in actual compiled three-graphs

Avoidance of the generated complete rooted family supplies every local
phase rule. On a covered support the actual extracted defect below the
cubic threshold forces exactly four positions and one of the two actual
root-block relation templates. No four-position component or completeness
condition is assumed.
-/

namespace TuranUniversality.StructuralThree.StructuralPhaseCompletion

open scoped BigOperators
open StructuralPhysicalTypes DecodedGuardedPatterns DecodedMatchingExtraction
  RootedGraphSplit StructuralLocalCompiler

universe u v w
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  {Data : Type w} [DecidableEq Data]

/-- A phase certificate stated directly in terms of actual declarations
and actual root-block relations of the original three-graph. -/
structure Witness (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (H : RGraph (Roots ⊕ Data) 3) (S : Finset Data) (p c b₀ b₁ : Data) : Prop where
  members : p ∈ S ∧ c ∈ S ∧ b₀ ∈ S ∧ b₁ ∈ S
  distinct : Function.Injective (![p,c,b₀,b₁] : Fin 4 → Data)
  payload_declared : GuardedRootCode.candidates E (outer H) p = {payload terminal}
  seed_declared : ∃ s : State, initial s = true ∧ seed s = true ∧
    GuardedRootCode.candidates E (outer H) c = {master terminal s}
  first_declared : GuardedRootCode.candidates E (outer H) b₀ = {phase terminal}
  second_declared : GuardedRootCode.candidates E (outer H) b₁ = {phase terminal}
  J_payload : Relation block (outer H) (some 4) p b₀
  J_seed : Relation block (outer H) (some 4) c b₁
  F_payload : Relation block (outer H) (some 5) p b₁
  F_seed : Relation block (outer H) (some 5) c b₀
  phase : (Relation block (outer H) (some 6) p b₀ ∧
      Relation block (outer H) (some 6) c b₁) ∨
    (Relation block (outer H) (some 6) p b₁ ∧
      Relation block (outer H) (some 6) c b₀)

/-- Read the actual component theorem back into the source hypergraph. -/
theorem witness_of_completion {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block) H)
    (S : Finset Data) (hcover : Covered (outer H) S) (p c b₀ b₁ : Data)
    (C : PhaseCompletion.Completion (phaseSystem terminal initial seed P E block H hH S hcover)
      p c b₀ b₁) : Witness terminal initial seed E block H S p c b₀ b₁ := by
  obtain ⟨hpS,hp⟩ := (mem_phase_payload terminal initial seed P E block H hH S hcover p).mp C.payload_mem
  obtain ⟨hb₀S,hb₀⟩ := (mem_vertices_singleton E (outer H) (phase terminal) S b₀).mp C.first_mem
  obtain ⟨hb₁S,hb₁⟩ := (mem_vertices_singleton E (outer H) (phase terminal) S b₁).mp C.second_mem
  obtain ⟨hcX,hcN⟩ := Finset.mem_sdiff.mp C.seed_mem
  obtain ⟨hcS,k,hk,hck⟩ := (mem_vertices E (outer H)
    (StructuralPhaseRules.leftTypes (payload terminal) (seeds terminal initial seed)) S c).mp hcX
  have hkSeed : k ∈ seeds terminal initial seed := by
    rcases (StructuralPhaseRules.mem_leftTypes _ _ k).mp hk with hk | hk
    · subst k
      exact False.elim (hcN ((mem_vertices_singleton E (outer H) (payload terminal) S c).mpr
        ⟨hcS,hck⟩))
    · exact hk
  obtain ⟨s,hs,hsk⟩ := Finset.mem_image.mp hkSeed
  have hstate := (Finset.mem_filter.mp hs).2
  have hcDecl : GuardedRootCode.candidates E (outer H) c = {master terminal s} := hsk ▸ hck
  let X := StructuralPhaseRules.leftTypes (payload terminal) (seeds terminal initial seed)
  have hjp := (mem_pairs E block (outer H) X {phase terminal} (some 4) S (p,b₀)).mp C.J_payload
  have hjc := (mem_pairs E block (outer H) X {phase terminal} (some 4) S (c,b₁)).mp C.J_seed
  have hfp := (mem_pairs E block (outer H) X {phase terminal} (some 5) S (p,b₁)).mp C.F_payload
  have hfc := (mem_pairs E block (outer H) X {phase terminal} (some 5) S (c,b₀)).mp C.F_seed
  refine ⟨⟨hpS,hcS,hb₀S,hb₁S⟩, C.distinct, hp,
    ⟨s,hstate.1,hstate.2,hcDecl⟩, hb₀,hb₁,hjp.2.2,hjc.2.2,hfp.2.2,hfc.2.2, ?_⟩
  rcases C.phase with ⟨hp,hc⟩ | ⟨hp,hc⟩
  · exact Or.inl ⟨((mem_pairs E block (outer H) X {phase terminal} (some 6) S (p,b₀)).mp hp).2.2,
      ((mem_pairs E block (outer H) X {phase terminal} (some 6) S (c,b₁)).mp hc).2.2⟩
  · exact Or.inr ⟨((mem_pairs E block (outer H) X {phase terminal} (some 6) S (p,b₁)).mp hp).2.2,
      ((mem_pairs E block (outer H) X {phase terminal} (some 6) S (c,b₀)).mp hc).2.2⟩

variable [Fintype Data]

/-- The paper's cubic threshold, now connected to actual complete graph
avoidance and the concrete generated local grammar. -/
theorem of_small_defect {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block) H)
    (S : Finset Data) (hcover : Covered (outer H) S)
    (x : Data → ℝ) (hx : ∀ d, 0 ≤ x d) (p : Data) (hpS : p ∈ S)
    (hp : GuardedRootCode.candidates E (outer H) p = {payload terminal})
    (hxp : 0 < x p) (v : ℝ) (hmass : (∑ d, x d) ≤ v)
    (hsmall : (phaseSystem terminal initial seed P E block H hH S hcover).defect x <
      (x p)^3 / (8*v)) :
    ∃ c b₀ b₁, Witness terminal initial seed E block H S p c b₀ b₁ ∧
      (∀ z, (phaseSystem terminal initial seed P E block H hH S hcover).Connected p z ↔
        z = p ∨ z = c ∨ z = b₀ ∨ z = b₁) ∧
      (∀ z ∈ ({p,c,b₀,b₁} : Finset Data), x p / 2 < x z) := by
  let A := phaseSystem terminal initial seed P E block H hH S hcover
  have hpA : p ∈ A.payload :=
    (mem_phase_payload terminal initial seed P E block H hH S hcover p).mpr ⟨hpS,hp⟩
  obtain ⟨c,b₀,b₁,C,hm⟩ := PhaseEnergy.completion_of_small_defect A x hx p hpA hxp v hmass hsmall
  refine ⟨c,b₀,b₁,witness_of_completion terminal initial seed P E block H hH S hcover p c b₀ b₁ C,
    C.component, ?_⟩
  intro z hz
  apply hm z
  apply (C.component z).mpr
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hz

/-- Zero phase defect at a positive payload gives the actual completed
four-position component with all four weights exactly equal. -/
theorem of_zero_defect {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block) H)
    (S : Finset Data) (hcover : Covered (outer H) S)
    (x : Data → ℝ) (hx : ∀ d, 0 ≤ x d) (p : Data) (hpS : p ∈ S)
    (hp : GuardedRootCode.candidates E (outer H) p = {payload terminal})
    (hxp : 0 < x p)
    (hzero : (phaseSystem terminal initial seed P E block H hH S hcover).defect x = 0) :
    ∃ c b₀ b₁, Witness terminal initial seed E block H S p c b₀ b₁ ∧
      (∀ z, (phaseSystem terminal initial seed P E block H hH S hcover).Connected p z ↔
        z = p ∨ z = c ∨ z = b₀ ∨ z = b₁) ∧
      (∀ z ∈ ({p,c,b₀,b₁} : Finset Data), x z = x p) := by
  let A := phaseSystem terminal initial seed P E block H hH S hcover
  have hpA : p ∈ A.payload :=
    (mem_phase_payload terminal initial seed P E block H hH S hcover p).mpr ⟨hpS,hp⟩
  have hv : 0 < ∑ d, x d :=
    hxp.trans_le (Finset.single_le_sum (fun d _ => hx d) (Finset.mem_univ p))
  have hsmall : A.defect x < (x p)^3 / (8 * ∑ d, x d) := by
    rw [hzero]
    positivity
  obtain ⟨c,b₀,b₁,C,_⟩ := PhaseEnergy.completion_of_small_defect A x hx p hpA hxp
    (∑ d, x d) le_rfl hsmall
  refine ⟨c,b₀,b₁,witness_of_completion terminal initial seed P E block H hH S hcover p c b₀ b₁ C,
    C.component, ?_⟩
  intro z hz
  have hconn := (C.component z).mpr (by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hz)
  have hsquare := PhaseEnergy.completion_square_distance A x C z hconn
  have hzeroA : A.defect x = 0 := hzero
  have heq : (x p - x z)^2 = 0 := by
    apply le_antisymm _ (sq_nonneg _)
    simpa only [hzeroA, mul_zero] using hsquare
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp heq)).symm

omit [Fintype Roots] in
/-- Reducedness supplies the pair guards on any chosen positive data support. -/
theorem covered_of_reduced (H : RGraph (Roots ⊕ Data) 3) (x : Roots ⊕ Data → ℝ)
    (S : Finset Data)
    (hred : FiniteDecoratedReduction.Reduced (outer H) RootedRandomReduction.dataVertices x)
    (hpos : ∀ a ∈ S, 0 < x (Sum.inr a)) : Covered (outer H) S :=
  DecodedMatchingExtraction.covered_of_reduced (outer H) x S (outer_isOuter H) hred hpos

end TuranUniversality.StructuralThree.StructuralPhaseCompletion
