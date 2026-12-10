module

public import TuranUniversality.StructuralThree.StructuralClockedCompleted
public import TuranUniversality.StructuralThree.PhysicalSubcoreExterior
public import TuranUniversality.StructuralThree.StructuralClockedAnchorExtinction

/-!
# The exterior of an actual complete clocked core

The core is the injective set of original vertices read from the actual
clocked cylinder.  Its exact boundary types fill every matching and star
domain on those vertices.  Consequently all physical components meeting
the core lie entirely in it, and zeroing its original coordinates leaves
exactly the seven defect remainders.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.StructuralClockedExterior

open scoped BigOperators
open Weighted Turing TuranUniversality.Computation StructuralPhysicalTypes RootedGraphSplit
  DecodedMatchingExtraction StructuralHorizontalEnergy StructuralTimeExtraction
  StructuralLocalCompiler StructuralCausalCylinder StructuralClockedMachineSemantics
  StructuralClockedHistory CompletedPhysicalRelations

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

section Domain

variable {Core Data Kinds Roots I : Type*} [Fintype Core]
  [DecidableEq Data] [Fintype Kinds] [DecidableEq Kinds] [DecidableEq Roots] [Fintype I]

def coreVertices (f : Core → Data) : Finset Data := Finset.univ.image f

def exteriorWeight (f : Core → Data) (x : Data → ℝ) : Data → ℝ :=
  PhysicalSubcoreExterior.outsideWeight (coreVertices f) x

theorem coreVertices_mem (f : Core → Data) (v : Core) : f v ∈ coreVertices f :=
  Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩

@[simp] theorem exteriorWeight_core (f : Core → Data) (x : Data → ℝ) (v : Core) :
    exteriorWeight f x (f v) = 0 :=
  PhysicalSubcoreExterior.outsideWeight_of_mem _ _ (coreVertices_mem f v)

theorem domain_core_iff [DecidableEq Core] (E : Kinds → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (S : Finset Data) (f : Core → Data) (kind : Core → Kinds)
    (hdecl : ∀ v, GuardedRootCode.candidates E G (f v) = {kind v})
    (T : Finset Kinds) (g : I → Core)
    (hT : verticesOfTypes (typePartition kind) T = image g)
    (a : Data) (ha : a ∈ vertices E G T S) :
    a ∈ coreVertices f ↔ a ∈ Set.range (f ∘ g) := by
  constructor
  · intro hk
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨_, k, hk, hkv⟩ := (mem_vertices E G T S (f v)).mp ha
    have hv : kind v ∈ T := by
      have he := Finset.singleton_inj.mp ((hdecl v).symm.trans hkv)
      exact he.symm ▸ hk
    have hmem : v ∈ verticesOfTypes (typePartition kind) T := by
      simpa [verticesOfTypes, typePartition] using hv
    rw [hT] at hmem
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    exact ⟨i, congrArg f hi⟩
  · rintro ⟨i, rfl⟩
    exact coreVertices_mem f (g i)

end Domain

universe u v w z
variable {Γ : Type u} {Λ : Type v} [Inhabited Γ] [Inhabited Λ]
  [Fintype Γ] [Fintype Λ] [DecidableEq Γ] [DecidableEq Λ]

local notation "term" => ClockedLocalSystem.terminal (Γ := Γ) (Λ := Λ)
local notation "init" => ClockedLocalSystem.initial (Γ := Γ) (Λ := Λ)
local notation "mark" => ClockedLocalSystem.seed (Γ := Γ) (Λ := Λ)

variable (M : TM0.Machine Γ Λ) (input : List Γ)
  {Roots : Type w} [Fintype Roots] [DecidableEq Roots]
  {Data : Type z} [DecidableEq Data]
  {q : ℕ} (P : RGraph (Fin q) 3)
  (E : Kind (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal → Finset (Finset Roots))
  (block : Roots → Block) (H : RGraph (Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free
    (StructuralWindowCompiler.rootedFamily ClockedLocalSystem.terminal
      ClockedLocalSystem.initial ClockedLocalSystem.seed P E block (tableRules M input)) H)
  (S : Finset Data) (hcover : Covered (outer H) S)
  {x : Data → ℝ} {p c b b₀ b₁ : Data}
  (C : Certificate ClockedLocalSystem.terminal ClockedLocalSystem.initial ClockedLocalSystem.seed
    P E block H
    (StructuralWindowCompiler.causal_avoidance ClockedLocalSystem.terminal
      ClockedLocalSystem.initial ClockedLocalSystem.seed P E block (tableRules M input) H hH)
    S hcover x p c b)
  (W : StructuralPhaseCompletion.Witness ClockedLocalSystem.terminal ClockedLocalSystem.initial
    ClockedLocalSystem.seed E block H S p c b₀ b₁)

local notation "hC" => StructuralWindowCompiler.causal_avoidance
  term init mark P E block (tableRules M input) H hH
local notation "hL" => StructuralCausalRules.local_avoidance term init mark P E block H hC
local notation "emb" => StructuralCylinderEmbedding.embedding term init mark P E block H hC
  S hcover C (p := p) (b₀ := b₀) (b₁ := b₁)
local notation "JC" => jcMatching term init mark P E block H hL S hcover
local notation "RC" => rcMatching term init mark P E block H hL S hcover
local notation "KC" => kcMatching term init mark P E block H hL S hcover
local notation "TS" => timeSystem term init mark P E block H hL S hcover
local notation "PS" => phaseSystem term init mark P E block H hL S hcover
local notation "D" => StructuralPhysicalDefect.moduleDefect term init mark P E block H hL S hcover
local notation "Cell" => CylinderPhysicalModel.Cell C.cylinder.height C.cylinder.width
local notation "Event" => CylinderPhysicalModel.Event C.cylinder.height C.cylinder.width
local notation "Core" => CylinderPhysicalModel.Vertex C.cylinder.height C.cylinder.width

variable [NeZero C.cylinder.width]

variable (hunique : (history M input P E block H hH S hcover C).UniqueSeed)

local notation "L" => StructuralClockedLabeling.labeling M input P E block H hH S hcover C
  (history_seed_of_phase M input P E block H hH S hcover C W) hunique

include W hunique in
theorem embedding_declared (v : Core) : GuardedRootCode.candidates E (outer H) (emb v) = {(L).kind v} := by
  exact (StructuralCylinderEmbedding.embedding_declared term init mark P E block H hC S hcover C W v).trans
    (congrArg (fun k : Kind (ClockedLocalSystem.State Γ Λ) term => ({k} : Finset _))
      (StructuralClockedLabeling.physicalKind_eq_labeling M input P E block H hH
      S hcover C (history_seed_of_phase M input P E block H hH S hcover C W) hunique v))

include W hunique in
theorem domain_core {I : Type*} [Fintype I] (T : Finset (Kind (ClockedLocalSystem.State Γ Λ) term))
    (f : I → Core) (hT : verticesOfTypes (typePartition (L).kind) T = image f)
    (a : Data) (ha : a ∈ vertices E (outer H) T S) :
    a ∈ coreVertices emb ↔ a ∈ Set.range (emb ∘ f) :=
  domain_core_iff E (outer H) S emb (L).kind
    (embedding_declared M input P E block H hH S hcover C W hunique) T f hT a ha

include W hunique in
theorem matching_split {I : Type*} [Fintype I]
    (U V : Finset (Kind (ClockedLocalSystem.State Γ Λ) term))
    (D₀ : PartialMatching (vertices E (outer H) U S) (vertices E (outer H) V S))
    (f g : I → Core) (hf : Function.Injective f)
    (hp : ∀ i, (emb (f i), emb (g i)) ∈ D₀.pairs)
    (hU : verticesOfTypes (typePartition (L).kind) U = image f)
    (hV : verticesOfTypes (typePartition (L).kind) V = image g) (y : Data → ℝ) :
    D₀.defect y y = (∑ i, (y (emb (f i)) - y (emb (g i)))^2) +
      D₀.defect (exteriorWeight emb y) (exteriorWeight emb y) :=
  PhysicalSubcoreExterior.matching_defect_eq_exterior D₀ (emb ∘ f) (emb ∘ g) hp
    (coreVertices emb)
    (domain_core M input P E block H hH S hcover C W hunique U f hU)
    (domain_core M input P E block H hH S hcover C W hunique V g hV)
    ((StructuralCylinderEmbedding.embedding_injective term init mark P E block H hC S hcover C W).comp hf) y

include W hunique in
theorem jc_defect_eq (y : Data → ℝ) :
    (JC).defect y y = CylinderPhysicalModel.Jc.defect (y ∘ emb) (y ∘ emb) +
      (JC).defect (exteriorWeight emb y) (exteriorWeight emb y) := by
  rw [CylinderPhysicalModel.Jc, matching_defect]
  exact matching_split M input P E block H hH S hcover C W hunique
    (masters term) (horizontals term) (JC) _ _ CylinderPhysicalModel.master_injective
    (StructuralCylinderRelations.jc_pair term init mark P E block H hC S hcover C)
    (L).master_domain (L).horizontal_domain y

include W hunique in
theorem rc_defect_eq (y : Data → ℝ) :
    (RC).defect y y = CylinderPhysicalModel.Rc.defect (y ∘ emb) (y ∘ emb) +
      (RC).defect (exteriorWeight emb y) (exteriorWeight emb y) := by
  rw [CylinderPhysicalModel.Rc, matching_defect]
  exact matching_split M input P E block H hH S hcover C W hunique
    (horizontals term) (masters term) (RC) _ _ CylinderPhysicalModel.horizontal_injective
    (StructuralCylinderRelations.rc_pair term init mark P E block H hC S hcover C)
    (L).horizontal_domain ((L).master_domain.trans CylinderPhysicalTyping.Labeling.next_master_image.symm) y

include W hunique in
theorem kc_defect_eq (y : Data → ℝ) :
    (KC).defect y y = CylinderPhysicalModel.Kc.defect (y ∘ emb) (y ∘ emb) +
      (KC).defect (exteriorWeight emb y) (exteriorWeight emb y) := by
  rw [CylinderPhysicalModel.Kc, matching_defect]
  exact matching_split M input P E block H hH S hcover C W hunique
    (nonterminalMasters term) (outputs term) (KC) _ _
    (CylinderPhysicalModel.master_injective.comp CylinderPhysicalModel.before_injective)
    (StructuralCylinderRelations.kc_pair term init mark P E block H hC S hcover C)
    (L).nonterminal_master_domain (L).output_domain y

include W hunique in
theorem time_defect_eq (y : Data → ℝ) :
    (TS).toStarForest.defect y = CylinderPhysicalModel.time.defect (y ∘ emb) +
      (TS).toStarForest.defect (exteriorWeight emb y) := by
  rw [CylinderPhysicalModel.time, timeStars_defect]
  exact PhysicalSubcoreExterior.time_defect_eq_exterior (TS)
    (fun e : Event => emb (CylinderPhysicalModel.master (CylinderPhysicalModel.after e)))
    (fun e : Event => emb (CylinderPhysicalModel.horizontal (CylinderPhysicalModel.before e)))
    (fun e : Event => emb (CylinderPhysicalModel.output e))
    (fun e => (StructuralCylinderRelations.time_pairs term init mark P E block H hC S hcover C e).1)
    (fun e => (StructuralCylinderRelations.time_pairs term init mark P E block H hC S hcover C e).2)
    (coreVertices emb)
    (domain_core M input P E block H hH S hcover C W hunique
      (timeCenters term init) _ (L).time_center_domain)
    (domain_core M input P E block H hH S hcover C W hunique
      (timeHorizontals term) _ (L).time_horizontal_domain)
    (domain_core M input P E block H hH S hcover C W hunique
      (outputs term) _ (L).output_domain)
    (((StructuralCylinderEmbedding.embedding_injective term init mark P E block H hC S hcover C W).comp
      CylinderPhysicalModel.master_injective).comp CylinderPhysicalModel.after_injective) y

include W hunique in
theorem J_defect_eq (y : Data → ℝ) :
    (PS).J.defect y y = CylinderPhysicalModel.J.defect (y ∘ emb) (y ∘ emb) +
      (PS).J.defect (exteriorWeight emb y) (exteriorWeight emb y) := by
  rw [CylinderPhysicalModel.J, matching_defect]
  exact matching_split M input P E block H hH S hcover C W hunique
    (StructuralPhaseRules.leftTypes (payload term) (seeds term init mark)) {phase term} (PS).J _ _
    CylinderPhysicalModel.phaseSource_injective
    (StructuralCylinderRelations.J_pair term init mark P E block H hC S hcover C W)
    (L).phase_source_domain (L).phase_port_domain y

include W hunique in
theorem F_defect_eq (y : Data → ℝ) :
    (PS).F.defect y y = CylinderPhysicalModel.F.defect (y ∘ emb) (y ∘ emb) +
      (PS).F.defect (exteriorWeight emb y) (exteriorWeight emb y) := by
  rw [CylinderPhysicalModel.F, matching_defect]
  exact matching_split M input P E block H hH S hcover C W hunique
    (StructuralPhaseRules.leftTypes (payload term) (seeds term init mark)) {phase term} (PS).F _ _
    CylinderPhysicalModel.phaseSource_injective
    (StructuralCylinderRelations.F_pair term init mark P E block H hC S hcover C W)
    (L).phase_source_domain
    ((L).phase_port_domain.trans CylinderPhysicalTyping.Labeling.alternate_phase_image.symm) y

include W hunique in
/-- One actual phase gives exact component separation simultaneously for
all signed weights.  No assumption that the ambient graph is saturated
or already a canonical template is used. -/
theorem exists_phase_module_eq : ∃ phaseChoice : Bool, ∀ y : Data → ℝ, ∀ e : Module,
    D y e = CylinderPhysicalModel.moduleDefect phaseChoice (y ∘ emb) e +
      D (exteriorWeight emb y) e := by
  obtain ⟨phaseChoice, hp⟩ := StructuralCylinderRelations.exists_phase term init mark P E block H hC S hcover C W
  refine ⟨phaseChoice, fun y e => ?_⟩
  have hG : (PS).G.defect y y =
      (if phaseChoice then CylinderPhysicalModel.F.defect (y ∘ emb) (y ∘ emb)
        else CylinderPhysicalModel.J.defect (y ∘ emb) (y ∘ emb)) +
      (PS).G.defect (exteriorWeight emb y) (exteriorWeight emb y) := by
    cases phaseChoice <;> simp only [Bool.false_eq_true, ite_true] at hp ⊢
    · rw [CylinderPhysicalModel.J, matching_defect]
      exact matching_split M input P E block H hH S hcover C W hunique
        (StructuralPhaseRules.leftTypes (payload term) (seeds term init mark)) {phase term} (PS).G _ _
        CylinderPhysicalModel.phaseSource_injective hp (L).phase_source_domain (L).phase_port_domain y
    · rw [CylinderPhysicalModel.F, matching_defect]
      exact matching_split M input P E block H hH S hcover C W hunique
        (StructuralPhaseRules.leftTypes (payload term) (seeds term init mark)) {phase term} (PS).G _ _
        CylinderPhysicalModel.phaseSource_injective hp (L).phase_source_domain
        ((L).phase_port_domain.trans CylinderPhysicalTyping.Labeling.alternate_phase_image.symm) y
  fin_cases e
  · exact jc_defect_eq M input P E block H hH S hcover C W hunique y
  · exact rc_defect_eq M input P E block H hH S hcover C W hunique y
  · exact kc_defect_eq M input P E block H hH S hcover C W hunique y
  · exact time_defect_eq M input P E block H hH S hcover C W hunique y
  · exact J_defect_eq M input P E block H hH S hcover C W hunique y
  · exact F_defect_eq M input P E block H hH S hcover C W hunique y
  · exact hG

include W hunique in
theorem exists_phase_total_eq : ∃ phaseChoice : Bool, ∀ y : Data → ℝ,
    StructuralPhysicalDefect.totalDefect term init mark P E block H hL S hcover
      (exteriorWeight emb y) =
      ∑ e, (D y e - CylinderPhysicalModel.moduleDefect phaseChoice (y ∘ emb) e) := by
  obtain ⟨phaseChoice, hp⟩ := exists_phase_module_eq M input P E block H hH S hcover C W hunique
  refine ⟨phaseChoice, fun y => ?_⟩
  rw [← StructuralPhysicalDefect.sum_moduleDefect]
  apply Finset.sum_congr rfl
  intro e _
  have he := hp y e
  linarith

include W in
theorem payload_mem : p ∈ (PS).payload :=
  (mem_phase_payload term init mark P E block H hL S hcover p).mpr ⟨W.members.1, W.payload_declared⟩

include C W in
omit [NeZero C.cylinder.width] in
theorem anchor_pair : (p, b₀) ∈ (PS).J.pairs :=
  StructuralCylinderRelations.J_pair term init mark P E block H hC S hcover C W 0

omit [NeZero C.cylinder.width] in
@[simp] theorem exterior_payload (y : Data → ℝ) : exteriorWeight emb y p = 0 :=
  exteriorWeight_core emb y CylinderPhysicalModel.payload

include W in
omit [NeZero C.cylinder.width] in
theorem exterior_anchorZero (y : Data → ℝ) :
    StructuralClockedAnchorPast.AnchorZero M input P E block H hH S hcover (exteriorWeight emb y) :=
  StructuralClockedAnchorExtinction.anchorZero_of_chosen M input P E block H hH S hcover _
    (payload_mem M input P E block H hH S hcover W)
    (anchor_pair M input P E block H hH S hcover C W)
    (exterior_payload M input P E block H hH S hcover C y)

end TuranUniversality.StructuralThree.StructuralClockedExterior
