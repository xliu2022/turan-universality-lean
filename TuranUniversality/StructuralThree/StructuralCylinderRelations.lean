module

public import TuranUniversality.StructuralThree.StructuralCylinderEmbedding
public import TuranUniversality.StructuralThree.StructuralSeedUniqueness

/-!
# Every physical relation of the embedded core is an actual relation

All six complete copy matchings and both leaves of each time star are
read from the original graph.  The actual four-position phase witness
chooses one of the two literal phase templates.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.StructuralCylinderRelations

open StructuralPhysicalTypes DecodedMatchingExtraction RootedGraphSplit
  StructuralHorizontalEnergy StructuralTimeExtraction StructuralLocalCompiler
  StructuralCausalCylinder StructuralCylinderPorts StructuralCylinderEmbedding

universe u v w
set_option backward.isDefEq.respectTransparency false

variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  {Data : Type w} [DecidableEq Data]
  {q : ℕ} (P : RGraph (Fin q) 3)
  (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
  (H : RGraph (Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free
    (StructuralCausalRules.rootedFamily terminal initial seed P E block) H)
  (S : Finset Data) (hcover : Covered (outer H) S)
  {x : Data → ℝ} {p c b b₀ b₁ : Data}
  (C : Certificate terminal initial seed P E block H hH S hcover x p c b)
  (W : StructuralPhaseCompletion.Witness terminal initial seed E block H S p c b₀ b₁)

local notation "hL" => StructuralCausalRules.local_avoidance terminal initial seed P E block H hH
local notation "JC" => jcMatching terminal initial seed P E block H hL S hcover
local notation "RC" => rcMatching terminal initial seed P E block H hL S hcover
local notation "KC" => kcMatching terminal initial seed P E block H hL S hcover
local notation "TH" => timeHMatching terminal initial seed P E block H hL S hcover
local notation "TB" => timeBMatching terminal initial seed P E block H hL S hcover
local notation "PS" => phaseSystem terminal initial seed P E block H hL S hcover
local notation "Cell" => CylinderPhysicalModel.Cell C.cylinder.height C.cylinder.width
local notation "Event" => CylinderPhysicalModel.Event C.cylinder.height C.cylinder.width
local notation "emb" => embedding terminal initial seed P E block H hH S hcover C (p := p) (b₀ := b₀) (b₁ := b₁)

local instance : NeZero C.cylinder.width := ⟨Nat.ne_of_gt C.cylinder.width_pos⟩

theorem jc_pair (v : Cell) :
    (emb (CylinderPhysicalModel.master v), emb (CylinderPhysicalModel.horizontal v)) ∈ (JC).pairs :=
  StructuralCylinderPorts.jc_pair terminal initial seed P E block H hH S hcover C v

theorem rc_pair (v : Cell) :
    (emb (CylinderPhysicalModel.horizontal v), emb (CylinderPhysicalModel.master (CylinderPhysicalModel.next v))) ∈
      (RC).pairs := by
  have heq : nextCell terminal initial seed P E block H hH S hcover C v = CylinderPhysicalModel.next v := by
    apply Prod.ext
    · rfl
    · apply Fin.ext
      simp [nextCell, CylinderPhysicalModel.next, Fin.val_add, Nat.add_mod]
  simpa only [embedding, CylinderPhysicalModel.horizontal, CylinderPhysicalModel.master,
    Sum.elim_inl, Sum.elim_inr, heq] using
    StructuralCylinderPorts.rc_pair terminal initial seed P E block H hH S hcover C v

theorem kc_pair (e : Event) :
    (emb (CylinderPhysicalModel.master (CylinderPhysicalModel.before e)), emb (CylinderPhysicalModel.output e)) ∈
      (KC).pairs :=
  StructuralCylinderPorts.kc_pair terminal initial seed P E block H hH S hcover C e

theorem time_pairs (e : Event) :
    (emb (CylinderPhysicalModel.master (CylinderPhysicalModel.after e)),
      emb (CylinderPhysicalModel.horizontal (CylinderPhysicalModel.before e))) ∈ (TH).pairs ∧
    (emb (CylinderPhysicalModel.master (CylinderPhysicalModel.after e)), emb (CylinderPhysicalModel.output e)) ∈
      (TB).pairs :=
  StructuralCylinderPorts.time_pairs terminal initial seed P E block H hH S hcover C e

def source (i : Fin 2) : Data := if i = 0 then p else c
def port (i : Fin 2) : Data := if i = 0 then b₀ else b₁

theorem source_eq (i : Fin 2) : emb (CylinderPhysicalModel.phaseSource i) = source (p := p) (c := c) i := by
  fin_cases i
  · rfl
  · exact seed_eq terminal initial seed P E block H hH S hcover C

theorem port_eq (i : Fin 2) : emb (CylinderPhysicalModel.phasePort i) = port (b₀ := b₀) (b₁ := b₁) i := by
  fin_cases i <;> rfl

include W in
theorem source_mem (i : Fin 2) : source (p := p) (c := c) i ∈ (PS).X := by
  fin_cases i
  · exact (PS).payload_subset ((mem_phase_payload terminal initial seed P E block H hL S hcover p).mpr
      ⟨W.members.1, W.payload_declared⟩)
  · obtain ⟨s, hi, hs, hd⟩ := W.seed_declared
    exact (Finset.mem_sdiff.mp
      (StructuralSeedUniqueness.seed_mem_of_declared terminal initial seed P E block H hL S hcover
        W.members.2.1 hd hi hs)).1

include W in
theorem port_mem (i : Fin 2) : port (b₀ := b₀) (b₁ := b₁) i ∈ (PS).Y := by
  fin_cases i
  · exact (mem_vertices_singleton E (outer H) (phase terminal) S b₀).mpr
      ⟨W.members.2.2.1, W.first_declared⟩
  · exact (mem_vertices_singleton E (outer H) (phase terminal) S b₁).mpr
      ⟨W.members.2.2.2, W.second_declared⟩

include W in
theorem phase_pair (e : Fin 3) (i j : Fin 2)
    (hrel : DecodedGuardedPatterns.Relation block (outer H) (some (![4, 5, 6] e))
      (source (p := p) (c := c) i) (port (b₀ := b₀) (b₁ := b₁) j)) :
    (source (p := p) (c := c) i, port (b₀ := b₀) (b₁ := b₁) j) ∈ (![(PS).J, (PS).F, (PS).G] e).pairs := by
  have hs := source_mem terminal initial seed P E block H hH S hcover W i
  have ht := port_mem terminal initial seed P E block H hH S hcover W j
  fin_cases e <;>
    exact (mem_pairs E block (outer H)
      (StructuralPhaseRules.leftTypes (payload terminal) (seeds terminal initial seed))
      {phase terminal} _ S _).mpr ⟨hs, ht, hrel⟩

include W in
theorem J_pair (i : Fin 2) :
    (emb (CylinderPhysicalModel.phaseSource i), emb (CylinderPhysicalModel.phasePort i)) ∈ (PS).J.pairs := by
  rw [source_eq, port_eq]
  apply phase_pair terminal initial seed P E block H hH S hcover W 0 i i
  fin_cases i
  · exact W.J_payload
  · exact W.J_seed

include W in
theorem F_pair (i : Fin 2) :
    (emb (CylinderPhysicalModel.phaseSource i), emb (CylinderPhysicalModel.phasePort (i + 1))) ∈ (PS).F.pairs := by
  rw [source_eq, port_eq]
  apply phase_pair terminal initial seed P E block H hH S hcover W 1 i (i + 1)
  fin_cases i
  · exact W.F_payload
  · exact W.F_seed

include W in
/-- The original graph selects one of the two complete third matchings. -/
theorem exists_phase : ∃ phaseChoice : Bool, ∀ i : Fin 2,
    (emb (CylinderPhysicalModel.phaseSource i),
      emb (CylinderPhysicalModel.phasePort (if phaseChoice then i + 1 else i))) ∈ (PS).G.pairs := by
  rcases W.phase with hJ | hF
  · refine ⟨false, fun i => ?_⟩
    rw [source_eq, port_eq]
    apply phase_pair terminal initial seed P E block H hH S hcover W 2 i i
    fin_cases i
    · exact hJ.1
    · exact hJ.2
  · refine ⟨true, fun i => ?_⟩
    rw [source_eq, port_eq]
    apply phase_pair terminal initial seed P E block H hH S hcover W 2 i (i + 1)
    fin_cases i
    · exact hF.1
    · exact hF.2

end TuranUniversality.StructuralThree.StructuralCylinderRelations
