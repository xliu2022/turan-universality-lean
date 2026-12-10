module

public import TuranUniversality.StructuralThree.StructuralCylinderPorts

/-!
# The entire physical cylinder embeds in the original graph

The map retains every actual master, horizontal port, output port, the
payload, and both phase ports.  Injectivity follows from the actual
matching capacities and the disjoint physical type declarations.  These
are the concrete vertices needed for the completed-score comparison.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.StructuralCylinderEmbedding

open StructuralPhysicalTypes DecodedMatchingExtraction RootedGraphSplit
  StructuralCausalCylinder StructuralCylinderPorts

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

local notation "Cell" => CylinderPhysicalModel.Cell C.cylinder.height C.cylinder.width
local notation "Event" => CylinderPhysicalModel.Event C.cylinder.height C.cylinder.width
local notation "Vertex" => CylinderPhysicalModel.Vertex C.cylinder.height C.cylinder.width
local notation "mv" => masterVertex terminal initial seed P E block H hH S hcover C
local notation "hv" => horizontalVertex terminal initial seed P E block H hH S hcover C
local notation "ov" => outputVertex terminal initial seed P E block H hH S hcover C
local notation "st" => cellState terminal initial seed P E block H hH S hcover C

def phaseIndex (i : Fin 3) : Fin 4 := ![0, 2, 3] i

theorem phaseIndex_injective : Function.Injective phaseIndex := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [phaseIndex]

def phaseVertex (i : Fin 3) : Data := ![p, b₀, b₁] i

omit [DecidableEq Data] in
theorem phaseVertex_eq (i : Fin 3) :
    phaseVertex (p := p) (b₀ := b₀) (b₁ := b₁) i = (![p, c, b₀, b₁] : Fin 4 → Data) (phaseIndex i) := by
  fin_cases i <;> rfl

include W in
omit [Fintype Roots] in
theorem phaseVertex_injective : Function.Injective (phaseVertex (p := p) (b₀ := b₀) (b₁ := b₁)) := by
  intro i j h
  apply phaseIndex_injective
  apply W.distinct
  simpa only [← phaseVertex_eq] using h

noncomputable def embedding : Vertex → Data :=
  Sum.elim mv (Sum.elim hv (Sum.elim ov (phaseVertex (p := p) (b₀ := b₀) (b₁ := b₁))))

noncomputable def physicalKind : Vertex → Kind State terminal :=
  Sum.elim (fun v => master terminal (st v))
    (Sum.elim (fun v => horizontal terminal (st v))
      (Sum.elim (fun e => output terminal (outputState terminal initial seed P E block H hH S hcover C e))
        (fun i : Fin 3 => if i = 0 then payload terminal else phase terminal)))

local notation "emb" => embedding terminal initial seed P E block H hH S hcover C (p := p) (b₀ := b₀) (b₁ := b₁)
local notation "pk" => physicalKind terminal initial seed P E block H hH S hcover C

include W in
theorem embedding_declared (v : Vertex) :
    GuardedRootCode.candidates E (outer H) (emb v) = {pk v} := by
  rcases v with v | v | v | i
  · exact master_declared terminal initial seed P E block H hH S hcover C v
  · exact horizontal_declared terminal initial seed P E block H hH S hcover C v
  · exact output_declared terminal initial seed P E block H hH S hcover C v
  · fin_cases i
    · exact W.payload_declared
    · exact W.first_declared
    · exact W.second_declared

include W in
theorem embedding_mem (v : Vertex) : emb v ∈ S := by
  rcases v with v | v | v | i
  · exact master_mem terminal initial seed P E block H hH S hcover C v
  · exact (horizontal_spec terminal initial seed P E block H hH S hcover C v).1
  · exact (output_spec terminal initial seed P E block H hH S hcover C v).1
  · fin_cases i
    · exact W.members.1
    · exact W.members.2.2.1
    · exact W.members.2.2.2

omit [Fintype State] [DecidableEq State] in
def kindRole : Kind State terminal → Fin 4
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr _)) => 3

omit [Fintype Roots] [Fintype State] [DecidableEq State] in
def vertexRole {H W : ℕ} : CylinderPhysicalModel.Vertex H W → Fin 4
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr _)) => 3

theorem physicalKind_role (v : Vertex) : kindRole terminal (pk v) = vertexRole v := by
  rcases v with v | v | v | i
  · rfl
  · rfl
  · rfl
  · fin_cases i <;> rfl

include W in
/-- The actual whole physical carrier has no identifications, including
between different port sorts and the two phase ports. -/
theorem embedding_injective : Function.Injective emb := by
  intro a b hab
  have hk : pk a = pk b := Finset.singleton_inj.mp
    ((embedding_declared terminal initial seed P E block H hH S hcover C W a).symm.trans
      (hab ▸ embedding_declared terminal initial seed P E block H hH S hcover C W b))
  have hr := congrArg (kindRole terminal) hk
  rw [physicalKind_role, physicalKind_role] at hr
  rcases a with a | a | a | a <;> rcases b with b | b | b | b
  all_goals try { norm_num [vertexRole] at hr }
  · exact congrArg Sum.inl (master_injective terminal initial seed P E block H hH S hcover C hab)
  · exact congrArg (fun v => Sum.inr (Sum.inl v))
      (horizontal_injective terminal initial seed P E block H hH S hcover C hab)
  · exact congrArg (fun v => Sum.inr (Sum.inr (Sum.inl v)))
      (output_injective terminal initial seed P E block H hH S hcover C hab)
  · exact congrArg (fun v => Sum.inr (Sum.inr (Sum.inr v)))
      (phaseVertex_injective terminal initial seed E block H S W hab)

theorem payload_eq : emb CylinderPhysicalModel.payload = p := rfl

theorem seed_eq [NeZero C.cylinder.width] : emb CylinderPhysicalModel.seed = c := by
  change (C.cylinder.row 0).vertex 0 = c
  rw [(C.cylinder.row 0).start_eq, C.cylinder.first]

end TuranUniversality.StructuralThree.StructuralCylinderEmbedding
