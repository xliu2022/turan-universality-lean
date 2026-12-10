module

public import TuranUniversality.StructuralThree.StructuralLegalCylinder
public import TuranUniversality.StructuralThree.StructuralZeroCylinder
public import TuranUniversality.StructuralThree.CylinderPhysicalModel

/-!
# All copied physical ports of the actual completed cylinder

The ports are chosen from incidences already proved by the physical
budget.  The original matching capacities make those choices unique and
injective.  The copied states and all four time incidences are read from
the actual graph, rather than added as semantic assumptions.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.StructuralCylinderPorts

open StructuralPhysicalTypes DecodedMatchingExtraction RootedGraphSplit
  StructuralHorizontalEnergy StructuralTimeExtraction StructuralLocalCompiler
  StructuralCausalCylinder ComputationalArrows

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
  {x : Data → ℝ} {p c b : Data}
  (C : Certificate terminal initial seed P E block H hH S hcover x p c b)

local notation "hL" => StructuralCausalRules.local_avoidance terminal initial seed P E block H hH
local notation "JC" => jcMatching terminal initial seed P E block H hL S hcover
local notation "RC" => rcMatching terminal initial seed P E block H hL S hcover
local notation "KC" => kcMatching terminal initial seed P E block H hL S hcover
local notation "TH" => timeHMatching terminal initial seed P E block H hL S hcover
local notation "TB" => timeBMatching terminal initial seed P E block H hL S hcover
local notation "Cell" => CylinderPhysicalModel.Cell C.cylinder.height C.cylinder.width
local notation "Event" => CylinderPhysicalModel.Event C.cylinder.height C.cylinder.width

noncomputable def masterVertex (v : Cell) : Data := C.cylinder.cell v

noncomputable def horizontalVertex (v : Cell) : Data :=
  Classical.choose (C.horizontal_ports v.1 v.2.val)

noncomputable def outputVertex (e : Event) : Data :=
  Classical.choose (C.output_ports e.1 e.2.val)

local notation "mv" => masterVertex terminal initial seed P E block H hH S hcover C
local notation "hv" => horizontalVertex terminal initial seed P E block H hH S hcover C
local notation "ov" => outputVertex terminal initial seed P E block H hH S hcover C

theorem master_mem (v : Cell) : mv v ∈ S :=
  vertices_subset E (outer H) (masters terminal) S (C.cylinder.cell_mem v)

theorem horizontal_spec (v : Cell) : hv v ∈ S ∧
    UnitJ E block (outer H) (schema terminal initial) (mv v) (hv v) ∧ x p / 4 < x (hv v) :=
  Classical.choose_spec (C.horizontal_ports v.1 v.2.val)

theorem output_spec (e : Event) : ov e ∈ S ∧
    UnitK E block (outer H) (schema terminal initial)
      (mv (CylinderPhysicalModel.before e)) (ov e) ∧ x p / 4 < x (ov e) :=
  Classical.choose_spec (C.output_ports e.1 e.2.val)

theorem jc_pair (v : Cell) : (mv v, hv v) ∈ (JC).pairs :=
  (mem_jcMatching terminal initial seed P E block H hL S hcover _ _).mpr
    ⟨master_mem terminal initial seed P E block H hH S hcover C v,
      (horizontal_spec terminal initial seed P E block H hH S hcover C v).1,
      (horizontal_spec terminal initial seed P E block H hH S hcover C v).2.1⟩

theorem kc_pair (e : Event) : (mv (CylinderPhysicalModel.before e), ov e) ∈ (KC).pairs :=
  (mem_kcMatching terminal initial seed P E block H hL S hcover _ _).mpr
    ⟨master_mem terminal initial seed P E block H hH S hcover C _,
      (output_spec terminal initial seed P E block H hH S hcover C e).1,
      (output_spec terminal initial seed P E block H hH S hcover C e).2.1⟩

theorem master_injective : Function.Injective mv := C.embedded

theorem horizontal_injective : Function.Injective hv := by
  intro a b hab
  apply C.embedded
  exact congrArg Prod.fst ((JC).right_injective
    (jc_pair terminal initial seed P E block H hH S hcover C a)
    (jc_pair terminal initial seed P E block H hH S hcover C b) hab)

theorem output_injective : Function.Injective ov := by
  intro a b hab
  apply CylinderPhysicalModel.before_injective
  apply C.embedded
  exact congrArg Prod.fst ((KC).right_injective
    (kc_pair terminal initial seed P E block H hH S hcover C a)
    (kc_pair terminal initial seed P E block H hH S hcover C b) hab)

def nextCell (v : Cell) : Cell :=
  (v.1, ⟨(v.2.val + 1) % C.cylinder.width, Nat.mod_lt _ C.cylinder.width_pos⟩)

theorem rc_pair (v : Cell) :
    (hv v, mv (nextCell terminal initial seed P E block H hH S hcover C v)) ∈ (RC).pairs := by
  have hh := StructuralLegalCylinder.horizontal_coordinates_arrow terminal initial seed P E block H hH S hcover C
    (z := v) (z' := nextCell terminal initial seed P E block H hH S hcover C v) ⟨rfl, rfl⟩
  obtain ⟨_, hb, h, hhS, hj, hr⟩ := hh
  have hj' := (mem_jcMatching terminal initial seed P E block H hL S hcover _ _).mpr
    ⟨master_mem terminal initial seed P E block H hH S hcover C v, hhS, hj⟩
  have heq : hv v = h := congrArg Prod.snd ((JC).left_injective
    (jc_pair terminal initial seed P E block H hH S hcover C v) hj' rfl)
  rw [heq]
  exact (mem_rcMatching terminal initial seed P E block H hL S hcover _ _).mpr ⟨hhS, hb, hr⟩

/-- Both time leaves are the already chosen same-source unit copies. -/
theorem time_pairs (e : Event) :
    (mv (CylinderPhysicalModel.after e), hv (CylinderPhysicalModel.before e)) ∈ (TH).pairs ∧
    (mv (CylinderPhysicalModel.after e), ov e) ∈ (TB).pairs := by
  have ht := (mem_typedVertical terminal initial seed P E block H hL S hcover _ _).mp
    (C.cylinder.vertical e.1 e.2.val)
  obtain ⟨ha, hb, h, hhS, o, hoS, hj, hk, hth, htb⟩ := ht
  have hj' := (mem_jcMatching terminal initial seed P E block H hL S hcover _ _).mpr ⟨ha, hhS, hj⟩
  have hk' := (mem_kcMatching terminal initial seed P E block H hL S hcover _ _).mpr ⟨ha, hoS, hk⟩
  have heqh : hv (CylinderPhysicalModel.before e) = h := congrArg Prod.snd ((JC).left_injective
    (jc_pair terminal initial seed P E block H hH S hcover C (CylinderPhysicalModel.before e)) hj' rfl)
  have heqo : ov e = o := congrArg Prod.snd ((KC).left_injective
    (kc_pair terminal initial seed P E block H hH S hcover C e) hk' rfl)
  rw [heqh, heqo]
  exact ⟨(mem_timeHMatching terminal initial seed P E block H hL S hcover _ _).mpr ⟨hb, hhS, hth⟩,
    (mem_timeBMatching terminal initial seed P E block H hL S hcover _ _).mpr ⟨hb, hoS, htb⟩⟩

noncomputable def cellState (v : Cell) : State :=
  StructuralLegalCylinder.state terminal initial seed P E block H hH S hcover C v

local notation "st" => cellState terminal initial seed P E block H hH S hcover C

theorem master_declared (v : Cell) :
    GuardedRootCode.candidates E (outer H) (mv v) = {master terminal (st v)} :=
  StructuralLegalCylinder.state_declared terminal initial seed P E block H hH S hcover C v

theorem horizontal_declared (v : Cell) :
    GuardedRootCode.candidates E (outer H) (hv v) = {horizontal terminal (st v)} := by
  obtain ⟨s, hm, hh, _⟩ :=
    (PhysicalComputationalArrows.unitJ_iff_same_state terminal initial E block (outer H) (inner H)
      (computational_free terminal initial seed P E block H hL) _ _).mp
        (horizontal_spec terminal initial seed P E block H hH S hcover C v).2.1
  have heq : s = st v := Sum.inl.inj (Finset.singleton_inj.mp
    (hm.symm.trans (master_declared terminal initial seed P E block H hH S hcover C v)))
  simpa only [heq] using hh

theorem event_nonterminal (e : Event) : terminal (st (CylinderPhysicalModel.before e)) = false := by
  obtain ⟨s, hm, _, _⟩ :=
    (PhysicalComputationalArrows.unitK_iff_same_nonterminal_state terminal initial E block (outer H) (inner H)
      (computational_free terminal initial seed P E block H hL) _ _).mp
        (output_spec terminal initial seed P E block H hH S hcover C e).2.1
  have heq : s.val = st (CylinderPhysicalModel.before e) := Sum.inl.inj (Finset.singleton_inj.mp
    (hm.symm.trans (master_declared terminal initial seed P E block H hH S hcover C _)))
  exact heq ▸ s.property

noncomputable def outputState (e : Event) : Nonterminal State terminal :=
  ⟨st (CylinderPhysicalModel.before e), event_nonterminal terminal initial seed P E block H hH S hcover C e⟩

theorem output_declared (e : Event) :
    GuardedRootCode.candidates E (outer H) (ov e) =
      {output terminal (outputState terminal initial seed P E block H hH S hcover C e)} := by
  obtain ⟨s, hm, ho, _⟩ :=
    (PhysicalComputationalArrows.unitK_iff_same_nonterminal_state terminal initial E block (outer H) (inner H)
      (computational_free terminal initial seed P E block H hL) _ _).mp
        (output_spec terminal initial seed P E block H hH S hcover C e).2.1
  have heq : s = outputState terminal initial seed P E block H hH S hcover C e :=
    Subtype.ext (Sum.inl.inj (Finset.singleton_inj.mp
      (hm.symm.trans (master_declared terminal initial seed P E block H hH S hcover C _))))
  simpa only [heq] using ho

end TuranUniversality.StructuralThree.StructuralCylinderPorts
