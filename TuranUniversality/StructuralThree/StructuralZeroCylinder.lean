module

public import TuranUniversality.StructuralThree.StructuralZeroDefect
public import TuranUniversality.StructuralThree.StructuralCausalCylinder
public import TuranUniversality.StructuralThree.ZeroCylinderGeometry

@[expose] public section

/-! # Actual zero-defect cylinders have exact weights and closed components

A positive declared payload and zero actual physical defect produce a
finite cylinder without a score or macro bound. Every row has the exact
power-of-two weight profile. Boundary types and matching capacities prove
that its cells are the whole undirected master component. The actual
single phase anchor identifies every nonzero eligible seed with its seed.
This does not assert that every master component contains an eligible seed.
-/

namespace TuranUniversality.StructuralThree.StructuralZeroCylinder

open scoped BigOperators
open StructuralPhysicalTypes DecodedMatchingExtraction RootedGraphSplit
  StructuralHorizontalEnergy StructuralTimeExtraction StructuralLocalCompiler
  StructuralPhysicalDefect StructuralTimeEnergy StructuralCausalCylinder
  StructuralEffectiveCompletion StructuralPositiveGain ComputationalArrows

universe u v w
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  {Data : Type w} [DecidableEq Data]
  {n : ℕ} (P : RGraph (Fin n) 3)
  (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
  (H : RGraph (Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free
    (StructuralCausalRules.rootedFamily terminal initial seed P E block) H)
  (S : Finset Data) (hcover : Covered (outer H) S)

local notation "hL" => StructuralCausalRules.local_avoidance terminal initial seed P E block H hH
local notation "D" => totalDefect terminal initial seed P E block H hL S hcover
local notation "HM" => typedHorizontal terminal initial seed P E block H hL S hcover
local notation "VM" => typedVertical terminal initial seed P E block H hL S hcover
local notation "PS" => phaseSystem terminal initial seed P E block H hL S hcover
local notation "N" => fullNetwork terminal initial seed P E block H hL S hcover
local notation "AM" => PhaseAttachment.attachment PS

variable {x : Data → ℝ} {p c b b₀ b₁ : Data}
  (C : StructuralCausalCylinder.Certificate terminal initial seed P E block H hH S hcover x p c b)

/-- The initial and terminal declarations close both time boundaries;
no extra actual master can attach to an internal or boundary cell. -/
theorem master_component_iff (z : Data) :
    ZeroCylinderGeometry.Connected (H := HM) (V := VM) c z ↔
      z ∈ ZeroCylinderGeometry.vertices C.cylinder := by
  apply ZeroCylinderGeometry.component_iff C.cylinder
  · intro i hm
    obtain ⟨s,hs,hdecl⟩ := C.initial_row i
    obtain ⟨_,k,hk,hkd⟩ := (mem_vertices E (outer H) (timeCenters terminal initial) S _).mp hm
    have hks : k = master terminal s := Finset.singleton_inj.mp (hkd.symm.trans hdecl)
    exact initial_no_time_center terminal initial s hs (hks ▸ hk)
  · intro i hm
    obtain ⟨s,hs,hdecl⟩ := C.terminal_row i
    obtain ⟨_,k,hk,hkd⟩ := (mem_vertices E (outer H) (nonterminalMasters terminal) S _).mp hm
    have hks : k = master terminal s := Finset.singleton_inj.mp (hkd.symm.trans hdecl)
    exact terminal_no_output terminal s hs (hks ▸ hk)

theorem seed_weight_eq (hzero : D x = 0)
    (F : PhaseCompletion.Completion PS p c b₀ b₁) : x c = x p := by
  exact (PhaseZeroEnergy.connected_weight_eq PS x
    (StructuralZeroDefect.phase_zero terminal initial seed P E block H hL S hcover x hzero)
    ((F.component c).mpr (Or.inr (Or.inl rfl)))).symm

/-- The actual physical kernel fixes the weight of every master in
time row t, normalized at the payload. -/
theorem master_weight_eq (hzero : D x = 0)
    (F : PhaseCompletion.Completion PS p c b₀ b₁)
    (t : Fin (C.cylinder.height+1)) (i : ℕ) :
    x ((C.cylinder.row t).vertex i) = (2:ℝ)^t.val*x p := by
  rw [ZeroCylinderGeometry.weight_eq C.cylinder x
    (fun _ _ h => StructuralZeroDefect.horizontal_weight_eq terminal initial seed P E block
      H hL S hcover x hzero h)
    (fun _ _ h => StructuralZeroDefect.vertical_weight_eq terminal initial seed P E block
      H hL S hcover x hzero h),
    seed_weight_eq terminal initial seed P E block H hH S hcover hzero F]

theorem horizontal_port_exact (hzero : D x = 0)
    (F : PhaseCompletion.Completion PS p c b₀ b₁)
    (t : Fin (C.cylinder.height+1)) (i : ℕ) :
    ∃ h ∈ S, UnitJ E block (outer H) (schema terminal initial)
      ((C.cylinder.row t).vertex i) h ∧ x h = (2:ℝ)^t.val*x p := by
  obtain ⟨h,hh,hJ,_⟩ := C.horizontal_ports t i
  refine ⟨h,hh,hJ,?_⟩
  rw [StructuralZeroDefect.horizontal_port_weight_eq terminal initial seed P E block H hL S hcover
    x hzero (vertices_subset E (outer H) (masters terminal) S ((C.cylinder.row t).mem i)) hh hJ]
  exact master_weight_eq terminal initial seed P E block H hH S hcover C hzero F t i

theorem output_port_exact (hzero : D x = 0)
    (F : PhaseCompletion.Completion PS p c b₀ b₁) (t : Fin C.cylinder.height) (i : ℕ) :
    ∃ o ∈ S, UnitK E block (outer H) (schema terminal initial)
      ((C.cylinder.row t.castSucc).vertex i) o ∧ x o = (2:ℝ)^t.val*x p := by
  obtain ⟨o,ho,hK,_⟩ := C.output_ports t i
  refine ⟨o,ho,hK,?_⟩
  rw [StructuralZeroDefect.output_port_weight_eq terminal initial seed P E block H hL S hcover
    x hzero (vertices_subset E (outer H) (masters terminal) S
      ((C.cylinder.row t.castSucc).mem i)) ho hK]
  exact master_weight_eq terminal initial seed P E block H hH S hcover C hzero F t.castSucc i

/-- The unique actual phase anchor rules out every other nonzero
eligible seed anywhere in the selected support. -/
theorem nonzero_seed_unique (hzero : D x = 0)
    (F : PhaseCompletion.Completion PS p c b₀ b₁)
    (z : Data) (hz : z ∈ (PS).seeds) (hxz : x z ≠ 0) : z = c := by
  have hzX := (Finset.mem_sdiff.mp hz).1
  have hzN := (Finset.mem_sdiff.mp hz).2
  have hz4 := PhaseZeroEnergy.nonzero_support_subset_four PS x
    (StructuralZeroDefect.phase_zero terminal initial seed P E block H hL S hcover x hzero)
    F z (Finset.mem_union_left _ hzX) hxz
  rcases hz4 with rfl | hc | rfl | rfl
  · exact False.elim (hzN F.payload_mem)
  · exact hc
  · exact False.elim (Finset.disjoint_left.mp (PS).disjoint hzX F.first_mem)
  · exact False.elim (Finset.disjoint_left.mp (PS).disjoint hzX F.second_mem)

variable [Fintype Data]

/-- No score threshold is needed at zero defect. A positive actual
payload forces its actual complete phase and closed exact-weight cylinder. -/
theorem phase_and_exact_cylinder_of_zero
    (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) (hsupport : ∀ a, a ∉ S → x a = 0)
    (p : Data) (hpS : p ∈ S)
    (hp : GuardedRootCode.candidates E (outer H) p = {payload terminal})
    (hxp : 0 < x p) (hzero : D x = 0) :
    ∃ c b₀ b₁, ∃ _F : PhaseCompletion.Completion PS p c b₀ b₁,
      ∃ b, ∃ C : StructuralCausalCylinder.Certificate terminal initial seed P E block H hH S hcover x p c b,
        (∀ t i, x ((C.cylinder.row t).vertex i) = (2:ℝ)^t.val*x p) ∧
        (∀ z, ZeroCylinderGeometry.Connected (H := HM) (V := VM) c z ↔
          z ∈ ZeroCylinderGeometry.vertices C.cylinder) ∧
        (∀ z ∈ (PS).seeds, x z ≠ 0 → z = c) := by
  classical
  let v : ℝ := ∑ a, x a
  have hv : 0 < v := hxp.trans_le (Finset.single_le_sum (fun a _ => hx a) (Finset.mem_univ p))
  let γ : ℝ := 128*v+1
  have hγpos : 0 < γ := by dsimp [γ]; positivity
  have hγ : 128*1*v < γ := by dsimp [γ]; linarith
  have hbudget : D x < 1*(x p)^3/γ := by rw [hzero]; positivity
  have hpA : p ∈ (PS).payload :=
    (mem_phase_payload terminal initial seed P E block H hL S hcover p).mpr ⟨hpS,hp⟩
  obtain ⟨c,b₀,b₁,F,_⟩ := PhaseZeroEnergy.completion_of_nonzero PS x
    (StructuralZeroDefect.phase_zero terminal initial seed P E block H hL S hcover x hzero)
    p hpA (ne_of_gt hxp)
  have W := StructuralPhaseCompletion.witness_of_completion terminal initial seed P E block H hL
    S hcover p c b₀ b₁ F
  obtain ⟨s,hsi,_,hcs⟩ := W.seed_declared
  have hpc : (p,c) ∈ (AM).pairs := by
    rw [PhaseAttachment.pairs_eq_singleton_of_completion PS F]
    exact Finset.mem_singleton_self _
  have hreachFull : (N).Reachable p c :=
    .single (attachment_step terminal initial seed P E block H hL S hcover hpc)
  let T := StructuralCausalTermination.arrows terminal initial seed P E block H hL S hcover
  have hreachCausal : T.network.Reachable p c :=
    .single (T.horizontal_step (Finset.mem_union_right _ hpc))
  obtain ⟨b,t,ht,hbs,path,_,_,hsteps,_⟩ :=
    StructuralCausalTermination.terminal_path_of_reachable terminal initial seed P E block H hL
      S hcover x hx p v hxp hv le_rfl
      (causalNetwork_small_of_budget terminal initial seed P E block H hL S hcover
        x p 1 v γ hsupport hxp (by norm_num) hv hγ hbudget) hcs hreachCausal
  obtain ⟨C⟩ := cylinder_of_path terminal initial seed P E block H hH S hcover
    x hx p 1 v γ (by norm_num) le_rfl hγ hbudget
    (master_mem_of_declared terminal E H S W.members.2.1 hcs) hreachFull
    ((masterFlag_declared terminal E H initial hcs).trans hsi)
    ((masterFlag_declared terminal E H terminal hbs).trans ht) path hsteps
  exact ⟨c,b₀,b₁,F,b,C,
    master_weight_eq terminal initial seed P E block H hH S hcover C hzero F,
    master_component_iff terminal initial seed P E block H hH S hcover C,
    nonzero_seed_unique terminal initial seed P E block H hH S hcover hzero F⟩

end TuranUniversality.StructuralThree.StructuralZeroCylinder
