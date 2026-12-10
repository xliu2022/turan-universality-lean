module

public import TuranUniversality.StructuralThree.FiniteZeroGainPaths
public import TuranUniversality.StructuralThree.StructuralCausalCylinder

@[expose] public section

/-! # Every positive zero-defect master component on a finite support

No payload or phase anchor is assumed. Actual zero physical defect gives
both time boundaries, complete horizontal rows, equal-width transport,
and a closed embedded initial-to-terminal cylinder through any positive
master. Its weights are exactly a scalar multiple of the gain profile.
The ambient data type may be infinite; the extracted support is finite.
-/

namespace TuranUniversality.StructuralThree.StructuralZeroMasterComponents

open StructuralPhysicalTypes DecodedMatchingExtraction RootedGraphSplit
  StructuralHorizontalEnergy StructuralTimeExtraction StructuralLocalCompiler
  StructuralPhysicalDefect StructuralCausalCylinder FiniteCausalCylinder
  ComputationalArrows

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
local notation "Masters" => vertices E (outer H) (masters terminal) S

structure Component (x : Data → ℝ) (a : Data) where
  first : Data
  last : Data
  cylinder : Cylinder HM VM (fun z => 0 < x z) first last
  first_initial : masterFlag terminal E H initial first = true
  last_terminal : masterFlag terminal E H terminal last = true
  contains : a ∈ ZeroCylinderGeometry.vertices cylinder
  embedded : Function.Injective cylinder.cell
  component : ∀ z, ZeroCylinderGeometry.Connected (H := HM) (V := VM) a z ↔
    z ∈ ZeroCylinderGeometry.vertices cylinder
  weight : ∀ t i, x ((cylinder.row t).vertex i) = (2:ℝ)^t.val*x first

omit [Fintype Roots] in
/-- A true initial flag excludes a genuine time-center incidence. -/
theorem initial_not_center {z : Data} (hz : z ∈ Masters)
    (hf : masterFlag terminal E H initial z = true) :
    z ∉ vertices E (outer H) (timeCenters terminal initial) S := by
  obtain ⟨s,hdecl⟩ := declared_of_master_mem terminal E H S hz
  rw [masterFlag_declared terminal E H initial hdecl] at hf
  intro hm
  obtain ⟨_,k,hk,hkd⟩ := (mem_vertices E (outer H) (timeCenters terminal initial) S z).mp hm
  have hks : k = master terminal s := Finset.singleton_inj.mp (hkd.symm.trans hdecl)
  exact initial_no_time_center terminal initial s hf (hks ▸ hk)

omit [Fintype Roots] in
theorem terminal_not_source {z : Data} (hz : z ∈ Masters)
    (hf : masterFlag terminal E H terminal z = true) :
    z ∉ vertices E (outer H) (nonterminalMasters terminal) S := by
  obtain ⟨s,hdecl⟩ := declared_of_master_mem terminal E H S hz
  rw [masterFlag_declared terminal E H terminal hdecl] at hf
  intro hm
  obtain ⟨_,k,hk,hkd⟩ := (mem_vertices E (outer H) (nonterminalMasters terminal) S z).mp hm
  have hks : k = master terminal s := Finset.singleton_inj.mp (hkd.symm.trans hdecl)
  exact terminal_no_output terminal s hf (hks ▸ hk)

/-- Every positive actual master belongs to a complete closed cylinder.
There is no assumed anchor, mass bound or already completed time path. -/
theorem component_of_positive (x : Data → ℝ) (hzero : D x = 0)
    (a : Data) (ha : a ∈ Masters) (hxa : 0 < x a) :
    Nonempty (Component terminal initial seed P E block H hH S hcover x a) := by
  classical
  have hHz := (StructuralZeroDefect.effective_zero terminal initial seed P E block H hL S hcover
    x hzero).1
  have hVz := (StructuralZeroDefect.effective_zero terminal initial seed P E block H hL S hcover
    x hzero).2.1
  have hHeq := fun z y h => StructuralZeroDefect.horizontal_weight_eq terminal initial seed P E block
    H hL S hcover x hzero (a := z) (b := y) h
  have hVeq := fun z y h => StructuralZeroDefect.vertical_weight_eq terminal initial seed P E block
    H hL S hcover x hzero (a := z) (b := y) h
  have hA := vertices_mono E (outer H) (nonterminalMasters terminal) (masters terminal) S
    (nonterminalMasters_subset terminal)
  have hB := vertices_mono E (outer H) (timeCenters terminal initial) (masters terminal) S
    (timeCenters_subset terminal initial)
  obtain ⟨c,hc,b,hb,hxc,hxb,hca,hab,hcB,hbA⟩ :=
    FiniteZeroGainPaths.boundaries VM hA hB x hVz a ha hxa
  have hci : masterFlag terminal E H initial c = true := by
    obtain ⟨s,hcs⟩ := declared_of_master_mem terminal E H S hc
    rw [masterFlag_declared terminal E H initial hcs]
    by_contra hn
    apply hcB
    exact (mem_vertices E (outer H) (timeCenters terminal initial) S c).mpr
      ⟨vertices_subset E (outer H) (masters terminal) S hc, master terminal s,
        (master_mem_timeCenters terminal initial s).mpr (Bool.eq_false_iff.mpr hn), hcs⟩
  have hbt : masterFlag terminal E H terminal b = true := by
    by_contra hn
    exact hbA (nonterminal_mem_of_flag terminal E H S hb (Bool.eq_false_iff.mpr hn))
  obtain ⟨path,_,hsteps,hreaches⟩ := FiniteZeroGainPaths.exists_path VM (hca.trans hab)
  have houtH : FiniteHorizontalCycles.Outgoing HM (fun z => 0 < x z) := by
    intro z hz hp
    exact PhaseZeroEnergy.left_partner_of_nonzero HM x hHz z hz (ne_of_gt hp)
  have hclosedH : FiniteHorizontalCycles.ForwardClosed HM (fun z => 0 < x z) := by
    intro z y hzy hp
    rwa [← hHeq _ _ hzy]
  let spine : Fin (path.length+1) → Data := fun t => path.getVert t.val
  have hmem (t : Fin (path.length+1)) : spine t ∈ Masters := by
    have ht := hreaches t.val
    rcases ht.cases_tail with h | ⟨d,_,h⟩
    · change path.getVert t.val ∈ Masters
      rw [h]
      exact hc
    · exact hB ((VM).right_mem _ h)
  have hpos (t : Fin (path.length+1)) : 0 < x (spine t) :=
    (FiniteZeroGainPaths.positive_iff VM x hVeq (hreaches t.val)).mp hxc
  let rows (t : Fin (path.length+1)) :=
    FiniteHorizontalCycles.cycle HM (fun z => 0 < x z) houtH hclosedH (spine t) (hmem t) (hpos t)
  have houtV : ∀ z ∈ Masters, 0 < x z → masterFlag terminal E H terminal z = false →
      ∃ y, (z,y) ∈ (VM).pairs := by
    intro z hz hp hf
    exact (VM).gain_left_partner_of_nonzero 2 x x hVz z
      (nonterminal_mem_of_flag terminal E H S hz hf) (ne_of_gt hp)
  have hpairs (t : Fin path.length) : (spine t.castSucc,spine t.succ) ∈ (VM).pairs := hsteps t
  let CY : Cylinder HM VM (fun z => 0 < x z) c b := by
    simpa only [spine,Fin.val_zero,Fin.val_last,SimpleGraph.Walk.getVert_zero,
      SimpleGraph.Walk.getVert_length] using
      of_rows (masterFlag terminal E H terminal)
        (actual_commutes terminal initial seed P E block H hH S hcover)
        (actual_flag_preservation terminal initial seed P E block H hH S hcover).1
        houtV (fun _ _ h => vertical_source_flag terminal initial seed P E block H hH S hcover h)
        spine rows hpairs
  have hfirst : ∀ i, (CY.row 0).vertex i ∉ vertices E (outer H) (timeCenters terminal initial) S := by
    intro i
    apply initial_not_center terminal initial E H S ((CY.row 0).mem i)
    exact (CY.first_row_label (masterFlag terminal E H initial)
      (actual_flag_preservation terminal initial seed P E block H hH S hcover).2 i).trans hci
  have hlast : ∀ i, (CY.row (Fin.last CY.height)).vertex i ∉
      vertices E (outer H) (nonterminalMasters terminal) S := by
    intro i
    apply terminal_not_source terminal E H S
      ((CY.row (Fin.last CY.height)).mem i)
    exact (CY.last_row_label (masterFlag terminal E H terminal)
      (actual_flag_preservation terminal initial seed P E block H hH S hcover).1 i).trans hbt
  have hcomponent := ZeroCylinderGeometry.component_iff CY hfirst hlast
  have hcaConn : ZeroCylinderGeometry.Connected (H := HM) (V := VM) c a :=
    Relation.ReflTransGen.mono (fun _ _ h => Or.inr (Or.inr (Or.inl h))) c a hca
  refine ⟨⟨c,b,CY,hci,hbt,(hcomponent a).mp hcaConn,
    CY.cell_injective (FiniteZeroGainPaths.noTimeReturn x hHeq hVeq),?_,
    ZeroCylinderGeometry.weight_eq CY x hHeq hVeq⟩⟩
  intro z
  constructor
  · intro haz
    exact (hcomponent z).mp (hcaConn.trans haz)
  · intro hz
    exact (ZeroCylinderGeometry.connected_symm hcaConn).trans ((hcomponent z).mpr hz)

end TuranUniversality.StructuralThree.StructuralZeroMasterComponents
