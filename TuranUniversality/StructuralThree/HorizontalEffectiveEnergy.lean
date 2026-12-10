module

public import TuranUniversality.StructuralThree.EffectiveEnergy
public import TuranUniversality.StructuralThree.MatchingComposition
public import TuranUniversality.StructuralThree.PhaseAttachment

@[expose] public section

/-! # Actual horizontal contraction and assembly of effective energies

The horizontal relation is the actual composition of its two unit-copy
matchings. Both present-arrow errors and absent-incidence squares are
included in its defect. Effective networks retain separately tagged edge
identifiers when assembled; repeated grounded vertices are charged once.
The horizontal and attachment comparisons are proved from actual physical
matchings. The vertical comparison remains an explicit hypothesis of the
last assembly theorem.
-/

open scoped BigOperators

namespace TuranUniversality.StructuralThree.EffectiveEnergy

set_option backward.isDefEq.respectTransparency false

universe u v w
variable {V : Type u} {E : Type v} {F : Type w}
  [DecidableEq V] [DecidableEq E] [DecidableEq F]

/-- Unite actual effective networks without identifying edge incidences. -/
def Network.append (N : Network V E) (M : Network V F) : Network V (E ⊕ F) where
  edges := N.edges.disjSum M.edges
  source := Sum.elim N.source M.source
  target := Sum.elim N.target M.target
  doubling := Sum.elim N.doubling M.doubling
  grounded := N.grounded ∪ M.grounded

theorem Network.append_energy (N : Network V E) (M : Network V F) (x : V → ℝ) :
    (N.append M).energy x = N.energy x + M.energy x -
      ∑ a ∈ N.grounded ∩ M.grounded, (x a) ^ 2 := by
  have hu := Finset.sum_union_inter (s₁ := N.grounded) (s₂ := M.grounded)
    (f := fun a => (x a) ^ 2)
  simp only [Network.energy, Network.append, Network.residual, Network.gain,
    Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr]
  rw [eq_sub_of_add_eq hu]
  abel

theorem Network.append_energy_le (N : Network V E) (M : Network V F) (x : V → ℝ) :
    (N.append M).energy x ≤ N.energy x + M.energy x := by
  rw [N.append_energy M x]
  exact sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem Network.append_step_left (N : Network V E) (M : Network V F) {a b : V}
    (h : N.Step a b) : (N.append M).Step a b := by
  obtain ⟨e, he, hdir⟩ := h
  exact ⟨Sum.inl e, Finset.inl_mem_disjSum.mpr he, hdir⟩

theorem Network.append_step_right (N : Network V E) (M : Network V F) {a b : V}
    (h : M.Step a b) : (N.append M).Step a b := by
  obtain ⟨e, he, hdir⟩ := h
  exact ⟨Sum.inr e, Finset.inr_mem_disjSum.mpr he, hdir⟩

theorem Network.append_reachable_left (N : Network V E) (M : Network V F) {a b : V}
    (h : N.Reachable a b) : (N.append M).Reachable a b :=
  Relation.ReflTransGen.mono (fun _ _ h => N.append_step_left M h) a b h

theorem Network.append_reachable_right (N : Network V E) (M : Network V F) {a b : V}
    (h : M.Reachable a b) : (N.append M).Reachable a b :=
  Relation.ReflTransGen.mono (fun _ _ h => N.append_step_right M h) a b h

end TuranUniversality.StructuralThree.EffectiveEnergy

namespace TuranUniversality.StructuralThree.HorizontalEffectiveEnergy

open Weighted EffectiveEnergy

universe u v w
variable {Master : Type u} {Port : Type v} [DecidableEq Master] [DecidableEq Port]

/-- A matching's ordinary effective energy uses its actual pair set and
the union of its actual missing source and target incidence sets. -/
def unitNetwork {U W : Finset Master} (P : PartialMatching U W) :
    Network Master (Master × Master) where
  edges := P.pairs
  source := Prod.fst
  target := Prod.snd
  doubling := fun _ => false
  grounded := (U \ P.leftMatched) ∪ (W \ P.rightMatched)

theorem unitNetwork_energy_le {U W : Finset Master} (P : PartialMatching U W)
    (x : Master → ℝ) : (unitNetwork P).energy x ≤ P.defect x x := by
  have hu := Finset.sum_union_inter (s₁ := U \ P.leftMatched) (s₂ := W \ P.rightMatched)
    (f := fun a => (x a) ^ 2)
  have hi : 0 ≤ ∑ a ∈ (U \ P.leftMatched) ∩ (W \ P.rightMatched), (x a) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [Network.energy, Network.residual, Network.gain, unitNetwork,
    Bool.false_eq_true, ↓reduceIte, one_mul, PartialMatching.defect]
  linarith

theorem unitNetwork_forward {U W : Finset Master} (P : PartialMatching U W)
    {a b : Master} (h : (a, b) ∈ P.pairs) : (unitNetwork P).Step a b :=
  (unitNetwork P).forward_step h

theorem unitNetwork_reverse {U W : Finset Master} (P : PartialMatching U W)
    {a b : Master} (h : (a, b) ∈ P.pairs) : (unitNetwork P).Step b a :=
  (unitNetwork P).reverse_unit_step h rfl

theorem missing_left_grounded {U W : Finset Master} (P : PartialMatching U W)
    {a : Master} (ha : a ∈ U) (hmissing : ¬ ∃ b, (a, b) ∈ P.pairs) :
    a ∈ (unitNetwork P).grounded := by
  apply Finset.mem_union_left
  refine Finset.mem_sdiff.mpr ⟨ha, ?_⟩
  intro hmatched
  obtain ⟨p, hp, hpa⟩ := Finset.mem_image.mp hmatched
  exact hmissing ⟨p.2, by simpa only [← hpa] using hp⟩

theorem missing_right_grounded {U W : Finset Master} (P : PartialMatching U W)
    {a : Master} (ha : a ∈ W) (hmissing : ¬ ∃ b, (b, a) ∈ P.pairs) :
    a ∈ (unitNetwork P).grounded := by
  apply Finset.mem_union_right
  refine Finset.mem_sdiff.mpr ⟨ha, ?_⟩
  intro hmatched
  obtain ⟨p, hp, hpa⟩ := Finset.mem_image.mp hmatched
  exact hmissing ⟨p.1, by simpa only [← hpa] using hp⟩

/-- Actual Jc--Rc composition through the intermediate copied port. -/
def horizontalMatching {U W : Finset Master} {B : Finset Port}
    (Jc : PartialMatching U B) (Rc : PartialMatching B W) : PartialMatching U W :=
  Jc.compose Rc.reverse

theorem horizontal_mem {U W : Finset Master} {B : Finset Port}
    (Jc : PartialMatching U B) (Rc : PartialMatching B W) (a b : Master) :
    (a, b) ∈ (horizontalMatching Jc Rc).pairs ↔
      ∃ h, (a, h) ∈ Jc.pairs ∧ (h, b) ∈ Rc.pairs := by
  simp [horizontalMatching]

/-- This is the complete horizontal comparison, including both missing
incidence sums, valid for arbitrary real masses. -/
theorem horizontal_defect_le {U W : Finset Master} {B : Finset Port}
    (Jc : PartialMatching U B) (Rc : PartialMatching B W)
    (x : Master → ℝ) (y : Port → ℝ) :
    (horizontalMatching Jc Rc).defect x x ≤ 2 * (Jc.defect x y + Rc.defect y x) := by
  simpa only [horizontalMatching, Rc.reverse_defect] using Jc.compose_defect_le Rc.reverse x y x

def horizontalNetwork {U W : Finset Master} {B : Finset Port}
    (Jc : PartialMatching U B) (Rc : PartialMatching B W) :
    Network Master (Master × Master) := unitNetwork (horizontalMatching Jc Rc)

theorem horizontal_network_energy_le {U W : Finset Master} {B : Finset Port}
    (Jc : PartialMatching U B) (Rc : PartialMatching B W)
    (x : Master → ℝ) (y : Port → ℝ) :
    (horizontalNetwork Jc Rc).energy x ≤ 2 * (Jc.defect x y + Rc.defect y x) :=
  (unitNetwork_energy_le (horizontalMatching Jc Rc) x).trans (horizontal_defect_le Jc Rc x y)

def attachmentNetwork (A : PhaseRelations.System Master) : Network Master (Master × Master) :=
  unitNetwork (PhaseAttachment.attachment A)

theorem attachment_network_energy_le (A : PhaseRelations.System Master) (x : Master → ℝ) :
    (attachmentNetwork A).energy x ≤ 2 * (A.J.defect x x + A.F.defect x x) :=
  (unitNetwork_energy_le (PhaseAttachment.attachment A) x).trans (PhaseAttachment.defect_le A x)

/-- Horizontal and attachment parts are supplied by their actual
matchings. Only the still-separate vertical comparison appears as a
hypothesis. The shared Jc defect is counted with coefficient at most 8. -/
theorem assembled_energy_le_eight {U W : Finset Master} {B : Finset Port}
    {VerticalEdges : Type w} [DecidableEq VerticalEdges]
    (Jc : PartialMatching U B) (Rc : PartialMatching B W)
    (A : PhaseRelations.System Master) (T : Network Master VerticalEdges)
    (x : Master → ℝ) (y : Port → ℝ) (Kc time : ℝ)
    (hKc : 0 ≤ Kc) (htime : 0 ≤ time)
    (hvertical : T.energy x ≤ 6 * (Jc.defect x y + Kc + time)) :
    (((horizontalNetwork Jc Rc).append T).append (attachmentNetwork A)).energy x ≤
      8 * (Jc.defect x y + Rc.defect y x + Kc + time +
        A.J.defect x x + A.F.defect x x + A.G.defect x x) := by
  have hsum := ((horizontalNetwork Jc Rc).append T).append_energy_le (attachmentNetwork A) x
  have hHT := (horizontalNetwork Jc Rc).append_energy_le T x
  have hH := horizontal_network_energy_le Jc Rc x y
  have hA := attachment_network_energy_le A x
  nlinarith [Jc.defect_nonneg x y, Rc.defect_nonneg y x,
    A.J.defect_nonneg x x, A.F.defect_nonneg x x, A.G.defect_nonneg x x]

end TuranUniversality.StructuralThree.HorizontalEffectiveEnergy
