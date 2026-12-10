module

public import TuranUniversality.StructuralThree.RootedFunctionalPullback
public import TuranUniversality.StructuralThree.GuardedFiberWeights
public import TuranUniversality.StructuralThree.RootedGraphSplit
public import TuranUniversality.Uniformity.MassOptimization

/-!
# Substituting a real finite inner graph at one payload vertex

The old payload vertex is retained with weight zero, and a disjoint copy
of the entire inner graph is added.  Every new inner vertex copies the old
payload's outer row.  Its actual inner edges are retained, so the union is
one finite simple three-graph with the exact decorated score.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.PayloadSubstitution

open Density Weighted
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

universe u v w t
variable {Roots : Type u} {Data : Type v} {Inner : Type w} {Source : Type t}
  [Fintype Roots] [DecidableEq Roots] [Fintype Data] [DecidableEq Data]
  [Fintype Inner] [DecidableEq Inner] [DecidableEq Source]

def collapse (o : Data) : Data ⊕ Inner → Data := Sum.elim id (fun _ => o)

def outer (G : RGraph (Roots ⊕ Data) 3) (o : Data) :
    RGraph (Roots ⊕ (Data ⊕ Inner)) 3 := RootedFunctionalPullback.graph G (collapse o)

def embedInner (i : Inner) : Roots ⊕ (Data ⊕ Inner) := Sum.inr (Sum.inr i)

omit [Fintype Roots] [DecidableEq Roots] [Fintype Data] [DecidableEq Data]
  [Fintype Inner] [DecidableEq Inner] in
theorem embedInner_injective : Function.Injective (embedInner (Roots := Roots) (Data := Data)
    (Inner := Inner)) := fun _ _ h => Sum.inr.inj (Sum.inr.inj h)

def inner (J : RGraph Inner 3) : RGraph (Roots ⊕ (Data ⊕ Inner)) 3 where
  edges := J.edges.image (fun e => e.image embedInner)
  uniform e he := by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.card_image_of_injective _ embedInner_injective]
    exact J.uniform d hd

def graph (G : RGraph (Roots ⊕ Data) 3) (o : Data) (J : RGraph Inner 3) :
    RGraph (Roots ⊕ (Data ⊕ Inner)) 3 := ProtectedPayloadGraph.union (outer G o) (inner J)

noncomputable def weights (o : Data) (z : Roots → ℝ) (x : Data → ℝ) (t : Inner → ℝ) :
    Roots ⊕ (Data ⊕ Inner) → ℝ :=
  Sum.elim z (Sum.elim (fun a => if a = o then 0 else x a) (fun i => x o * t i))

omit [DecidableEq Inner] in
theorem pushforward_weights (o : Data) (z : Roots → ℝ) (x : Data → ℝ) (t : Inner → ℝ)
    (ht : ∑ i, t i = 1) :
    pushforwardWeight (Sum.map id (collapse o)) (weights o z x t) = Sum.elim z x := by
  funext a
  cases a with
  | inl r =>
    rw [GuardedFiberWeights.fiber_sum_ite, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [collapse, weights]
  | inr a =>
    rw [GuardedFiberWeights.fiber_sum_ite, Fintype.sum_sum_type, Fintype.sum_sum_type]
    by_cases ha : a = o
    · subst a
      simp [collapse, weights, ← Finset.mul_sum, ht]
    · simp [collapse, weights, ha, Ne.symm ha]

omit [DecidableEq Inner] in
theorem probability (o : Data) (z : Roots → ℝ) (x : Data → ℝ) (t : Inner → ℝ)
    (hx : ProbabilityWeights (Sum.elim z x)) (ht : ProbabilityWeights t) :
    ProbabilityWeights (weights o z x t) := by
  constructor
  · intro a
    cases a with
    | inl r => exact hx.1 (Sum.inl r)
    | inr a =>
      cases a with
      | inl d =>
        change 0 ≤ if d = o then 0 else x d
        split_ifs
        · exact le_rfl
        · exact hx.1 (Sum.inr d)
      | inr i => exact mul_nonneg (hx.1 (Sum.inr o)) (ht.1 i)
  · rw [← sum_pushforwardWeight (Sum.map id (collapse o)), pushforward_weights o z x t ht.2]
    exact hx.2

theorem outer_score (G : RGraph (Roots ⊕ Data) 3) (o : Data)
    (z : Roots → ℝ) (x : Data → ℝ) (t : Inner → ℝ) (ht : ∑ i, t i = 1) :
    (outer G o).edgePolynomial (weights o z x t) = G.edgePolynomial (Sum.elim z x) := by
  rw [outer, RootedFunctionalPullback.edgePolynomial, pushforward_weights o z x t ht]

omit [Fintype Roots] [Fintype Data] [Fintype Inner] in
theorem inner_score (J : RGraph Inner 3) (o : Data)
    (z : Roots → ℝ) (x : Data → ℝ) (t : Inner → ℝ) :
    (inner J).edgePolynomial (weights o z x t) = (x o)^3 * J.edgePolynomial t := by
  have hi : Function.Injective (fun e : Finset Inner =>
      e.image (embedInner (Roots := Roots) (Data := Data))) :=
    Finset.image_injective embedInner_injective
  change (∑ e ∈ J.edges.image (fun e => e.image embedInner), ∏ a ∈ e, weights o z x t a) = _
  rw [Finset.sum_image (fun _ _ _ _ h => hi h)]
  calc
    _ = J.edgePolynomial (fun i => x o * t i) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.prod_image (fun _ _ _ _ h => embedInner_injective h)]
      rfl
    _ = _ := J.edgePolynomial_scale _ _

theorem outer_isOuter (G : RGraph (Roots ⊕ Data) 3) (o : Data)
    (hG : RootShadow.IsOuter G) : RootShadow.IsOuter (outer (Inner := Inner) G o) :=
  RootedFunctionalPullback.isOuter G (collapse o) hG

omit [Fintype Roots] [Fintype Data] [Fintype Inner] in
theorem inner_dataOnly (J : RGraph Inner 3) :
    RootedPositivePatterns.DataOnly (inner (Roots := Roots) (Data := Data) J) := by
  intro e he
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp he
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro r hr
  have h := Finset.mem_toLeft.mp hr
  simp [embedInner] at h

omit [Fintype Roots] [Fintype Data] [Fintype Inner] in
theorem inner_vertex (J : RGraph Inner 3) (a : Roots ⊕ (Data ⊕ Inner))
    (h : EndpointPatternLegality.HasInnerEdge (inner J) a) :
    ∃ i : Inner, a = embedInner i := by
  obtain ⟨e, he, ha⟩ := h
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
  exact ⟨i, hi.symm⟩

omit [Fintype Roots] [Fintype Data] [Fintype Inner] in
theorem inner_data_vertex (J : RGraph Inner 3) (a : Data ⊕ Inner)
    (h : EndpointPatternLegality.HasInnerEdge (inner (Roots := Roots) J) (.inr a)) :
    ∃ i : Inner, a = .inr i := by
  obtain ⟨i, hi⟩ := inner_vertex J (.inr a) h
  exact ⟨i, Sum.inr.inj hi⟩

theorem disjoint (G : RGraph (Roots ⊕ Data) 3) (o : Data) (J : RGraph Inner 3)
    (hG : RootShadow.IsOuter G) : Disjoint (outer G o).edges (inner J).edges := by
  apply Finset.disjoint_left.mpr
  intro e ho hi
  obtain ⟨r, hr⟩ := outer_isOuter G o hG e ho
  obtain ⟨i, he⟩ := inner_vertex J (.inl r) ⟨e, hi, hr⟩
  cases he

/-- Exact polynomial of one actual finite graph after inner substitution. -/
theorem edgePolynomial (G : RGraph (Roots ⊕ Data) 3) (o : Data) (J : RGraph Inner 3)
    (hG : RootShadow.IsOuter G) (z : Roots → ℝ) (x : Data → ℝ) (t : Inner → ℝ)
    (ht : ∑ i, t i = 1) :
    (graph G o J).edgePolynomial (weights o z x t) =
      G.edgePolynomial (Sum.elim z x) + J.edgePolynomial t * (x o)^3 := by
  rw [graph, ProtectedPayloadGraph.edgePolynomial_union _ _ (disjoint G o J hG),
    outer_score G o z x t ht, inner_score]
  ring

def retract (i : Inner) : Roots ⊕ (Data ⊕ Inner) → Inner :=
  Sum.elim (fun _ => i) (Sum.elim (fun _ => i) id)

omit [Fintype Roots] [Fintype Data] [Fintype Inner] in
theorem inner_retraction (J : RGraph Inner 3) (i : Inner) :
    (inner (Roots := Roots) (Data := Data) J).IsHom J (retract i) := by
  intro e he
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
  simpa [Finset.image_image, Function.comp_def, embedInner, retract] using hd

omit [Fintype Roots] [Fintype Data] [Fintype Inner] in
theorem inner_homFree (P : RGraph Source 3) (J : RGraph Inner 3) (i : Inner)
    (hJ : P.HomFree J) : P.HomFree (inner (Roots := Roots) (Data := Data) J) := by
  rintro ⟨f, hf⟩
  exact hJ ⟨retract i ∘ f, (inner_retraction J i).comp hf⟩

theorem outer_part (G : RGraph (Roots ⊕ Data) 3) (o : Data) (J : RGraph Inner 3)
    (hG : RootShadow.IsOuter G) : RootedGraphSplit.outer (graph G o J) = outer G o :=
  RootedGraphSplit.outer_union _ _ (outer_isOuter G o hG) (inner_dataOnly J)

theorem inner_part (G : RGraph (Roots ⊕ Data) 3) (o : Data) (J : RGraph Inner 3)
    (hG : RootShadow.IsOuter G) : RootedGraphSplit.inner (graph G o J) = inner J :=
  RootedGraphSplit.inner_union _ _ (outer_isOuter G o hG) (inner_dataOnly J)

end TuranUniversality.StructuralThree.PayloadSubstitution
