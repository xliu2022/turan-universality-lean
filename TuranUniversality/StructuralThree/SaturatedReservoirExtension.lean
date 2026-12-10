module

public import TuranUniversality.StructuralThree.IsolatedRelationExtension
public import TuranUniversality.StructuralThree.SaturatedIncidenceSemantics

/-!
# Keeping a physical core and adding isolated reservoir vertices

The extension retains every core incidence.  A new vertex belongs to its
prescribed physical type and to its own star component, so it adds only its
square to each relevant physical defect.  The resulting outer graph is an
actual saturated presentation, with no inner triples.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.SaturatedReservoirExtension

open Weighted
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

universe u v w t c e
variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]
  {Data : Type t} {Components : Type c} {Extra : Type e}
  [Fintype Data] [DecidableEq Data] [Fintype Components]
  [Fintype Extra] [DecidableEq Extra]
  {S : ScalarData Roots Kinds Modules}

theorem vertices_sum (kind : Data → Kinds) (extraKind : Extra → Kinds)
    (T : Finset Kinds) :
    verticesOfTypes (typePartition (Sum.elim kind extraKind)) T =
      (verticesOfTypes (typePartition kind) T).disjSum
        (verticesOfTypes (typePartition extraKind) T) := by
  ext a
  cases a <;> simp

theorem mass_sum (kind : Data → Kinds) (extraKind : Extra → Kinds)
    (x : Data → ℝ) (y : Extra → ℝ) :
    (typePartition (Sum.elim kind extraKind)).mass (Sum.elim x y) =
      fun A => (typePartition kind).mass x A + (typePartition extraKind).mass y A := by
  funext A
  simp [TypePartition.mass, typePartition, Finset.sum_filter, Fintype.sum_sum_type]

def matchingDomains {V : Type*} [DecidableEq V]
    {X Y X' Y' : Finset V} (D : PartialMatching X Y) (hX : X = X') (hY : Y = Y') :
    PartialMatching X' Y' where
  pairs := D.pairs
  left_mem p hp := hX ▸ D.left_mem p hp
  right_mem p hp := hY ▸ D.right_mem p hp
  left_injective := D.left_injective
  right_injective := D.right_injective

theorem matchingDomains_defect {V : Type*} [DecidableEq V]
    {X Y X' Y' : Finset V} (D : PartialMatching X Y) (hX : X = X') (hY : Y = Y')
    (x : V → ℝ) : (matchingDomains D hX hY).defect x x = D.defect x x := by
  subst X'
  subst Y'
  rfl

def partitionDomain {V K : Type*} [DecidableEq V] [Fintype K]
    {X X' : Finset V} (P : TypePartition X K) (hX : X = X') : TypePartition X' K where
  block := P.block
  disjoint := P.disjoint
  cover := P.cover.trans hX

def starDomains {V K : Type*} [DecidableEq V] [Fintype K]
    {X Y X' Y' : Finset V} (T : StarForest X Y K) (hX : X = X') (hY : Y = Y') :
    StarForest X' Y' K where
  disjoint := by simpa only [← hX, ← hY] using T.disjoint
  centers := partitionDomain T.centers hX
  leaves := partitionDomain T.leaves hY
  center_card := T.center_card
  centerless_leaf_card := T.centerless_leaf_card

def relation (kind : Data → Kinds) (extraKind : Extra → Kinds)
    (M : ModuleData Kinds) (R : ModuleRelation M (typePartition kind) Components) :
    ModuleRelation M (typePartition (Sum.elim kind extraKind)) (Components ⊕ Extra) :=
  match R with
  | .matching D => .matching (matchingDomains
      (IsolatedRelationExtension.matching D
        (M.leftVertices (typePartition extraKind)) (M.rightVertices (typePartition extraKind)))
      (vertices_sum kind extraKind M.leftTypes).symm
      (vertices_sum kind extraKind M.rightTypes).symm)
  | .time T => .time (starDomains
      (IsolatedRelationExtension.stars T
        (M.leftVertices (typePartition extraKind)) (M.rightVertices (typePartition extraKind))
        (M.disjoint_left_right (typePartition extraKind)))
      (vertices_sum kind extraKind M.leftTypes).symm
      (vertices_sum kind extraKind M.rightTypes).symm)

theorem relation_defect (kind : Data → Kinds) (extraKind : Extra → Kinds)
    (M : ModuleData Kinds) (R : ModuleRelation M (typePartition kind) Components)
    (x : Data → ℝ) (y : Extra → ℝ) :
    (relation kind extraKind M R).defect (Sum.elim x y) = R.defect x +
      (∑ a ∈ M.leftVertices (typePartition extraKind), (y a)^2) +
      ∑ a ∈ M.rightVertices (typePartition extraKind), (y a)^2 := by
  cases R with
  | matching D =>
    simp only [relation, ModuleRelation.defect, matchingDomains_defect]
    exact IsolatedRelationExtension.matching_defect D _ _ x y
  | time T =>
    exact IsolatedRelationExtension.stars_defect T _ _
      (M.disjoint_left_right (typePartition extraKind)) x y

theorem relation_incidence (kind : Data → Kinds) (extraKind : Extra → Kinds)
    (M : ModuleData Kinds) (R : ModuleRelation M (typePartition kind) Components)
    (a b : Data ⊕ Extra) :
    (a,b) ∈ (relation kind extraKind M R).incidence ↔
      ∃ x y : Data, a = .inl x ∧ b = .inl y ∧ (x,y) ∈ R.incidence := by
  cases R with
  | matching D =>
    exact IsolatedRelationExtension.matching_pair_iff D
      (M.leftVertices (typePartition extraKind)) (M.rightVertices (typePartition extraKind)) a b
  | time T =>
    exact IsolatedRelationExtension.stars_recorded_iff T _ _
      (M.disjoint_left_right (typePartition extraKind)) a b

theorem relation_coLeaves_inl (kind : Data → Kinds) (extraKind : Extra → Kinds)
    (M : ModuleData Kinds) (R : ModuleRelation M (typePartition kind) Components)
    (a b : Data) (h : R.coLeaves a b) :
    (relation kind extraKind M R).coLeaves (.inl a) (.inl b) := by
  cases R with
  | matching D => exact h.elim
  | time T =>
    obtain ⟨k, ha, hb⟩ := h
    exact ⟨Sum.inl k, Finset.mem_map.mpr ⟨a, ha, rfl⟩,
      Finset.mem_map.mpr ⟨b, hb, rfl⟩⟩

def presentation (P : SaturatedPresentation S Data Components) (extraKind : Extra → Kinds) :
    SaturatedPresentation S (Data ⊕ Extra) (Components ⊕ Extra) where
  kind := Sum.elim P.kind extraKind
  relation e := relation P.kind extraKind (S.modules e) (P.relation e)
  inner := ⟨∅, by simp⟩

omit [Fintype Modules] [DecidableEq Modules] in
@[simp] theorem kind_inl (P : SaturatedPresentation S Data Components)
    (extraKind : Extra → Kinds) (a : Data) :
    (presentation P extraKind).kind (.inl a) = P.kind a := rfl

omit [Fintype Modules] [DecidableEq Modules] in
@[simp] theorem kind_inr (P : SaturatedPresentation S Data Components)
    (extraKind : Extra → Kinds) (a : Extra) :
    (presentation P extraKind).kind (.inr a) = extraKind a := rfl

omit [Fintype Modules] [DecidableEq Modules] in
theorem incidence_iff (P : SaturatedPresentation S Data Components)
    (extraKind : Extra → Kinds) (e : Modules) (a b : Data ⊕ Extra) :
    (a,b) ∈ ((presentation P extraKind).relation e).incidence ↔
      ∃ x y : Data, a = .inl x ∧ b = .inl y ∧ (x,y) ∈ (P.relation e).incidence :=
  relation_incidence P.kind extraKind (S.modules e) (P.relation e) a b

omit [Fintype Modules] [DecidableEq Modules] in
theorem coLeaves_inl (P : SaturatedPresentation S Data Components)
    (extraKind : Extra → Kinds) (e : Modules) (a b : Data)
    (h : (P.relation e).coLeaves a b) :
    ((presentation P extraKind).relation e).coLeaves (.inl a) (.inl b) :=
  relation_coLeaves_inl P.kind extraKind (S.modules e) (P.relation e) a b h

noncomputable def extraDefect (extraKind : Extra → Kinds)
    (z : Roots → ℝ) (y : Extra → ℝ) : ℝ :=
  (∑ e, S.moduleWeight z e *
    ((∑ a ∈ (S.modules e).leftVertices (typePartition extraKind), (y a)^2) +
      ∑ a ∈ (S.modules e).rightVertices (typePartition extraKind), (y a)^2))/2

theorem weightedDefect (P : SaturatedPresentation S Data Components)
    (extraKind : Extra → Kinds) (z : Roots → ℝ) (x : Data → ℝ) (y : Extra → ℝ) :
    (presentation P extraKind).weightedDefect z (Sum.elim x y) =
      P.weightedDefect z x + extraDefect (S := S) extraKind z y := by
  simp only [SaturatedPresentation.weightedDefect, presentation, relation_defect,
    extraDefect, mul_add, Finset.sum_add_distrib]
  ring

theorem edgePolynomial (P : SaturatedPresentation S Data Components)
    (extraKind : Extra → Kinds) (z : Roots → ℝ) (x : Data → ℝ) (y : Extra → ℝ) :
    (presentation P extraKind).graph.edgePolynomial (Sum.elim z (Sum.elim x y)) =
      S.phi z (fun A => (typePartition P.kind).mass x A +
        (typePartition extraKind).mass y A) -
      P.weightedDefect z x - extraDefect (S := S) extraKind z y := by
  rw [SaturatedPresentation.graph, SaturatedPresentation.edgePolynomial, weightedDefect]
  change S.phi z ((typePartition (Sum.elim P.kind extraKind)).mass (Sum.elim x y)) -
    (P.weightedDefect z x + _) + _ = _
  rw [mass_sum]
  simp [presentation, RGraph.edgePolynomial]
  ring

omit [Fintype Modules] [DecidableEq Modules] in
theorem isOuter (P : SaturatedPresentation S Data Components) (extraKind : Extra → Kinds) :
    RootShadow.IsOuter (presentation P extraKind).graph := by
  rw [ActualRootedLinks.isOuter_iff_dataTriples_empty, SaturatedPresentation.graph,
    ActualRootedLinks.ofRGraph_toRGraph]
  simp [SaturatedPresentation.model, TypedModel.model, TypedModel.links,
    Weighted.LinkData.model_dataTriples, presentation]

end TuranUniversality.StructuralThree.SaturatedReservoirExtension
