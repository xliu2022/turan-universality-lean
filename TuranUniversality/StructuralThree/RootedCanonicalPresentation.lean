module

public import TuranUniversality.StructuralThree.RootedCanonicalClass

@[expose] public section

/-! # Exact collapsed-union presentations of the canonical class

A root label may be assigned to many ordinary vertices. Those vertices form
one independent root class. Every vertex without a root label is retained
separately in the data carrier. The collapsed graph has exactly the projected
ordinary edges, with no completion or choice of a larger target.
-/

namespace TuranUniversality.StructuralThree.RootedCanonicalPresentation

open RootedCanonicalClass

universe u v w
variable {Roots : Type u} {V : Type v} {W : Type w}
  [Fintype Roots] [DecidableEq Roots] [DecidableEq V] [DecidableEq W]

/-- Regard every named root of an actual rooted graph as an assigned
ordinary vertex; data vertices remain precisely the right summand. -/
def fullRooting : Rooting Roots (Roots ⊕ V) :=
  ⟨fun a => some (Sum.inl a), by
    intro a b x ha hb
    exact Sum.inl.inj (Option.some.inj (ha.trans hb.symm))⟩

@[simp] theorem fullRooting_left_mem (a : Roots) :
    Sum.inl a ∈ (fullRooting (Roots := Roots) (V := V)).range :=
  (Rooting.mem_range _ _).mpr ⟨a, rfl⟩

@[simp] theorem fullRooting_right_notMem (x : V) :
    Sum.inr x ∉ (fullRooting (Roots := Roots) (V := V)).range := by
  intro h
  obtain ⟨a, ha⟩ := (Rooting.mem_range _ _).mp h
  cases ha

/-- There is no artificial ordinary data copy of an assigned root. -/
def fullDataEquiv : PartialRootedPresentations.Data (fullRooting (Roots := Roots) (V := V)) ≃ V where
  toFun x := match h : x.val with
    | .inl a => False.elim (x.property (h ▸ fullRooting_left_mem a))
    | .inr v => v
  invFun v := ⟨Sum.inr v, fullRooting_right_notMem v⟩
  left_inv x := by
    cases h : x.val with
    | inl a => exact False.elim (x.property (h ▸ fullRooting_left_mem a))
    | inr v =>
      have hx : x = ⟨Sum.inr v, fullRooting_right_notMem v⟩ := Subtype.ext h
      subst x
      rfl
  right_inv v := rfl

theorem full_decode_encode (x : Roots ⊕ V) :
    Sum.map id (fullDataEquiv (Roots := Roots) (V := V))
      (PartialRootedPresentations.encode fullRooting x) = x := by
  cases x with
  | inl a =>
    rw [PartialRootedPresentations.encode_root fullRooting a (Sum.inl a) rfl]
    rfl
  | inr v =>
    let d : PartialRootedPresentations.Data (fullRooting (Roots := Roots) (V := V)) :=
      ⟨Sum.inr v, fullRooting_right_notMem v⟩
    rw [show PartialRootedPresentations.encode fullRooting (Sum.inr v) = Sum.inr d from
      PartialRootedPresentations.encode_data fullRooting d]
    rfl

theorem full_graph_hom (H : RGraph (Roots ⊕ V) 3) :
    (PartialRootedPresentations.graph H fullRooting).IsHom H
      (Sum.map id (fullDataEquiv (Roots := Roots) (V := V))) := by
  intro e he
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
  simpa [Finset.image_image, Function.comp_def, full_decode_encode] using hd

theorem full_graph_free (F : Finset (RootedGraphPatterns.Packed Roots))
    (H : RGraph (Roots ⊕ V) 3) (hH : RootedGraphPatterns.Free F H) :
    RootedGraphPatterns.Free F (PartialRootedPresentations.graph H fullRooting) :=
  RootedGraphPatterns.free_of_hom F _ H fullDataEquiv (full_graph_hom H) hH

/-- Forgetting root names in an actual rooted-free graph gives a genuine
member of the partial-rooted ordinary base class. -/
theorem rooted_free_admits [Fintype V]
    (F : Finset (RootedGraphPatterns.Packed Roots)) (H : RGraph (Roots ⊕ V) 3)
    (hH : RootedGraphPatterns.Free F H) : PartialRootedPresentations.Admits F H := by
  apply (PartialRootedPresentations.admits_iff F H).mpr
  exact ⟨fullRooting, full_graph_free F H hH⟩

theorem canonical_of_rooted_free [Fintype V]
    (F : Finset (RootedGraphPatterns.Packed Roots)) (H : RGraph (Roots ⊕ V) 3)
    (hH : RootedGraphPatterns.Free F H) : Canonical F H :=
  Canonical.of_admits (rooted_free_admits F H hH)

/-- A root partition retains each unlabelled source vertex separately. -/
abbrev Data (θ : V → Option Roots) := {x : V // θ x = none}

/-- Collapse each root class to its named root, without identifying data. -/
def collapse (θ : V → Option Roots) (x : V) : Roots ⊕ Data θ :=
  match h : θ x with
  | some a => Sum.inl a
  | none => Sum.inr ⟨x, h⟩

omit [Fintype Roots] [DecidableEq Roots] [DecidableEq V] in
@[simp] theorem collapse_data (θ : V → Option Roots) (x : Data θ) :
    collapse θ x.val = Sum.inr x := by
  unfold collapse
  split
  next a ha => cases ha.symm.trans x.property
  next h => rfl

omit [Fintype Roots] [DecidableEq Roots] [DecidableEq V] in
@[simp] theorem collapse_root (θ : V → Option Roots) (x : V) (a : Roots)
    (hx : θ x = some a) : collapse θ x = Sum.inl a := by
  unfold collapse
  split
  next b hb => exact congrArg Sum.inl (Option.some.inj (hb.symm.trans hx))
  next hb => cases hb.symm.trans hx

omit [Fintype Roots] [DecidableEq Roots] [DecidableEq V] in
@[simp] theorem collapse_eq_root_iff (θ : V → Option Roots) (x : V) (a : Roots) :
    collapse θ x = Sum.inl a ↔ θ x = some a := by
  cases h : θ x with
  | none =>
    rw [show collapse θ x = Sum.inr (⟨x, h⟩ : Data θ) from collapse_data θ ⟨x, h⟩]
    simp
  | some b => rw [collapse_root θ x b h]; simp

omit [Fintype Roots] [DecidableEq Roots] [DecidableEq V] in
@[simp] theorem collapse_eq_data_iff (θ : V → Option Roots) (x : V) (d : Data θ) :
    collapse θ x = Sum.inr d ↔ x = d.val := by
  constructor
  · intro heq
    cases hx : θ x with
    | none =>
      rw [show collapse θ x = Sum.inr (⟨x, hx⟩ : Data θ) from collapse_data θ ⟨x, hx⟩] at heq
      exact congrArg Subtype.val (Sum.inr.inj heq)
    | some a =>
      rw [collapse_root θ x a hx] at heq
      cases heq
  · rintro rfl
    exact collapse_data θ d

theorem fullRooting_label_collapse (θ : V → Option Roots) (x : V) :
    PartialRootedPresentations.rootLabel fullRooting (collapse θ x) = θ x := by
  cases hx : θ x with
  | none =>
    rw [show collapse θ x = Sum.inr (⟨x, hx⟩ : Data θ) from collapse_data θ ⟨x, hx⟩]
    exact (PartialRootedPresentations.rootLabel_none_iff _ _).mpr
      (fullRooting_right_notMem _)
  | some a =>
    rw [collapse_root θ x a hx]
    exact (PartialRootedPresentations.rootLabel_some_iff _ _ _).mpr rfl

/-- Only projected triples are kept. The presentation's homomorphism
condition below states that every original edge remains a triple. -/
def graph (G : RGraph V 3) (θ : V → Option Roots) : RGraph (Roots ⊕ Data θ) 3 where
  edges := (G.edges.image (fun e => e.image (collapse θ))).filter (fun e => e.card = 3)
  uniform _ he := (Finset.mem_filter.mp he).2

omit [Fintype Roots] in
@[simp] theorem mem_graph (G : RGraph V 3) (θ : V → Option Roots)
    (e : Finset (Roots ⊕ Data θ)) :
    e ∈ (graph G θ).edges ↔ e.card = 3 ∧ ∃ d ∈ G.edges, d.image (collapse θ) = e := by
  simp only [graph, Finset.mem_filter, Finset.mem_image, and_comm]

/-- The actual collapsed-union target, together with preservation of all
source edges and absence of all supplied rooted obstructions. -/
structure Presents (F : Finset (RootedGraphPatterns.Packed Roots))
    (G : RGraph V 3) (θ : V → Option Roots) : Prop where
  hom : G.IsHom (graph G θ) (collapse θ)
  free : RootedGraphPatterns.Free F (graph G θ)

/-- The only forbidden identifications are two vertices in the same root
class occurring together in an edge. Distinct data are never identified. -/
def RootClassesIndependent (G : RGraph V 3) (θ : V → Option Roots) : Prop :=
  ∀ e ∈ G.edges, ∀ x ∈ e, ∀ y ∈ e, ∀ a : Roots,
    θ x = some a → θ y = some a → x = y

omit [Fintype Roots] in
theorem collapse_hom_iff_rootClassesIndependent (G : RGraph V 3)
    (θ : V → Option Roots) :
    G.IsHom (graph G θ) (collapse θ) ↔ RootClassesIndependent G θ := by
  constructor
  · intro h e he x hx y hy a hxa hya
    apply h.injOn_edge he hx hy
    rw [collapse_root θ x a hxa, collapse_root θ y a hya]
  · intro h e he
    apply (mem_graph G θ _).mpr
    refine ⟨?_, e, he, rfl⟩
    have hinj : Set.InjOn (collapse θ) (e : Set V) := by
      intro x hx y hy heq
      cases hθ : θ x with
      | none =>
        have hyd : collapse θ y = Sum.inr (⟨x, hθ⟩ : Data θ) :=
          heq.symm.trans (collapse_data θ ⟨x, hθ⟩)
        exact ((collapse_eq_data_iff θ y ⟨x, hθ⟩).mp hyd).symm
      | some a =>
        have hya : θ y = some a := (collapse_eq_root_iff θ y a).mp
          (heq.symm.trans (collapse_root θ x a hθ))
        exact h e he x hx y hy a hθ hya
    exact (Finset.card_image_iff.mpr hinj).trans (G.uniform e he)

instance [Fintype V] (F : Finset (RootedGraphPatterns.Packed Roots))
    (G : RGraph V 3) (θ : V → Option Roots) : Decidable (Presents F G θ) :=
  decidable_of_iff
    (G.IsHom (graph G θ) (collapse θ) ∧ RootedGraphPatterns.Free F (graph G θ))
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.hom, h.free⟩⟩

omit [Fintype Roots] in
/-- A valid presentation has no edge meeting a root class twice. -/
theorem Presents.root_class_injective
    {F : Finset (RootedGraphPatterns.Packed Roots)} {G : RGraph V 3}
    {θ : V → Option Roots} (h : Presents F G θ)
    {e : Finset V} (he : e ∈ G.edges) {x y : V} (hx : x ∈ e) (hy : y ∈ e)
    (a : Roots) (hxa : θ x = some a) (hya : θ y = some a) : x = y := by
  apply h.hom.injOn_edge he hx hy
  rw [collapse_root θ x a hxa, collapse_root θ y a hya]

omit [Fintype Roots] in
theorem presents_iff (F : Finset (RootedGraphPatterns.Packed Roots))
    (G : RGraph V 3) (θ : V → Option Roots) :
    Presents F G θ ↔ RootClassesIndependent G θ ∧ RootedGraphPatterns.Free F (graph G θ) :=
  ⟨fun h => ⟨(collapse_hom_iff_rootClassesIndependent G θ).mp h.hom, h.free⟩,
    fun h => ⟨(collapse_hom_iff_rootClassesIndependent G θ).mpr h.1, h.2⟩⟩

omit [Fintype Roots] in
/-- Under a genuine presentation the triple filter removes no projected
edge: the target is exactly the collapsed union of all original edges. -/
theorem Presents.graph_edges
    {F : Finset (RootedGraphPatterns.Packed Roots)} {G : RGraph V 3}
    {θ : V → Option Roots} (h : Presents F G θ) :
    (graph G θ).edges = G.edges.image (fun e => e.image (collapse θ)) := by
  apply Finset.filter_eq_self.mpr
  intro e he
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
  exact (graph G θ).uniform _ (h.hom d hd)

/-- A legal collapsed target is itself a base-class member, so its source
is canonical under the ordinary collapse homomorphism. -/
theorem Presents.canonical [Fintype V]
    {F : Finset (RootedGraphPatterns.Packed Roots)} {G : RGraph V 3}
    {θ : V → Option Roots} (h : Presents F G θ) : Canonical F G :=
  (canonical_of_rooted_free F (graph G θ) h.free).of_hom h.hom

/-- A map respecting labels sends every actual unlabelled source vertex
to an actual data vertex of the target partial presentation. -/
def targetDataMap (θ : V → Option Roots) (μ : Rooting Roots W) (f : V → W)
    (hlabels : ∀ x, PartialRootedPresentations.rootLabel μ (f x) = θ x) :
    Data θ → PartialRootedPresentations.Data μ :=
  fun x => ⟨f x.val, (PartialRootedPresentations.rootLabel_none_iff μ (f x.val)).mp
    ((hlabels x.val).trans x.property)⟩

omit [DecidableEq Roots] [DecidableEq V] in
theorem targetDataMap_collapse (θ : V → Option Roots) (μ : Rooting Roots W) (f : V → W)
    (hlabels : ∀ x, PartialRootedPresentations.rootLabel μ (f x) = θ x) (x : V) :
    Sum.map id (targetDataMap θ μ f hlabels) (collapse θ x) =
      PartialRootedPresentations.encode μ (f x) := by
  cases hx : θ x with
  | none =>
    let d : Data θ := ⟨x, hx⟩
    rw [show collapse θ x = Sum.inr d from collapse_data θ d]
    exact (PartialRootedPresentations.encode_data μ (targetDataMap θ μ f hlabels d)).symm
  | some a =>
    rw [collapse_root θ x a hx,
      PartialRootedPresentations.encode_root μ a (f x)
        ((PartialRootedPresentations.rootLabel_some_iff μ (f x) a).mp
          ((hlabels x).trans hx))]
    rfl

/-- Every projected edge maps to the actual edge in the given target
presentation. Data positions can coincide there but remain separate here. -/
theorem graph_hom_to_partial (G : RGraph V 3) (H : RGraph W 3)
    (θ : V → Option Roots) (μ : Rooting Roots W) (f : V → W)
    (hf : G.IsHom H f)
    (hlabels : ∀ x, PartialRootedPresentations.rootLabel μ (f x) = θ x) :
    (graph G θ).IsHom (PartialRootedPresentations.graph H μ)
      (Sum.map id (targetDataMap θ μ f hlabels)) := by
  intro e he
  obtain ⟨d, hd, rfl⟩ := ((mem_graph G θ e).mp he).2
  have hi : (d.image (collapse θ)).image (Sum.map id (targetDataMap θ μ f hlabels)) =
      (d.image f).image (PartialRootedPresentations.encode μ) := by
    simp only [Finset.image_image]
    exact Finset.image_congr (fun x _ => targetDataMap_collapse θ μ f hlabels x)
  rw [hi, PartialRootedPresentations.image_mem_graph_iff]
  exact hf d hd

/-- An ordinary homomorphism to a rooted target prevents every root-class
collision inside an edge, so no source edge is removed by the triple filter. -/
theorem collapse_hom_to_partial (G : RGraph V 3) (H : RGraph W 3)
    (θ : V → Option Roots) (μ : Rooting Roots W) (f : V → W)
    (hf : G.IsHom H f)
    (hlabels : ∀ x, PartialRootedPresentations.rootLabel μ (f x) = θ x) :
    G.IsHom (graph G θ) (collapse θ) := by
  have hcomp : Sum.map id (targetDataMap θ μ f hlabels) ∘ collapse θ =
      PartialRootedPresentations.encode μ ∘ f := by
    funext x
    exact targetDataMap_collapse θ μ f hlabels x
  have hh : G.IsHom (PartialRootedPresentations.graph H μ)
      (Sum.map id (targetDataMap θ μ f hlabels) ∘ collapse θ) := by
    rw [hcomp]
    exact (PartialRootedPresentations.graph_embedding H μ).isHom.comp hf
  intro e he
  apply (mem_graph G θ _).mpr
  refine ⟨?_, e, he, rfl⟩
  have hinj : Set.InjOn (collapse θ) (e : Set V) := by
    intro x hx y hy hxy
    exact hh.injOn_edge he hx hy (congrArg (Sum.map id (targetDataMap θ μ f hlabels)) hxy)
  exact (Finset.card_image_iff.mpr hinj).trans (G.uniform e he)

/-- Pulling a legal partial rooting back through an arbitrary ordinary
homomorphism produces the exact collapsed-union partition presentation. -/
theorem presents_of_hom_to_partial
    (F : Finset (RootedGraphPatterns.Packed Roots))
    (G : RGraph V 3) (H : RGraph W 3) (μ : Rooting Roots W)
    (hμ : RootedGraphPatterns.Free F (PartialRootedPresentations.graph H μ))
    (f : V → W) (hf : G.IsHom H f) :
    Presents F G (PartialRootedPresentations.rootLabel μ ∘ f) := by
  let θ := PartialRootedPresentations.rootLabel μ ∘ f
  have hlabels : ∀ x, PartialRootedPresentations.rootLabel μ (f x) = θ x := fun _ => rfl
  refine ⟨collapse_hom_to_partial G H θ μ f hf hlabels, ?_⟩
  exact RootedGraphPatterns.free_of_hom F _ _ (targetDataMap θ μ f hlabels)
    (graph_hom_to_partial G H θ μ f hf hlabels) hμ

/-- Canonical root partitions pull back with their actual labels, keeping
each source data vertex separately even if the homomorphism identifies it. -/
theorem Presents.precomp
    {F : Finset (RootedGraphPatterns.Packed Roots)} {G : RGraph V 3}
    {H : RGraph W 3} {θ : W → Option Roots} (hH : Presents F H θ)
    {f : V → W} (hf : G.IsHom H f) : Presents F G (θ ∘ f) := by
  have hp := presents_of_hom_to_partial F G (graph H θ) fullRooting
    (full_graph_free F (graph H θ) hH.free) (collapse θ ∘ f) (hH.hom.comp hf)
  have hlabels : PartialRootedPresentations.rootLabel fullRooting ∘ (collapse θ ∘ f) = θ ∘ f := by
    funext x
    exact fullRooting_label_collapse θ (f x)
  rwa [hlabels] at hp

/-- Ordinary canonical membership is precisely a legal partition into
possibly empty root classes and individually retained data vertices. -/
theorem canonical_iff_presents [Fintype V]
    (F : Finset (RootedGraphPatterns.Packed Roots)) (G : RGraph V 3) :
    Canonical F G ↔ ∃ θ : V → Option Roots, Presents F G θ := by
  constructor
  · rintro ⟨D, hD, f, hf⟩
    obtain ⟨μ, hμ⟩ := (PartialRootedPresentations.admits_iff F D.2).mp hD
    exact ⟨PartialRootedPresentations.rootLabel μ ∘ f,
      presents_of_hom_to_partial F G D.2 μ hμ f hf⟩
  · rintro ⟨θ, hθ⟩
    exact hθ.canonical

/-- A second executable membership test enumerates only the finitely
many root/data labelings of the original vertex set. -/
def legalPartitions [Fintype V]
    (F : Finset (RootedGraphPatterns.Packed Roots)) (G : RGraph V 3) :
    Finset (V → Option Roots) :=
  Finset.univ.filter fun θ => Presents F G θ

@[simp] theorem mem_legalPartitions [Fintype V]
    (F : Finset (RootedGraphPatterns.Packed Roots)) (G : RGraph V 3)
    (θ : V → Option Roots) : θ ∈ legalPartitions F G ↔ Presents F G θ := by
  simp [legalPartitions]

theorem legalPartitions_nonempty_iff [Fintype V]
    (F : Finset (RootedGraphPatterns.Packed Roots)) (G : RGraph V 3) :
    (legalPartitions F G).Nonempty ↔ Canonical F G := by
  rw [canonical_iff_presents]
  exact exists_congr fun θ => mem_legalPartitions F G θ

theorem legalPartitions_card_le [Fintype V]
    (F : Finset (RootedGraphPatterns.Packed Roots)) (G : RGraph V 3) :
    (legalPartitions F G).card ≤ (Fintype.card Roots + 1) ^ Fintype.card V := by
  calc
    (legalPartitions F G).card ≤ (Finset.univ : Finset (V → Option Roots)).card :=
      Finset.card_filter_le _ _
    _ = (Fintype.card Roots + 1) ^ Fintype.card V := by simp

end TuranUniversality.StructuralThree.RootedCanonicalPresentation
