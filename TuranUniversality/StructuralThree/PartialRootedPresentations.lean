module

public import TuranUniversality.Hypergraph.PartialRooting
public import TuranUniversality.Hypergraph.Restriction
public import TuranUniversality.StructuralThree.RootedGraphPatterns

@[expose] public section

/-! # Computable partial rootings with the exact data carrier

A partial rooting assigns distinct ordinary vertices to some root labels.
Its data vertices are exactly the ordinary vertices outside that assignment,
not a padded copy of the original carrier. Unassigned root labels are present
only as isolated named roots. Thus empty data carriers and isolated data
positions in forbidden patterns retain their intended meaning.

This module provides finite enumeration, restriction and actual graph maps.
The root labels remain distinguished; ordinary root elimination still needs
the failed-rooting witness argument.
-/

namespace TuranUniversality.StructuralThree.PartialRootedPresentations

universe u v w
variable {Roots : Type u} {V : Type v} {W : Type w}
  [Fintype Roots] [DecidableEq Roots] [DecidableEq V] [DecidableEq W]

omit [DecidableEq Roots] [DecidableEq V] in
theorem unique_label (μ : Rooting Roots V) (x : V) (h : ∃ a, μ.val a = some x) :
    ∃! a, a ∈ (Finset.univ : Finset Roots) ∧ μ.val a = some x := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, ⟨Finset.mem_univ _, ha⟩, fun b hb => μ.property b a x hb.2 ha⟩

/-- Finite unique search computes the inverse label without choosing a
default root or using a classical decision procedure. -/
def rootLabel (μ : Rooting Roots V) (x : V) : Option Roots :=
  if h : ∃ a, μ.val a = some x then
    some (Finset.univ.choose (fun a => μ.val a = some x) (unique_label μ x h))
  else none

omit [DecidableEq Roots] in
@[simp] theorem rootLabel_some_iff (μ : Rooting Roots V) (x : V) (a : Roots) :
    rootLabel μ x = some a ↔ μ.val a = some x := by
  unfold rootLabel
  split
  next h =>
    rw [Option.some.injEq, Finset.choose_eq_iff]
    simp
  next h =>
    constructor
    · intro he
      cases he
    · intro ha
      exact False.elim (h ⟨a, ha⟩)

omit [DecidableEq Roots] in
@[simp] theorem rootLabel_none_iff (μ : Rooting Roots V) (x : V) :
    rootLabel μ x = none ↔ x ∉ μ.range := by
  constructor
  · intro hn hx
    obtain ⟨a, ha⟩ := (Rooting.mem_range μ x).mp hx
    have hs := (rootLabel_some_iff μ x a).mpr ha
    rw [hn] at hs
    cases hs
  · intro hx
    cases h : rootLabel μ x with
    | none => rfl
    | some a =>
        exact False.elim (hx ((Rooting.mem_range μ x).mpr
          ⟨a, (rootLabel_some_iff μ x a).mp h⟩))

omit [DecidableEq Roots] in
/-- Agreement with the previously proved abstract inverse does not enter
the executable definition of the label search. -/
theorem rootLabel_eq_inverse (μ : Rooting Roots V) (x : V) :
    rootLabel μ x = μ.inverse.val x := by
  cases h : μ.inverse.val x with
  | some a =>
      exact (rootLabel_some_iff μ x a).mpr ((Rooting.inverse_some_iff μ x a).mp h)
  | none =>
      cases hlabel : rootLabel μ x with
      | none => rfl
      | some a =>
          have hi := (Rooting.inverse_some_iff μ x a).mpr
            ((rootLabel_some_iff μ x a).mp hlabel)
          rw [h] at hi
          cases hi

abbrev Data (μ : Rooting Roots V) := {x : V // x ∉ μ.range}

/-- Every ordinary vertex is sent either to its assigned root label or
to its unique actual data copy. -/
def encode (μ : Rooting Roots V) (x : V) : Roots ⊕ Data μ :=
  if h : ∃ a, μ.val a = some x then
    Sum.inl (Finset.univ.choose (fun a => μ.val a = some x) (unique_label μ x h))
  else Sum.inr ⟨x, fun hx => h ((Rooting.mem_range μ x).mp hx)⟩

omit [DecidableEq Roots] in
@[simp] theorem encode_root (μ : Rooting Roots V) (a : Roots) (x : V)
    (h : μ.val a = some x) : encode μ x = Sum.inl a := by
  simp only [encode, dite_eq_left (show ∃ a, μ.val a = some x from ⟨a, h⟩), Sum.inl.injEq,
    Finset.choose_eq_iff, Finset.mem_univ, true_and]
  exact h

omit [DecidableEq Roots] in
@[simp] theorem encode_data (μ : Rooting Roots V) (x : Data μ) :
    encode μ x.val = Sum.inr x := by
  have h : ¬ ∃ a, μ.val a = some x.val :=
    fun ha => x.property ((Rooting.mem_range μ x.val).mpr ha)
  simp only [encode, dite_eq_right h]

omit [DecidableEq Roots] in
@[simp] theorem encode_eq_root_iff (μ : Rooting Roots V) (x : V) (a : Roots) :
    encode μ x = Sum.inl a ↔ μ.val a = some x := by
  unfold encode
  split
  next h => simp only [Sum.inl.injEq, Finset.choose_eq_iff, Finset.mem_univ, true_and]
  next h =>
    constructor
    · intro he
      cases he
    · intro ha
      exact False.elim (h ⟨a, ha⟩)

omit [DecidableEq Roots] in
@[simp] theorem encode_eq_data_iff (μ : Rooting Roots V) (x : V) (a : Data μ) :
    encode μ x = Sum.inr a ↔ x = a.val := by
  constructor
  · intro h
    unfold encode at h
    split at h
    next hx => cases h
    next hx => exact congrArg Subtype.val (Sum.inr.inj h)
  · rintro rfl
    exact encode_data μ a

omit [DecidableEq Roots] in
theorem encode_injective (μ : Rooting Roots V) : Function.Injective (encode μ) := by
  intro x y h
  cases hx : rootLabel μ x with
  | none =>
      let d : Data μ := ⟨x, (rootLabel_none_iff μ x).mp hx⟩
      have hy : encode μ y = Sum.inr d := h.symm.trans (encode_data μ d)
      exact ((encode_eq_data_iff μ y d).mp hy).symm
  | some a =>
      have hy : encode μ y = Sum.inl a := h.symm.trans
        (encode_root μ a x ((rootLabel_some_iff μ x a).mp hx))
      exact Option.some.inj (((rootLabel_some_iff μ x a).mp hx).symm.trans
        ((encode_eq_root_iff μ y a).mp hy))

/-- The actual ordinary edges, transported along the injective vertex
classification. Only unused root labels are padded. -/
def graph {r : ℕ} (G : RGraph V r) (μ : Rooting Roots V) : RGraph (Roots ⊕ Data μ) r where
  edges := G.edges.image fun e => e.image (encode μ)
  uniform e he := by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.card_image_of_injective _ (encode_injective μ)]
    exact G.uniform d hd

theorem graph_embedding {r : ℕ} (G : RGraph V r) (μ : Rooting Roots V) :
    G.IsEmbedding (graph G μ) (encode μ) := by
  refine ⟨encode_injective μ, ?_⟩
  intro e he
  exact Finset.mem_image.mpr ⟨e, he, rfl⟩

@[simp] theorem image_mem_graph_iff {r : ℕ} (G : RGraph V r) (μ : Rooting Roots V)
    (e : Finset V) : e.image (encode μ) ∈ (graph G μ).edges ↔ e ∈ G.edges := by
  constructor
  · intro he
    obtain ⟨d, hd, hde⟩ := Finset.mem_image.mp he
    exact (Finset.image_injective (encode_injective μ) hde) ▸ hd
  · exact fun he => (graph_embedding G μ).2 e he

/-- A named root occurring in an edge must actually have been assigned. -/
theorem graph_root_assigned {r : ℕ} (G : RGraph V r) (μ : Rooting Roots V)
    {e : Finset (Roots ⊕ Data μ)} (he : e ∈ (graph G μ).edges)
    {a : Roots} (ha : Sum.inl a ∈ e) : ∃ x, μ.val a = some x := by
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp ha
  exact ⟨x, (encode_eq_root_iff μ x a).mp hx⟩

/-- A map of ordinary vertices respecting their partial labels sends
actual data vertices to actual data vertices. -/
def dataMap (μ : Rooting Roots V) (ν : Rooting Roots W) (f : V → W)
    (h : ∀ x, rootLabel ν (f x) = rootLabel μ x) : Data μ → Data ν :=
  fun x => ⟨f x.val, (rootLabel_none_iff ν (f x.val)).mp
    ((h x.val).trans ((rootLabel_none_iff μ x.val).mpr x.property))⟩

omit [DecidableEq Roots] in
theorem dataMap_encode (μ : Rooting Roots V) (ν : Rooting Roots W) (f : V → W)
    (h : ∀ x, rootLabel ν (f x) = rootLabel μ x) (x : V) :
    Sum.map id (dataMap μ ν f h) (encode μ x) = encode ν (f x) := by
  cases hx : rootLabel μ x with
  | none =>
      let d : Data μ := ⟨x, (rootLabel_none_iff μ x).mp hx⟩
      rw [show encode μ x = Sum.inr d from encode_data μ d]
      exact (encode_data ν (dataMap μ ν f h d)).symm
  | some a =>
      rw [encode_root μ a x ((rootLabel_some_iff μ x a).mp hx),
        encode_root ν a (f x) ((rootLabel_some_iff ν (f x) a).mp ((h x).trans hx))]
      rfl

/-- A label-compatible ordinary graph homomorphism becomes exactly a
root-fixing, data-sorted homomorphism of actual rooted presentations. -/
theorem graph_hom {r : ℕ} (G : RGraph V r) (H : RGraph W r)
    (μ : Rooting Roots V) (ν : Rooting Roots W) (f : V → W)
    (hf : G.IsHom H f) (h : ∀ x, rootLabel ν (f x) = rootLabel μ x) :
    (graph G μ).IsHom (graph H ν) (Sum.map id (dataMap μ ν f h)) := by
  intro e he
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
  have heq : (d.image (encode μ)).image (Sum.map id (dataMap μ ν f h)) =
      (d.image f).image (encode ν) := by
    simp only [Finset.image_image]
    exact Finset.image_congr (fun x _ => dataMap_encode μ ν f h x)
  rw [heq, image_mem_graph_iff]
  exact hf d hd

/-- Restrict the assigned root values to a retained ordinary vertex set. -/
def restrict (μ : Rooting Roots V) (T : Finset V) : Rooting Roots T := by
  refine ⟨fun a => (μ.val a).bind (fun x => if h : x ∈ T then some ⟨x, h⟩ else none), ?_⟩
  intro a b x ha hb
  have inv (a : Roots) (ha : (μ.val a).bind
      (fun x => if h : x ∈ T then some ⟨x, h⟩ else none) = some x) : μ.val a = some x.val := by
    cases hv : μ.val a with
    | none => simp [hv] at ha
    | some v =>
        by_cases hm : v ∈ T
        · have hx : (⟨v, hm⟩ : T) = x := by simpa [hv, hm] using ha
          exact congrArg some (congrArg Subtype.val hx)
        · simp [hv, hm] at ha
  exact μ.property a b x.val (inv a ha) (inv b hb)

omit [Fintype Roots] [DecidableEq Roots] in
@[simp] theorem restrict_some_iff (μ : Rooting Roots V) (T : Finset V) (a : Roots) (x : T) :
    (restrict μ T).val a = some x ↔ μ.val a = some x.val := by
  cases hv : μ.val a with
  | none => simp [restrict, hv]
  | some v =>
      by_cases hm : v ∈ T
      · simp [restrict, hv, hm, Subtype.ext_iff]
      · have hne : v ≠ x.val := fun h => hm (h ▸ x.property)
        simp [restrict, hv, hm, hne]

omit [DecidableEq Roots] in
theorem restrict_rootLabel (μ : Rooting Roots V) (T : Finset V) (x : T) :
    rootLabel (restrict μ T) x = rootLabel μ x.val := by
  cases h : rootLabel μ x.val with
  | some a =>
      exact (rootLabel_some_iff _ x a).mpr
        ((restrict_some_iff μ T a x).mpr ((rootLabel_some_iff μ x.val a).mp h))
  | none =>
      cases hr : rootLabel (restrict μ T) x with
      | none => rfl
      | some a =>
          have he := (rootLabel_some_iff μ x.val a).mpr
            ((restrict_some_iff μ T a x).mp ((rootLabel_some_iff _ x a).mp hr))
          rw [h] at he
          cases he

/-- Deleting ordinary vertices restricts the partial rooting, so its
rooted presentation maps back into the original one with roots fixed. -/
theorem restrict_graph_hom {r : ℕ} (G : RGraph V r) (μ : Rooting Roots V) (T : Finset V) :
    (graph (G.pullback (Function.Embedding.subtype (· ∈ T))) (restrict μ T)).IsHom
      (graph G μ)
      (Sum.map id (dataMap (restrict μ T) μ Subtype.val
        (fun x => (restrict_rootLabel μ T x).symm))) := by
  apply graph_hom
  exact G.pullback_isHom (Function.Embedding.subtype (· ∈ T))

omit [DecidableEq Roots] in
/-- Without a fresh assigned root inside a retained witness, every
ordinary vertex of that witness keeps exactly its old label or data status. -/
theorem rootLabel_eq_of_no_new_root (μ ν : Rooting Roots V) (S : Finset V)
    (hext : Rooting.Extends μ ν)
    (hnew : ¬ ∃ a x, μ.val a = none ∧ ν.val a = some x ∧ x ∈ S ∧ x ∉ μ.range) :
    ∀ x ∈ S, rootLabel ν x = rootLabel μ x := by
  intro x hx
  cases hμ : rootLabel μ x with
  | some a =>
      exact (rootLabel_some_iff ν x a).mpr
        (hext a x ((rootLabel_some_iff μ x a).mp hμ))
  | none =>
      cases hν : rootLabel ν x with
      | none => rfl
      | some a =>
          have haν := (rootLabel_some_iff ν x a).mp hν
          have haμ : μ.val a = none := by
            cases hy : μ.val a with
            | none => rfl
            | some y =>
                have hyx : y = x := Option.some.inj ((hext a y hy).symm.trans haν)
                have hi := (rootLabel_some_iff μ x a).mpr (hyx ▸ hy)
                rw [hμ] at hi
                cases hi
          exact False.elim (hnew ⟨a, x, haμ, haν, hx, (rootLabel_none_iff μ x).mp hμ⟩)

def subsetMap (S T : Finset V) (hST : S ⊆ T) : S → T :=
  fun x => ⟨x.val, hST x.property⟩

omit [Fintype Roots] [DecidableEq Roots] [DecidableEq V] in
theorem subsetMap_injective (S T : Finset V) (hST : S ⊆ T) :
    Function.Injective (subsetMap S T hST) :=
  fun _x _y h => Subtype.ext (congrArg (fun z : T => z.val) h)

omit [Fintype Roots] [DecidableEq Roots] in
theorem subset_graph_hom {r : ℕ} (G : RGraph V r) (S T : Finset V) (hST : S ⊆ T) :
    (G.pullback (Function.Embedding.subtype (· ∈ S))).IsHom
      (G.pullback (Function.Embedding.subtype (· ∈ T))) (subsetMap S T hST) := by
  intro e he
  apply (G.mem_pullback _ _).mpr
  constructor
  · rw [Finset.card_image_of_injective _ (subsetMap_injective S T hST)]
    exact ((G.mem_pullback _ _).mp he).1
  · rw [Finset.map_eq_image, Finset.image_image]
    change e.image (fun x : S => x.val) ∈ G.edges
    simpa [Finset.map_eq_image] using ((G.mem_pullback _ _).mp he).2

omit [DecidableEq Roots] in
theorem restricted_labels_agree (μ ν : Rooting Roots V) (S T : Finset V)
    (hST : S ⊆ T) (hext : Rooting.Extends μ ν)
    (hnew : ¬ ∃ a x, μ.val a = none ∧ ν.val a = some x ∧ x ∈ S ∧ x ∉ μ.range)
    (x : S) :
    rootLabel (restrict ν T) (subsetMap S T hST x) = rootLabel (restrict μ S) x := by
  rw [restrict_rootLabel, restrict_rootLabel]
  exact rootLabel_eq_of_no_new_root μ ν S hext hnew x.val x.property

/-- The actual data map on the retained witness under a fresh-root-free
extension; no image vertex is silently turned into a data copy. -/
def extensionDataMap (μ ν : Rooting Roots V) (S T : Finset V)
    (hST : S ⊆ T) (hext : Rooting.Extends μ ν)
    (hnew : ¬ ∃ a x, μ.val a = none ∧ ν.val a = some x ∧ x ∈ S ∧ x ∉ μ.range) :
    Data (restrict μ S) → Data (restrict ν T) :=
  dataMap (restrict μ S) (restrict ν T) (subsetMap S T hST)
    (restricted_labels_agree μ ν S T hST hext hnew)

/-- A positive graph witness survives extension of the rooting unless a
new root is assigned inside its ordinary retained vertex set. -/
theorem extension_graph_hom {r : ℕ} (G : RGraph V r) (μ ν : Rooting Roots V)
    (S T : Finset V) (hST : S ⊆ T) (hext : Rooting.Extends μ ν)
    (hnew : ¬ ∃ a x, μ.val a = none ∧ ν.val a = some x ∧ x ∈ S ∧ x ∉ μ.range) :
    (graph (G.pullback (Function.Embedding.subtype (· ∈ S))) (restrict μ S)).IsHom
      (graph (G.pullback (Function.Embedding.subtype (· ∈ T))) (restrict ν T))
      (Sum.map id (extensionDataMap μ ν S T hST hext hnew)) :=
  graph_hom _ _ _ _ _ (subset_graph_hom G S T hST)
    (restricted_labels_agree μ ν S T hST hext hnew)

theorem realizes_extension (A : RootedGraphPatterns.Packed Roots) (G : RGraph V 3)
    (μ ν : Rooting Roots V) (S T : Finset V) (hST : S ⊆ T) (hext : Rooting.Extends μ ν)
    (hnew : ¬ ∃ a x, μ.val a = none ∧ ν.val a = some x ∧ x ∈ S ∧ x ∉ μ.range)
    (h : RootedGraphPatterns.Realizes A
      (graph (G.pullback (Function.Embedding.subtype (· ∈ S))) (restrict μ S))) :
    RootedGraphPatterns.Realizes A
      (graph (G.pullback (Function.Embedding.subtype (· ∈ T))) (restrict ν T)) :=
  RootedGraphPatterns.realizes_map_data A _ _ _
    (extension_graph_hom G μ ν S T hST hext hnew) h

/-- Repairing a retained positive witness forces the assignment of an
actual new root to a vertex of that witness. This is the repair premise
needed by the existing bounded root-search theorem. -/
theorem fresh_root_of_repair (F : Finset (RootedGraphPatterns.Packed Roots))
    (A : RootedGraphPatterns.Packed Roots) (hA : A ∈ F) (G : RGraph V 3)
    (μ ν : Rooting Roots V) (S T : Finset V) (hST : S ⊆ T) (hext : Rooting.Extends μ ν)
    (hbad : RootedGraphPatterns.Realizes A
      (graph (G.pullback (Function.Embedding.subtype (· ∈ S))) (restrict μ S)))
    (hgood : RootedGraphPatterns.Free F
      (graph (G.pullback (Function.Embedding.subtype (· ∈ T))) (restrict ν T))) :
    ∃ a x, μ.val a = none ∧ ν.val a = some x ∧ x ∈ S ∧ x ∉ μ.range := by
  by_contra hnew
  exact hgood A hA (realizes_extension A G μ ν S T hST hext hnew hbad)

section Finite

variable [Fintype V]

/-- The complete, computable list of partial injective assignments. -/
def rootings : Finset (Rooting Roots V) := Finset.univ

@[simp] theorem mem_rootings (μ : Rooting Roots V) : μ ∈ rootings := Finset.mem_univ _

theorem rootings_card_le :
    (rootings (Roots := Roots) (V := V)).card ≤ (Fintype.card V + 1) ^ Fintype.card Roots := by
  calc
    _ = Fintype.card (Rooting Roots V) := Finset.card_univ
    _ ≤ Fintype.card (Roots → Option V) := Fintype.card_subtype_le _
    _ = _ := by simp

/-- Filter the finite rooting list using the actual rooted graph tests. -/
def legalRootings (F : Finset (RootedGraphPatterns.Packed Roots)) (G : RGraph V 3) :
    Finset (Rooting Roots V) := by
  letI : DecidablePred (fun μ : Rooting Roots V => RootedGraphPatterns.Free F (graph G μ)) :=
    fun μ => by unfold RootedGraphPatterns.Free RootedGraphPatterns.Realizes; infer_instance
  exact rootings.filter fun μ => RootedGraphPatterns.Free F (graph G μ)

@[simp] theorem mem_legalRootings (F : Finset (RootedGraphPatterns.Packed Roots))
    (G : RGraph V 3) (μ : Rooting Roots V) :
    μ ∈ legalRootings F G ↔ RootedGraphPatterns.Free F (graph G μ) := by
  simp [legalRootings]

def Admits (F : Finset (RootedGraphPatterns.Packed Roots)) (G : RGraph V 3) : Prop :=
  (legalRootings F G).Nonempty

@[instance_reducible] def admitsDecidable (F : Finset (RootedGraphPatterns.Packed Roots))
    (G : RGraph V 3) : Decidable (Admits F G) :=
  inferInstanceAs (Decidable ((legalRootings F G).Nonempty))
attribute [instance] admitsDecidable

theorem admits_iff (F : Finset (RootedGraphPatterns.Packed Roots)) (G : RGraph V 3) :
    Admits F G ↔ ∃ μ : Rooting Roots V, RootedGraphPatterns.Free F (graph G μ) := by
  simp [Admits, Finset.Nonempty]

theorem admits_restrict (F : Finset (RootedGraphPatterns.Packed Roots)) (G : RGraph V 3)
    (T : Finset V) (h : Admits F G) :
    Admits F (G.pullback (Function.Embedding.subtype (· ∈ T))) := by
  obtain ⟨μ, hμ⟩ := (admits_iff F G).mp h
  apply (admits_iff F _).mpr
  refine ⟨restrict μ T, ?_⟩
  exact RootedGraphPatterns.free_of_hom F _ (graph G μ) _ (restrict_graph_hom G μ T) hμ

end Finite

end TuranUniversality.StructuralThree.PartialRootedPresentations
