module

public import TuranUniversality.StructuralThree.PartialRootedPresentations
public import TuranUniversality.StructuralThree.RootedGraphWitnesses

@[expose] public section

/-! # Bounded ordinary witnesses for failed partial rootings

An actual rooted occurrence is retained on the ordinary vertices consisting
of all assigned roots and the image of its finite data carrier. Isolated data
positions are included in that image, so no extra target data vertex is
silently introduced by restriction. The witness has at most the order of its
source graph many ordinary vertices.

An extension repairing this positive witness must assign a new root inside
it. Combining this proved repair property with the existing finite root-search
argument gives a bounded ordinary obstruction to admitting any partial rooting
which avoids a specified finite actual rooted graph family.
-/

namespace TuranUniversality.StructuralThree.PartialRootedObstructions

open RootedGraphPatterns PartialRootedPresentations
open scoped BigOperators

universe u v
variable {Roots : Type u} {V : Type v}
  [Fintype Roots] [DecidableEq Roots] [DecidableEq V]

/-- The ordinary induced graph, presented with the restricted rooting. -/
def onVertices (G : RGraph V 3) (μ : Rooting Roots V) (S : Finset V) :
    RGraph (Roots ⊕ Data (restrict μ S)) 3 :=
  graph (G.pullback (Function.Embedding.subtype (· ∈ S))) (restrict μ S)

/-- The actual data inclusion from a restricted presentation into its host. -/
def dataInclusion (μ : Rooting Roots V) (S : Finset V) :
    Data (restrict μ S) → Data μ :=
  dataMap (restrict μ S) μ Subtype.val (fun x => (restrict_rootLabel μ S x).symm)

omit [DecidableEq Roots] in
@[simp] theorem dataInclusion_val (μ : Rooting Roots V) (S : Finset V)
    (x : Data (restrict μ S)) : (dataInclusion μ S x).val = x.val.val := rfl

omit [DecidableEq Roots] in
theorem dataInclusion_injective (μ : Rooting Roots V) (S : Finset V) :
    Function.Injective (dataInclusion μ S) := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : Data μ => z.val) h

omit [DecidableEq Roots] in
theorem typedInclusion_injective (μ : Rooting Roots V) (S : Finset V) :
    Function.Injective (Sum.map (id : Roots → Roots) (dataInclusion μ S)) :=
  Function.injective_id.sumMap (dataInclusion_injective μ S)

omit [DecidableEq Roots] in
theorem inclusion_encode (μ : Rooting Roots V) (S : Finset V) (x : ↥S) :
    Sum.map id (dataInclusion μ S) (encode (restrict μ S) x) = encode μ x.val :=
  dataMap_encode (restrict μ S) μ Subtype.val
    (fun y => (restrict_rootLabel μ S y).symm) x

/-- If all assigned roots are retained, the actual rooted induced graph
reflects edges as well as preserving them. Unassigned root labels remain
isolated and do not require an ordinary vertex in S. -/
theorem mem_onVertices_iff (G : RGraph V 3) (μ : Rooting Roots V) (S : Finset V)
    (hroots : μ.range ⊆ S) (e : Finset (Roots ⊕ Data (restrict μ S))) :
    e ∈ (onVertices G μ S).edges ↔
      e.image (Sum.map id (dataInclusion μ S)) ∈ (graph G μ).edges := by
  constructor
  · exact fun he => restrict_graph_hom G μ S e he
  · intro he
    obtain ⟨d, hd, hde⟩ := Finset.mem_image.mp he
    have hsub : d ⊆ S := by
      intro x hx
      have henc : encode μ x ∈ e.image (Sum.map id (dataInclusion μ S)) := by
        rw [← hde]
        exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
      obtain ⟨y, _, hy⟩ := Finset.mem_image.mp henc
      cases y with
      | inl a =>
          have ha : μ.val a = some x := (encode_eq_root_iff μ x a).mp hy.symm
          exact hroots ((Rooting.mem_range μ x).mpr ⟨a, ha⟩)
      | inr a =>
          have hxa : x = (dataInclusion μ S a).val :=
            (encode_eq_data_iff μ x (dataInclusion μ S a)).mp hy.symm
          rw [hxa]
          exact a.val.property
    let dS : Finset ↥S := d.preimage Subtype.val Subtype.val_injective.injOn
    have him : dS.image Subtype.val = d := by
      dsimp [dS]
      rw [Finset.image_preimage]
      exact Finset.filter_true_of_mem (fun x hx => ⟨⟨x, hsub hx⟩, rfl⟩)
    have hds : dS ∈ (G.pullback (Function.Embedding.subtype (· ∈ S))).edges := by
      apply (G.mem_pullback _ _).mpr
      constructor
      · rw [← Finset.card_image_of_injective dS Subtype.val_injective, him]
        exact G.uniform d hd
      · rw [Finset.map_eq_image]
        change dS.image (Subtype.val : ↥S → V) ∈ G.edges
        rw [him]
        exact hd
    have heq : e = dS.image (encode (restrict μ S)) := by
      apply Finset.image_injective (typedInclusion_injective μ S)
      calc
        e.image (Sum.map id (dataInclusion μ S)) = d.image (encode μ) := hde.symm
        _ = (dS.image Subtype.val).image (encode μ) := by rw [him]
        _ = (dS.image (encode (restrict μ S))).image
            (Sum.map id (dataInclusion μ S)) := by
          simp only [Finset.image_image]
          exact Finset.image_congr (fun x _ => (inclusion_encode μ S x).symm)
    rw [heq]
    exact (graph_embedding _ (restrict μ S)).2 dS hds

omit [DecidableEq Roots] in
/-- There is at most one assigned ordinary vertex per root label. -/
theorem range_card_le (μ : Rooting Roots V) : μ.range.card ≤ Fintype.card Roots := by
  calc
    μ.range.card ≤ ∑ a ∈ (Finset.univ : Finset Roots), (μ.val a).toFinset.card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ (Finset.univ : Finset Roots), 1 := by
      apply Finset.sum_le_sum
      intro a _
      cases μ.val a <;> simp
    _ = Fintype.card Roots := by simp

/-- All assigned roots and every data image, including isolated source
positions, are retained as actual ordinary vertices. -/
def witnessVertices (μ : Rooting Roots V) (A : Packed Roots) (f : Fin A.1 → Data μ) :
    Finset V := μ.range ∪ Finset.univ.image (fun i => (f i).val)

theorem roots_subset_witnessVertices (μ : Rooting Roots V) (A : Packed Roots)
    (f : Fin A.1 → Data μ) : μ.range ⊆ witnessVertices μ A f :=
  Finset.subset_union_left

theorem witnessVertices_card_le (μ : Rooting Roots V) (A : Packed Roots)
    (f : Fin A.1 → Data μ) : (witnessVertices μ A f).card ≤ order A := by
  calc
    _ ≤ μ.range.card + (Finset.univ.image (fun i => (f i).val)).card := Finset.card_union_le _ _
    _ ≤ Fintype.card Roots + A.1 := Nat.add_le_add (range_card_le μ)
      (Finset.card_image_le.trans_eq (by simp))
    _ = order A := rfl

def witnessData (μ : Rooting Roots V) (A : Packed Roots) (f : Fin A.1 → Data μ) :
    Fin A.1 → Data (restrict μ (witnessVertices μ A f)) := fun i =>
  ⟨⟨(f i).val, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩,
    by
      intro hi
      obtain ⟨a, ha⟩ := (Rooting.mem_range _ _).mp hi
      exact (f i).property ((Rooting.mem_range μ _).mpr
        ⟨a, (restrict_some_iff μ _ a _).mp ha⟩)⟩

@[simp] theorem inclusion_witnessData (μ : Rooting Roots V) (A : Packed Roots)
    (f : Fin A.1 → Data μ) (i : Fin A.1) :
    dataInclusion μ (witnessVertices μ A f) (witnessData μ A f i) = f i :=
  Subtype.ext rfl

/-- A particular actual homomorphism survives on its bounded ordinary
vertex image. This proof uses the exact restricted data subtype. -/
theorem realizes_on_witnessVertices (A : Packed Roots) (G : RGraph V 3)
    (μ : Rooting Roots V) (f : Fin A.1 → Data μ)
    (hf : A.2.IsHom (graph G μ) (Sum.map id f)) :
    Realizes A (onVertices G μ (witnessVertices μ A f)) := by
  refine ⟨witnessData μ A f, ?_⟩
  have hfac : Sum.map (id : Roots → Roots)
      (dataInclusion μ (witnessVertices μ A f)) ∘ Sum.map id (witnessData μ A f) =
      Sum.map id f := by
    funext x
    cases x with
    | inl a => rfl
    | inr i => exact congrArg Sum.inr (inclusion_witnessData μ A f i)
  intro e he
  apply (mem_onVertices_iff G μ _ (roots_subset_witnessVertices μ A f) _).mpr
  rw [Finset.image_image, hfac]
  exact hf e he

theorem realizes_on_vertices (A : Packed Roots) (G : RGraph V 3)
    (μ : Rooting Roots V) (h : Realizes A (graph G μ)) :
    ∃ S : Finset V, μ.range ⊆ S ∧ S.card ≤ order A ∧ Realizes A (onVertices G μ S) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨witnessVertices μ A f, roots_subset_witnessVertices μ A f,
    witnessVertices_card_le μ A f, realizes_on_witnessVertices A G μ f hf⟩

/-- A failed actual finite rooted family gives a bounded ordinary induced
subgraph that still exhibits one member of that same family. -/
theorem failure_on_vertices (F : Finset (Packed Roots)) (G : RGraph V 3)
    (μ : Rooting Roots V) (h : ¬ Free F (graph G μ)) :
    ∃ A ∈ F, ∃ S : Finset V,
      μ.range ⊆ S ∧ S.card ≤ order A ∧ Realizes A (onVertices G μ S) ∧
      ¬ Free F (onVertices G μ S) := by
  classical
  obtain ⟨A, hA, hreal⟩ : ∃ A ∈ F, Realizes A (graph G μ) := by
    simpa only [Free, not_forall, Classical.not_not, exists_prop] using h
  obtain ⟨S, hroots, hcard, hS⟩ := realizes_on_vertices A G μ hreal
  exact ⟨A, hA, S, hroots, hcard, hS, fun hfree => hfree A hA hS⟩

/-- The repair premise of bounded root search follows from a genuine
finite positive graph occurrence, rather than being supplied separately. -/
theorem failed_rooting_witness (F : Finset (Packed Roots)) (w : ℕ)
    (hw : ∀ A ∈ F, order A ≤ w) (G : RGraph V 3) (μ : Rooting Roots V)
    (h : ¬ Free F (graph G μ)) :
    ∃ S : Finset V, μ.range ⊆ S ∧ S.card ≤ w ∧
      ∀ T ν, S ⊆ T → Rooting.Extends μ ν → Free F (onVertices G ν T) →
        ∃ a x, μ.val a = none ∧ ν.val a = some x ∧ x ∈ S ∧ x ∉ μ.range := by
  obtain ⟨A, hA, S, hroots, hcard, hbad, _⟩ := failure_on_vertices F G μ h
  refine ⟨S, hroots, hcard.trans (hw A hA), ?_⟩
  intro T ν hST hext hgood
  exact fresh_root_of_repair F A hA G μ ν S T hST hext hbad hgood

omit [Fintype Roots] [DecidableEq Roots] in
/-- A rooting of the retained ordinary graph lifts to the ambient carrier,
and restricting it back recovers exactly the original partial assignment. -/
theorem restrict_map_subtype (T : Finset V) (ρ : Rooting Roots ↥T) :
    restrict (ρ.map (Function.Embedding.subtype (· ∈ T))) T = ρ := by
  apply Subtype.ext
  funext a
  cases h : ρ.val a with
  | some x =>
      exact (restrict_some_iff _ T a x).mpr
        ((Rooting.map_some_iff ρ (Function.Embedding.subtype (· ∈ T)) a x).mpr h)
  | none =>
      cases hr : (restrict (ρ.map (Function.Embedding.subtype (· ∈ T))) T).val a with
      | none => rfl
      | some x =>
          have hx := (Rooting.map_some_iff ρ (Function.Embedding.subtype (· ∈ T)) a x).mp
            ((restrict_some_iff _ T a x).mp hr)
          rw [h] at hx
          cases hx

section Finite

variable [Fintype V]

/-- Restricting to every ordinary vertex preserves the rooted finite tests,
despite changing the exact data subtype. -/
theorem free_on_univ_iff (F : Finset (Packed Roots)) (G : RGraph V 3)
    (μ : Rooting Roots V) :
    Free F (onVertices G μ Finset.univ) ↔ Free F (graph G μ) := by
  constructor
  · intro h A hA hreal
    obtain ⟨S, _, _, hbad⟩ := realizes_on_vertices A G μ hreal
    obtain ⟨a, x, ha, hx, _, _⟩ := fresh_root_of_repair F A hA G μ μ S Finset.univ
      (Finset.subset_univ S) (fun _ _ hy => hy) hbad h
    rw [ha] at hx
    cases hx
  · intro h
    exact free_of_hom F _ (graph G μ) _ (restrict_graph_hom G μ Finset.univ) h

/-- A source-order bound for an actual rooted graph family supplies an
ordinary obstruction bound to the existence of any legal partial rooting.
Both the positive witness and fresh-root repair hypotheses needed for finite
search have been proved from actual graph homomorphisms above. -/
theorem bounded_nonmember (F : Finset (Packed Roots)) (w : ℕ)
    (hw : ∀ A ∈ F, order A ≤ w) (G : RGraph V 3)
    (hG : ¬ Admits F G) :
    ∃ T : Finset V,
      T.card ≤ w * ∑ j ∈ Finset.range (Fintype.card Roots + 1),
        (Fintype.card Roots * w) ^ j ∧
      ¬ Admits F (G.pullback (Function.Embedding.subtype (· ∈ T))) := by
  let admissible : Finset V → Rooting Roots V → Prop :=
    fun T μ => Free F (onVertices G μ T)
  have hfailed : ∀ μ, ¬ admissible Finset.univ μ := by
    intro μ hμ
    exact hG ((admits_iff F G).mpr ⟨μ, (free_on_univ_iff F G μ).mp hμ⟩)
  have hwitness : ∀ μ, ¬ admissible Finset.univ μ → ∃ S : Finset V,
      S.card ≤ w ∧ ∀ T ν, S ⊆ T → Rooting.Extends μ ν → admissible T ν →
        ∃ a x, μ.val a = none ∧ ν.val a = some x ∧ x ∈ S ∧ x ∉ μ.range := by
    intro μ hμ
    have hbad : ¬ Free F (graph G μ) := fun h => hμ ((free_on_univ_iff F G μ).mpr h)
    obtain ⟨S, _, hcard, hrepair⟩ := failed_rooting_witness F w hw G μ hbad
    exact ⟨S, hcard, hrepair⟩
  obtain ⟨T, hcard, hT⟩ := Rooting.bounded_obstruction admissible w hfailed hwitness
  refine ⟨T, hcard, ?_⟩
  intro hlegal
  obtain ⟨ρ, hρ⟩ := (admits_iff F _).mp hlegal
  apply hT (ρ.map (Function.Embedding.subtype (· ∈ T)))
  change Free F (graph (G.pullback (Function.Embedding.subtype (· ∈ T)))
    (restrict (ρ.map (Function.Embedding.subtype (· ∈ T))) T))
  exact (congrArg
    (fun σ : Rooting Roots ↥T =>
      Free F (graph (G.pullback (Function.Embedding.subtype (· ∈ T))) σ))
    (restrict_map_subtype T ρ)).mpr hρ

end Finite

end TuranUniversality.StructuralThree.PartialRootedObstructions
