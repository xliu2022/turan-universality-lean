module

public import TuranUniversality.StructuralSuspension.Canonical
public import TuranUniversality.StructuralSuspension.RoleFailures
public import TuranUniversality.StructuralSuspension.PinningCertificate
public import TuranUniversality.StructuralSuspension.WitnessSupport
public import TuranUniversality.Hypergraph.VertexDeletion

@[expose] public section

/-! # A bounded obstruction to extending one suspension presentation

Every proposed new role has a certificate of actual outer edges. The old
vertices of all certificates form one bounded set. Actual incident edges
support its data vertices. One common replacement frame then forces all
old certificate roles in any presentation of the retained induced graph.
Every possible role of the new vertex is consequently excluded.

The intermediate kept-edge graph uses the original carrier. Mapping its
isolated vertices into a nonempty induced graph transfers presentations
without assumptions about isolated vertices of the forbidden tests.
-/

namespace TuranUniversality.StructuralSuspension

open Partition

variable {V : Type*} [DecidableEq V] {s : ℕ}

def extensionWitnessBound (s d : ℕ) : ℕ := (s + 1) * (s + 3) * d

def extensionCutoff (s d : ℕ) : ℕ := (s + 3) * extensionWitnessBound s d + s + 5

/-- All failed role attempts have one common old support, with every
retained actual edge contained in that support together with the new vertex. -/
theorem exists_all_role_failure_support
    (F : Finset (FiniteGraph 3)) (H : RGraph V (s + 3)) (θ : V → Role s)
    (v : V) (d : ℕ) (h1 : 1 ≤ d) (hF : ∀ A ∈ F, A.2.edges.card ≤ d)
    (hbad : ∀ q : Role s, ¬ Presents F H (Function.update θ v q)) :
    ∃ E : Finset (Finset V), ∃ X : Finset V,
      E ⊆ H.edges ∧ v ∉ X ∧ X.card ≤ extensionWitnessBound s d ∧
      (∀ e ∈ E, e ⊆ insert v X) ∧
      ∀ q : Role s, ForcesFailure F (Function.update θ v q) E := by
  obtain ⟨E, X, hEH, _, hvX, hX, hEX, hforce⟩ :=
    Partition.exists_all_role_failure_support F H θ v d h1 hF hbad
  exact ⟨E, X, hEH, hvX, hX, hEX, hforce⟩

/-- The vertices retained for one frame and the old support, plus the
exceptional vertex. All replacement frames use this same vertex set. -/
def extensionVertices (v : V) (Y : Finset V) (f : FrameVertex s → V) : Finset V :=
  insert v (Y ∪ Finset.univ.image f)

theorem extensionVertices_card_le (v : V) (Y : Finset V) (f : FrameVertex s → V) :
    (extensionVertices v Y f).card ≤ Y.card + s + 5 := by
  calc
    (extensionVertices v Y f).card ≤ (Y ∪ Finset.univ.image f).card + 1 :=
      Finset.card_insert_le _ _
    _ ≤ Y.card + (Finset.univ.image f).card + 1 :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ Y.card + (Finset.univ : Finset (FrameVertex s)).card + 1 := by
      gcongr
      exact Finset.card_image_le
    _ = Y.card + s + 5 := by simp [FrameVertex]; omega

theorem mem_extensionVertices_of_frame (v : V) (Y : Finset V)
    (f : FrameVertex s → V) (a : FrameVertex s) : f a ∈ extensionVertices v Y f :=
  Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩))

theorem subset_extensionVertices (v : V) (Y : Finset V) (f : FrameVertex s → V) :
    Y ⊆ extensionVertices v Y f :=
  Finset.subset_union_left.trans (Finset.subset_insert _ _)

variable [Fintype V]

private theorem hom_keepVertices_of_range
    {U : Type*} [DecidableEq U] (A : RGraph U (s + 3))
    (H : RGraph V (s + 3)) (T : Finset V) {f : U → V}
    (hf : A.IsHom H f) (hrange : ∀ a, f a ∈ T) :
    A.IsHom (H.keepVertices T) f := by
  intro e he
  refine (H.mem_keepVertices T _).mpr ⟨hf e he, ?_⟩
  intro x hx
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
  exact hrange a

/-- A concrete common frame and the retained incident edges convert all
failed role certificates into an actual noncanonical induced subgraph. -/
theorem noncanonical_extension_induced_of_certificates
    (F : Finset (FiniteGraph 3)) (G H : RGraph V (s + 3)) (θ : V → Role s)
    (hG : Presents F G θ) (hGH : G.edges ⊆ H.edges)
    (v : V) (E : Finset (Finset V)) (X Y : Finset V)
    (hEH : E ⊆ H.edges) (hEX : ∀ e ∈ E, e ⊆ insert v X) (hXY : X ⊆ Y)
    (hforce : ∀ q : Role s, ForcesFailure F (Function.update θ v q) E)
    (hincident : ∀ x ∈ X, θ x = .inr () → ∃ e ∈ G.edges, x ∈ e ∧ e ⊆ Y)
    (f : FrameVertex s → V) (hf : IsCommonFrame G θ Y (insert v Y) f) :
    ¬ Canonical F (H.induced (extensionVertices v Y f)) := by
  let T := extensionVertices v Y f
  let Q := H.keepVertices T
  have hYT : Y ⊆ T := subset_extensionVertices v Y f
  have hframeT : ∀ a, f a ∈ T := mem_extensionVertices_of_frame v Y f
  have hT : T.Nonempty := ⟨f (.inr 0), hframeT _⟩
  have htoH : G.IsHom H id := fun e he => by simpa only [Finset.image_id] using hGH he
  obtain ⟨hemb, _, σ, _, _, hrep⟩ := hf
  have hbase : (frame s).IsHom Q f :=
    hom_keepVertices_of_range (frame s) H T (htoH.comp hemb.2) hframeT
  have hreps : ∀ y ∈ Y, ∀ i : Fin s, θ y = .inl i →
      (frame s).IsHom Q (Function.update f (.inl (σ.symm i)) y) := by
    intro y hy i hi
    apply hom_keepVertices_of_range (frame s) H T (htoH.comp (hrep y hy i hi).2)
    intro a
    by_cases ha : a = .inl (σ.symm i)
    · subst a
      simpa only [Function.id_comp, Function.update_self] using hYT hy
    · simpa only [Function.id_comp, Function.update_of_ne ha] using hframeT a
  have hincQ : ∀ x ∈ X, θ x = .inr () →
      ∃ e ∈ G.edges, e ∈ Q.edges ∧ x ∈ e ∧ e ⊆ Y := by
    intro x hx hdata
    obtain ⟨e, he, hxe, heY⟩ := hincident x hx hdata
    exact ⟨e, he, (H.mem_keepVertices T e).mpr ⟨hGH he, heY.trans hYT⟩, hxe, heY⟩
  have hEQ : E ⊆ Q.edges := by
    intro e he
    apply (H.mem_keepVertices T e).mpr
    refine ⟨hEH he, (hEX e he).trans ?_⟩
    exact Finset.insert_subset (Finset.mem_insert_self _ _)
      (hXY.trans hYT)
  intro hcanonical
  obtain ⟨g, hg⟩ := H.keepVertices_hom_induced T hT
  obtain ⟨φ, hφ⟩ := hcanonical.of_hom hg
  obtain ⟨ψ, hψ, hagree⟩ := exists_normalized_presentation_on_certificate
    F G Q θ hG.hom X Y hXY f σ hbase hreps hincQ φ hφ
  apply hforce (ψ v) Q ψ hEQ _ hψ
  intro e he x hx
  by_cases hxeq : x = v
  · subst x
    exact (Function.update_self v (ψ v) θ).symm
  · have hxX : x ∈ X := (Finset.mem_insert.mp (hEX e he hx)).resolve_left hxeq
    rw [Function.update_of_ne hxeq]
    exact hagree x hxX

/-- Starting from genuine failure of every extension role, choose one
bounded old set. Any common replacement frame for this set exhibits a
noncanonical induced subgraph of the manuscript's stated order bound. -/
theorem exists_extension_obstruction_support
    (F : Finset (FiniteGraph 3)) (G H : RGraph V (s + 3)) (θ : V → Role s)
    (hG : Presents F G θ) (hGH : G.edges ⊆ H.edges) (v : V)
    (haway : ∀ e ∈ G.edges, v ∉ e)
    (hincident : ∀ x, x ≠ v → θ x = .inr () → ∃ e ∈ G.edges, x ∈ e)
    (d : ℕ) (h1 : 1 ≤ d) (hF : ∀ A ∈ F, A.2.edges.card ≤ d)
    (hbad : ¬ Canonical F H) :
    ∃ Y : Finset V, v ∉ Y ∧ Y.card ≤ (s + 3) * extensionWitnessBound s d ∧
      ∀ f : FrameVertex s → V, IsCommonFrame G θ Y (insert v Y) f →
        (extensionVertices v Y f).card ≤ extensionCutoff s d ∧
          ¬ Canonical F (H.induced (extensionVertices v Y f)) := by
  classical
  obtain ⟨E, X, hEH, hvX, hX, hEX, hforce⟩ := exists_all_role_failure_support
    F H θ v d h1 hF (fun q hq => hbad ⟨Function.update θ v q, hq⟩)
  let D : Finset V := Finset.univ.filter (fun x => θ x = .inr ())
  choose L hL using fun x : ↥(X ∩ D) =>
    hincident x.val (fun hx => hvX (hx ▸ (Finset.mem_inter.mp x.property).1))
      ((Finset.mem_filter.mp (Finset.mem_inter.mp x.property).2).2)
  let edge : V → Finset V := fun x => if hx : x ∈ X ∩ D then L ⟨x, hx⟩ else ∅
  have he : ∀ x ∈ X ∩ D, edge x ∈ G.edges ∧ x ∈ edge x := by
    intro x hx
    simpa only [edge, dite_eq_left hx] using hL ⟨x, hx⟩
  let Y := incidentSupport X D edge
  have hXY : X ⊆ Y := subset_incidentSupport X D edge (fun x hx => (he x hx).2)
  have hY : Y.card ≤ (s + 3) * extensionWitnessBound s d :=
    (incidentSupport_card_le X D edge (s + 3) (by omega)
      (fun x hx => (G.uniform _ (he x hx).1).le)).trans (Nat.mul_le_mul_left _ hX)
  have hvY : v ∉ Y := by
    intro hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact hvX (Finset.mem_sdiff.mp hv).1
    · obtain ⟨x, hx, hvex⟩ := Finset.mem_biUnion.mp hv
      exact haway (edge x) (he x hx).1 hvex
  refine ⟨Y, hvY, hY, ?_⟩
  intro f hf
  refine ⟨(extensionVertices_card_le v Y f).trans ?_, ?_⟩
  · unfold extensionCutoff
    omega
  · apply noncanonical_extension_induced_of_certificates
      F G H θ hG hGH v E X Y hEH hEX hXY hforce _ f hf
    intro x hx hdata
    have hxD : x ∈ X ∩ D := Finset.mem_inter.mpr ⟨hx, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hdata⟩⟩
    exact ⟨edge x, (he x hxD).1, (he x hxD).2,
      edge_subset_incidentSupport X D edge hxD⟩

end TuranUniversality.StructuralSuspension
