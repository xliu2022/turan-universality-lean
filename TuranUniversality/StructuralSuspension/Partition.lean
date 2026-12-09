module

public import TuranUniversality.Uniformity.Suspension
public import TuranUniversality.Density.FamilyBasic
public import TuranUniversality.Density.WeightedHomPushforward

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! # Actual projected data and completion of a suspension partition

The data graph is built from the original outer edges. A presentation
requires the ordinary edge-preserving collapse into the suspension of
that actual data graph, and homomorphism avoidance in the data graph.
Completion uses the same vertex set and the same specified partition.
-/

namespace TuranUniversality.StructuralSuspension.Partition

abbrev Role (s : ℕ) := Fin s ⊕ Unit

variable {V : Type*} [DecidableEq V] {s : ℕ}

/-- Collapse each root class to its label and retain each data vertex. -/
def collapse (θ : V → Role s) (v : V) : Fin s ⊕ V :=
  match θ v with
  | .inl i => .inl i
  | .inr _ => .inr v

omit [DecidableEq V] in
@[simp] theorem collapse_eq_inl (θ : V → Role s) (v : V) (i : Fin s) :
    collapse θ v = .inl i ↔ θ v = .inl i := by
  cases h : θ v <;> simp [collapse, h]

omit [DecidableEq V] in
@[simp] theorem collapse_eq_inr (θ : V → Role s) (u v : V) :
    collapse θ u = .inr v ↔ θ u = .inr () ∧ u = v := by
  cases h : θ u with
  | inl i => simp [collapse, h]
  | inr a => cases a; simp [collapse, h]

def dataOf (θ : V → Role s) (e : Finset V) : Finset V :=
  e.filter (fun v => θ v = .inr ())

omit [DecidableEq V] in
@[simp] theorem mem_dataOf (θ : V → Role s) (e : Finset V) (v : V) :
    v ∈ dataOf θ e ↔ v ∈ e ∧ θ v = .inr () := Finset.mem_filter

theorem dataOf_eq_of_image_eq (θ : V → Role s) (e d : Finset V)
    (h : e.image (collapse θ) = RGraph.suspendEdge s d) : dataOf θ e = d := by
  ext v
  constructor
  · intro hv
    obtain ⟨hve, hθ⟩ := (mem_dataOf θ e v).mp hv
    have him : Sum.inr v ∈ e.image (collapse θ) :=
      Finset.mem_image.mpr ⟨v, hve, (collapse_eq_inr θ v v).mpr ⟨hθ, rfl⟩⟩
    rw [h] at him
    exact (RGraph.mem_suspendEdge_right s d v).mp him
  · intro hv
    have him : Sum.inr v ∈ e.image (collapse θ) := by
      rw [h]
      exact (RGraph.mem_suspendEdge_right s d v).mpr hv
    obtain ⟨u, hue, hu⟩ := Finset.mem_image.mp him
    obtain ⟨hθ, rfl⟩ := (collapse_eq_inr θ u v).mp hu
    exact (mem_dataOf θ e u).mpr ⟨hue, hθ⟩

/-- Only triples projected from actual original edges are retained. -/
def projected (G : RGraph V (s + 3)) (θ : V → Role s) : RGraph V 3 where
  edges := (G.edges.image (dataOf θ)).filter (fun d => d.card = 3)
  uniform _ hd := (Finset.mem_filter.mp hd).2

theorem mem_projected (G : RGraph V (s + 3)) (θ : V → Role s) (d : Finset V) :
    d ∈ (projected G θ).edges ↔
      d.card = 3 ∧ ∃ e ∈ G.edges, dataOf θ e = d := by
  simp only [projected, Finset.mem_filter, Finset.mem_image, and_comm]

theorem projected_support (G : RGraph V (s + 3)) (θ : V → Role s)
    {d : Finset V} (hd : d ∈ (projected G θ).edges) {v : V} (hv : v ∈ d) :
    θ v = .inr () := by
  obtain ⟨_, e, _, rfl⟩ := (mem_projected G θ d).mp hd
  exact ((mem_dataOf θ e v).mp hv).2

theorem projected_mono (G H : RGraph V (s + 3)) (θ : V → Role s)
    (hsub : G.edges ⊆ H.edges) : (projected G θ).edges ⊆ (projected H θ).edges := by
  intro d hd
  obtain ⟨hc, e, he, hde⟩ := (mem_projected G θ d).mp hd
  exact (mem_projected H θ d).mpr ⟨hc, e, hsub he, hde⟩

/-- Any proposed inner graph receiving the partition collapse contains
the actual projected data graph. -/
theorem projected_subset_of_hom (G : RGraph V (s + 3)) (θ : V → Role s)
    (J : RGraph V 3) (hhom : G.IsHom (J.suspension s) (collapse θ)) :
    (projected G θ).edges ⊆ J.edges := by
  intro d hd
  obtain ⟨_, e, he, hde⟩ := (mem_projected G θ d).mp hd
  obtain ⟨a, ha, hae⟩ := (J.mem_suspension s _).mp (hhom e he)
  have hda : d = a := hde.symm.trans (dataOf_eq_of_image_eq θ e a hae.symm)
  simpa only [hda] using ha

theorem hom_projected_of_hom (G : RGraph V (s + 3)) (θ : V → Role s)
    (J : RGraph V 3) (hhom : G.IsHom (J.suspension s) (collapse θ)) :
    G.IsHom ((projected G θ).suspension s) (collapse θ) := by
  intro e he
  obtain ⟨d, hd, hde⟩ := (J.mem_suspension s _).mp (hhom e he)
  apply ((projected G θ).mem_suspension s _).mpr
  exact ⟨d, (mem_projected G θ d).mpr
    ⟨J.uniform d hd, e, he, dataOf_eq_of_image_eq θ e d hde.symm⟩, hde⟩

/-- A canonical presentation with its actual, homomorphism-free data. -/
structure Presents (F : Finset (FiniteGraph 3)) (G : RGraph V (s + 3))
    (θ : V → Role s) : Prop where
  hom : G.IsHom ((projected G θ).suspension s) (collapse θ)
  free : familyHomFree F (projected G θ)

theorem Presents.of_hom (F : Finset (FiniteGraph 3)) (G : RGraph V (s + 3))
    (θ : V → Role s) (J : RGraph V 3)
    (hJ : familyHomFree F J) (hhom : G.IsHom (J.suspension s) (collapse θ)) :
    Presents F G θ := by
  refine ⟨hom_projected_of_hom G θ J hhom, ?_⟩
  apply familyHomFree_of_hom F _ J (f := id) _ hJ
  intro d hd
  simpa only [Finset.image_id] using projected_subset_of_hom G θ J hhom hd

variable [Fintype V]

/-- Complete the specified presentation on its original vertex set. -/
def completion (G : RGraph V (s + 3)) (θ : V → Role s) : RGraph V (s + 3) :=
  ((projected G θ).suspension s).inverseImage (collapse θ)

theorem completion_projection (G : RGraph V (s + 3)) (θ : V → Role s) :
    (completion G θ).IsHom ((projected G θ).suspension s) (collapse θ) :=
  ((projected G θ).suspension s).inverseImage_projection (collapse θ)

theorem subset_completion (G : RGraph V (s + 3)) (θ : V → Role s)
    (hhom : G.IsHom ((projected G θ).suspension s) (collapse θ)) :
    G.edges ⊆ (completion G θ).edges := by
  intro e he
  exact (((projected G θ).suspension s).mem_inverseImage (collapse θ) e).mpr
    ⟨G.uniform e he, hhom e he⟩

theorem projected_completion_eq (G : RGraph V (s + 3)) (θ : V → Role s)
    (hhom : G.IsHom ((projected G θ).suspension s) (collapse θ)) :
    projected (completion G θ) θ = projected G θ := by
  apply RGraph.ext
  exact Finset.Subset.antisymm
    (projected_subset_of_hom _ θ _ (completion_projection G θ))
    (projected_mono G _ θ (subset_completion G θ hhom))

theorem Presents.completion {F : Finset (FiniteGraph 3)}
    {G : RGraph V (s + 3)} {θ : V → Role s} (h : Presents F G θ) :
    Presents F (completion G θ) θ := by
  refine ⟨?_, ?_⟩
  · rw [projected_completion_eq G θ h.hom]
    exact completion_projection G θ
  · rw [projected_completion_eq G θ h.hom]
    exact h.free

theorem completion_idempotent (G : RGraph V (s + 3)) (θ : V → Role s)
    (hhom : G.IsHom ((projected G θ).suspension s) (collapse θ)) :
    completion (completion G θ) θ = completion G θ := by
  exact congrArg
    (fun J : RGraph V 3 => (J.suspension s).inverseImage (collapse θ))
    (projected_completion_eq G θ hhom)

end TuranUniversality.StructuralSuspension.Partition
