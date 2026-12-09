module

public import TuranUniversality.StructuralSuspension.Partition
public import Mathlib.Data.Finset.Union

@[expose] public section

/-! # Actual finite witnesses for a failed suspension role assignment

A wrong edge profile is witnessed by that edge alone. If the projected
three-graph is not homomorphism-free, choose an actual outer lift for every
edge of the forbidden homomorphism. Both old and newly created projected
triples are treated by the same selection. The resulting edge family
forces failure in every graph containing it, whenever the roles on these
edges are retained. Isolated forbidden vertices require no additional
assumption for this same-carrier statement.
-/

namespace TuranUniversality.StructuralSuspension.Partition

variable {U V : Type*} [DecidableEq U] [DecidableEq V] {s : ℕ}

/-- A single edge has exactly the profile of a suspended data triple. -/
def EdgeFits (θ : V → Role s) (e : Finset V) : Prop :=
  ∃ d : Finset V, d.card = 3 ∧ e.image (collapse θ) = RGraph.suspendEdge s d

omit [DecidableEq V] in
theorem dataOf_congr {θ φ : V → Role s} {e : Finset V}
    (h : ∀ v ∈ e, φ v = θ v) : dataOf φ e = dataOf θ e := by
  apply Finset.filter_congr
  intro v hv
  rw [h v hv]

theorem EdgeFits.congr {θ φ : V → Role s} {e : Finset V}
    (hfit : EdgeFits θ e) (h : ∀ v ∈ e, φ v = θ v) : EdgeFits φ e := by
  obtain ⟨d, hd, he⟩ := hfit
  refine ⟨d, hd, ?_⟩
  rw [← he]
  apply Finset.image_congr
  intro v hv
  simp only [collapse, h v hv]

theorem hom_projected_iff_edgeFits (G : RGraph V (s + 3)) (θ : V → Role s) :
    G.IsHom ((projected G θ).suspension s) (collapse θ) ↔
      ∀ e ∈ G.edges, EdgeFits θ e := by
  constructor
  · intro h e he
    obtain ⟨d, hd, hde⟩ := ((projected G θ).mem_suspension s _).mp (h e he)
    exact ⟨d, (projected G θ).uniform d hd, hde.symm⟩
  · intro h e he
    obtain ⟨d, hd, hed⟩ := h e he
    apply ((projected G θ).mem_suspension s _).mpr
    exact ⟨d, (mem_projected G θ d).mpr
      ⟨hd, e, he, dataOf_eq_of_image_eq θ e d hed⟩, hed.symm⟩

/-- Agreement is only required on vertices of the retained actual edges. -/
def AgreeOnEdges (θ φ : V → Role s) (E : Finset (Finset V)) : Prop :=
  ∀ e ∈ E, ∀ v ∈ e, φ v = θ v

/-- A selected edge family forces the same role assignment to fail in
any graph containing those edges. Roles elsewhere may change freely. -/
def ForcesFailure (F : Finset (FiniteGraph 3)) (θ : V → Role s)
    (E : Finset (Finset V)) : Prop :=
  ∀ (Q : RGraph V (s + 3)) (φ : V → Role s),
    E ⊆ Q.edges → AgreeOnEdges θ φ E → ¬ Presents F Q φ

theorem ForcesFailure.mono {F : Finset (FiniteGraph 3)} {θ : V → Role s}
    {E E' : Finset (Finset V)} (h : ForcesFailure F θ E) (hsub : E ⊆ E') :
    ForcesFailure F θ E' := by
  intro Q φ hEQ hagree
  exact h Q φ (hsub.trans hEQ) (fun e he => hagree e (hsub he))

/-- Select actual outer lifts of every edge of a projected homomorphism.
The homomorphism survives in any graph retaining these edges and their
roles. Every incident source vertex has its image in their finite union. -/
theorem exists_lifted_hom_edges (G : RGraph V (s + 3)) (θ : V → Role s)
    (A : RGraph U 3) (f : U → V) (hf : A.IsHom (projected G θ) f) :
    ∃ E : Finset (Finset V), E ⊆ G.edges ∧ E.card ≤ A.edges.card ∧
      (∀ (Q : RGraph V (s + 3)) (φ : V → Role s), E ⊆ Q.edges →
        AgreeOnEdges θ φ E → A.IsHom (projected Q φ) f) ∧
      ∀ u, (∃ e ∈ A.edges, u ∈ e) → f u ∈ E.biUnion id := by
  classical
  have hchoose (e : A.edges) : ∃ d ∈ G.edges, dataOf θ d = e.val.image f :=
    ((mem_projected G θ (e.val.image f)).mp (hf e.val e.property)).2
  choose L hL using hchoose
  let E : Finset (Finset V) := Finset.univ.image L
  have hLE (e : A.edges) : L e ∈ E :=
    Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩
  refine ⟨E, ?_, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hd
    exact (hL e).1
  · exact Finset.card_image_le.trans (by simp)
  · intro Q φ hsub hagree e he
    let a : A.edges := ⟨e, he⟩
    apply (mem_projected Q φ (e.image f)).mpr
    refine ⟨(projected G θ).uniform _ (hf e he), L a, hsub (hLE a), ?_⟩
    exact (dataOf_congr (hagree (L a) (hLE a))).trans (hL a).2
  · intro u hu
    obtain ⟨e, he, hue⟩ := hu
    let a : A.edges := ⟨e, he⟩
    have hdata : f u ∈ dataOf θ (L a) := by
      rw [(hL a).2]
      exact Finset.mem_image.mpr ⟨u, hue, rfl⟩
    exact Finset.mem_biUnion.mpr
      ⟨L a, hLE a, ((mem_dataOf θ (L a) (f u)).mp hdata).1⟩

/-- A family-dependent bound for one failed role, including a single
wrong-profile edge. This is the paper's maximum edge count parameter. -/
def failureEdgeBound (F : Finset (FiniteGraph 3)) : ℕ :=
  max 1 (F.sup (fun A => A.2.edges.card))

theorem one_le_failureEdgeBound (F : Finset (FiniteGraph 3)) :
    1 ≤ failureEdgeBound F := Nat.le_max_left _ _

theorem edges_card_le_failureEdgeBound (F : Finset (FiniteGraph 3))
    {A : FiniteGraph 3} (hA : A ∈ F) : A.2.edges.card ≤ failureEdgeBound F :=
  (Finset.le_sup (f := fun B : FiniteGraph 3 => B.2.edges.card) hA).trans
    (Nat.le_max_right _ _)

theorem failureEdgeBound_le (F : Finset (FiniteGraph 3)) (d : ℕ)
    (h1 : 1 ≤ d) (hF : ∀ A ∈ F, A.2.edges.card ≤ d) : failureEdgeBound F ≤ d :=
  max_le h1 (Finset.sup_le hF)

/-- Every failure of a proposed presentation is witnessed by a bounded
family of actual edges, stable under arbitrary changes away from them. -/
theorem exists_failure_edges (F : Finset (FiniteGraph 3))
    (G : RGraph V (s + 3)) (θ : V → Role s) (hbad : ¬ Presents F G θ) :
    ∃ E : Finset (Finset V), E ⊆ G.edges ∧ E.card ≤ failureEdgeBound F ∧
      ForcesFailure F θ E := by
  classical
  by_cases hhom : G.IsHom ((projected G θ).suspension s) (collapse θ)
  · have hfree : ¬ familyHomFree F (projected G θ) := fun h => hbad ⟨hhom, h⟩
    obtain ⟨A, hA, f, hf⟩ : ∃ A ∈ F, ∃ f, A.2.IsHom (projected G θ) f := by
      simpa only [familyHomFree, RGraph.HomFree, not_forall, exists_prop, not_not] using hfree
    obtain ⟨E, hEG, hEcard, hforce, _⟩ := exists_lifted_hom_edges G θ A.2 f hf
    refine ⟨E, hEG, hEcard.trans (edges_card_le_failureEdgeBound F hA), ?_⟩
    intro Q φ hEQ hagree hQ
    exact hQ.free A hA ⟨f, hforce Q φ hEQ hagree⟩
  · obtain ⟨e, he, hfit⟩ : ∃ e ∈ G.edges, ¬ EdgeFits θ e := by
      simpa only [hom_projected_iff_edgeFits, not_forall, exists_prop] using hhom
    refine ⟨{e}, Finset.singleton_subset_iff.mpr he, ?_, ?_⟩
    · simpa only [Finset.card_singleton] using one_le_failureEdgeBound F
    · intro Q φ hEQ hagree hQ
      have hf := (hom_projected_iff_edgeFits Q φ).mp hQ.hom e
        (hEQ (Finset.mem_singleton_self e))
      exact hfit (hf.congr (fun v hv => (hagree e (Finset.mem_singleton_self e) v hv).symm))

/-- The finite certificate interface with an explicit edge-count bound. -/
theorem exists_failure_edges_of_bound (F : Finset (FiniteGraph 3))
    (G : RGraph V (s + 3)) (θ : V → Role s) (d : ℕ)
    (h1 : 1 ≤ d) (hF : ∀ A ∈ F, A.2.edges.card ≤ d) (hbad : ¬ Presents F G θ) :
    ∃ E : Finset (Finset V), E ⊆ G.edges ∧ E.card ≤ d ∧ ForcesFailure F θ E := by
  obtain ⟨E, hEG, hE, hforce⟩ := exists_failure_edges F G θ hbad
  exact ⟨E, hEG, hE.trans (failureEdgeBound_le F d h1 hF), hforce⟩

/-- Collect one actual certificate for each possible role of a new
vertex. The same retained edge family excludes every possible role. -/
theorem exists_all_role_failure_edges (F : Finset (FiniteGraph 3))
    (G : RGraph V (s + 3)) (θ : V → Role s) (v : V) (d : ℕ)
    (h1 : 1 ≤ d) (hF : ∀ A ∈ F, A.2.edges.card ≤ d)
    (hbad : ∀ q : Role s, ¬ Presents F G (Function.update θ v q)) :
    ∃ E : Finset (Finset V), E ⊆ G.edges ∧ E.card ≤ (s + 1) * d ∧
      ∀ q : Role s, ForcesFailure F (Function.update θ v q) E := by
  classical
  choose E hEG hcard hforce using fun q =>
    exists_failure_edges_of_bound F G (Function.update θ v q) d h1 hF (hbad q)
  let T : Finset (Finset V) := Finset.univ.biUnion E
  have hET (q : Role s) : E q ⊆ T := by
    intro e he
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, he⟩
  refine ⟨T, ?_, ?_, fun q => (hforce q).mono (hET q)⟩
  · intro e he
    obtain ⟨q, _, heq⟩ := Finset.mem_biUnion.mp he
    exact hEG q heq
  · have h := Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Role s)) E d
      (fun q _ => hcard q)
    simpa only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_unique] using h

/-- The old vertices needed for all failed roles fit the manuscript's
bound `(s + 1) * (s + 3) * d`; the distinguished new vertex is excluded
from this support and is counted only when it is adjoined later. -/
theorem exists_all_role_failure_support (F : Finset (FiniteGraph 3))
    (G : RGraph V (s + 3)) (θ : V → Role s) (v : V) (d : ℕ)
    (h1 : 1 ≤ d) (hF : ∀ A ∈ F, A.2.edges.card ≤ d)
    (hbad : ∀ q : Role s, ¬ Presents F G (Function.update θ v q)) :
    ∃ E : Finset (Finset V), ∃ X : Finset V,
      E ⊆ G.edges ∧ E.card ≤ (s + 1) * d ∧ v ∉ X ∧
      X.card ≤ (s + 1) * (s + 3) * d ∧
      (∀ e ∈ E, e ⊆ insert v X) ∧
      ∀ q : Role s, ForcesFailure F (Function.update θ v q) E := by
  obtain ⟨E, hEG, hE, hforce⟩ := exists_all_role_failure_edges F G θ v d h1 hF hbad
  let X := (E.biUnion id).erase v
  refine ⟨E, X, hEG, hE, Finset.notMem_erase _ _, ?_, ?_, hforce⟩
  · calc
      X.card ≤ (E.biUnion id).card := Finset.card_erase_le
      _ ≤ E.card * (s + 3) := Finset.card_biUnion_le_card_mul E id (s + 3)
        (fun e he => (G.uniform e (hEG he)).le)
      _ ≤ ((s + 1) * d) * (s + 3) := Nat.mul_le_mul_right _ hE
      _ = (s + 1) * (s + 3) * d := by ring
  · intro e he w hw
    by_cases hwv : w = v
    · subst w
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨hwv, Finset.mem_biUnion.mpr ⟨e, he, hw⟩⟩)

/-- The union of the selected actual outer edges has the required vertex
bound; no extra copy of the projected forbidden graph is counted. -/
theorem failure_edge_support_card_le (F : Finset (FiniteGraph 3))
    (G : RGraph V (s + 3)) (E : Finset (Finset V))
    (hEG : E ⊆ G.edges) (hE : E.card ≤ failureEdgeBound F) :
    (E.biUnion id).card ≤ (s + 3) * failureEdgeBound F := by
  have h := Finset.card_biUnion_le_card_mul E id (s + 3)
    (fun e he => (G.uniform e (hEG he)).le)
  calc
    (E.biUnion id).card ≤ E.card * (s + 3) := h
    _ ≤ failureEdgeBound F * (s + 3) := Nat.mul_le_mul_right _ hE
    _ = (s + 3) * failureEdgeBound F := Nat.mul_comm _ _

/-- A bounded vertex support containing a genuine finite edge certificate
of failure. The local agreement premise is restricted to that support. -/
theorem exists_failure_support (F : Finset (FiniteGraph 3))
    (G : RGraph V (s + 3)) (θ : V → Role s) (hbad : ¬ Presents F G θ) :
    ∃ E : Finset (Finset V), ∃ X : Finset V,
      E ⊆ G.edges ∧ E.card ≤ failureEdgeBound F ∧ X = E.biUnion id ∧
      X.card ≤ (s + 3) * failureEdgeBound F ∧
      ∀ (Q : RGraph V (s + 3)) (φ : V → Role s), E ⊆ Q.edges →
        (∀ v ∈ X, φ v = θ v) → ¬ Presents F Q φ := by
  obtain ⟨E, hEG, hE, hforce⟩ := exists_failure_edges F G θ hbad
  refine ⟨E, E.biUnion id, hEG, hE, rfl, failure_edge_support_card_le F G E hEG hE, ?_⟩
  intro Q φ hEQ hagree
  apply hforce Q φ hEQ
  intro e he v hv
  exact hagree v (Finset.mem_biUnion.mpr ⟨e, he, hv⟩)

end TuranUniversality.StructuralSuspension.Partition
