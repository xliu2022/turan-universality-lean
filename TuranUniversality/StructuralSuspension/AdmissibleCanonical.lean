module

public import TuranUniversality.StructuralSuspension.Canonical
public import TuranUniversality.StructuralSuspension.FamilyAdmissible

@[expose] public section

/-! # Actual common cores give canonical presentations

A genuine suspension has its natural root labels. A common-core graph is
carried to the suspension of its full core link by a bijection on all
vertices. Thus isolated vertices survive both bridges. Only the canonical
edgeless case needs every input obstruction to have an edge.
-/

namespace TuranUniversality.StructuralSuspension

universe u
variable {V : Type u} [DecidableEq V]

/-- The natural root labels give a canonical presentation of a genuine
suspension of any homomorphism-free data graph. -/
theorem Canonical.suspension (F : Finset (FiniteGraph 3))
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty) (J : RGraph V 3)
    (hJ : familyHomFree F J) (s : ℕ) : Canonical F (J.suspension s) := by
  classical
  by_cases hempty : J.edges = ∅
  · exact Canonical.edgeless F hedges _ (by simp [RGraph.suspension, hempty])
  obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  obtain ⟨v₀, _⟩ := Finset.card_pos.mp (by rw [J.uniform e₀ he₀]; omega)
  let θ : Fin s ⊕ V → Partition.Role s := Sum.elim Sum.inl (fun _ => .inr ())
  have hdata (d : Finset V) :
      Partition.dataOf θ (RGraph.suspendEdge s d) = d.image Sum.inr := by
    ext v
    cases v <;> simp [Partition.dataOf, θ]
  have hhom : (J.suspension s).IsHom
      ((Partition.projected (J.suspension s) θ).suspension s) (Partition.collapse θ) := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := (J.mem_suspension s e).mp he
    apply ((Partition.projected (J.suspension s) θ).mem_suspension s _).mpr
    refine ⟨d.image Sum.inr, ?_, ?_⟩
    · apply (Partition.mem_projected (J.suspension s) θ _).mpr
      refine ⟨?_, RGraph.suspendEdge s d, (J.mem_suspension s _).mpr ⟨d, hd, rfl⟩,
        hdata d⟩
      rw [Finset.card_image_of_injective _ Sum.inr_injective]
      exact J.uniform d hd
    · rw [Partition.collapse_image_of_roots]
      · rw [hdata]
      · intro i
        exact ⟨Sum.inl i, RGraph.mem_suspendEdge_left s d i, rfl⟩
  let g : Fin s ⊕ V → V := Sum.elim (fun _ => v₀) id
  have hg : (Partition.projected (J.suspension s) θ).IsHom J g := by
    intro d hd
    obtain ⟨_, e, he, rfl⟩ := (Partition.mem_projected (J.suspension s) θ d).mp hd
    obtain ⟨a, ha, rfl⟩ := (J.mem_suspension s e).mp he
    simpa [hdata, Finset.image_image, g] using ha
  exact ⟨θ, hhom, familyHomFree_of_hom F _ J hg hJ⟩

variable [Fintype V]

/-- The full complement of the genuine root set maps to the original data
graph. The same root set works simultaneously for every member of the family. -/
theorem admissibleFamily_suspension (F : Finset (FiniteGraph 3))
    (J : RGraph V 3) (hJ : familyHomFree F J) (s : ℕ) :
    AdmissibleFamily F (J.suspension s) := by
  classical
  let S : Finset (Fin s ⊕ V) := Finset.univ.map Function.Embedding.inl
  have hS : (J.suspension s).IsCore S := by
    refine ⟨by simp [S], ?_⟩
    intro e he
    obtain ⟨d, _, rfl⟩ := (J.mem_suspension s e).mp he
    exact Finset.subset_union_left
  have hright (v : {v : Fin s ⊕ V // v ∉ S}) : ∃ w : V, Sum.inr w = v.val := by
    cases hv : v.val with
    | inl i => exact False.elim (v.property (by simp [S, hv]))
    | inr w => exact ⟨w, rfl⟩
  choose g hg using hright
  have hhom : ((J.suspension s).coreLink S).IsHom J g := by
    intro e he
    have he' := ((J.suspension s).mem_coreLink S e).mp he
    obtain ⟨d, hd, hde⟩ := (J.mem_suspension s _).mp he'.2
    have himage : e.image g = d := by
      ext w
      constructor
      · intro hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        have h : Sum.inr (g v) ∈ S ∪ e.image Subtype.val :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hv, (hg v).symm⟩)
        rw [← hde] at h
        exact (RGraph.mem_suspendEdge_right s d (g v)).mp h
      · intro hw
        have h : Sum.inr w ∈ S ∪ e.image Subtype.val := by
          rw [← hde]
          exact (RGraph.mem_suspendEdge_right s d w).mpr hw
        have hn : Sum.inr w ∉ S := by simp [S]
        obtain ⟨v, hv, hvw⟩ := Finset.mem_image.mp ((Finset.mem_union.mp h).resolve_left hn)
        exact Finset.mem_image.mpr ⟨v, hv, Sum.inr.inj ((hg v).trans hvw)⟩
    exact himage ▸ hd
  exact Or.inr ⟨S, hS, familyHomFree_of_hom F _ J hhom hJ⟩

/-- A common-core graph embeds in the suspension of its full core link by
an actual bijection of vertex types, including every isolated vertex. -/
theorem exists_coreLink_suspension_embedding {s : ℕ} (G : RGraph V (s + 3))
    (S : Finset V) (hS : G.IsCore S) :
    ∃ e : V ≃ (Fin s ⊕ {v // v ∉ S}),
      G.IsEmbedding ((G.coreLink S).suspension s) e := by
  classical
  have hcard : S.card = s := by have := hS.card; omega
  let roots : Fin s ≃ S := Fintype.equivOfCardEq (by simp [hcard])
  let k : (Fin s ⊕ {v // v ∉ S}) ≃ V :=
    (Equiv.sumCongr roots (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ S))
  have hrootImage : (Finset.univ : Finset (Fin s)).image (fun i => (roots i).val) = S := by
    ext v
    constructor
    · intro hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact (roots i).property
    · intro hv
      exact Finset.mem_image.mpr ⟨roots.symm ⟨v, hv⟩, Finset.mem_univ _, by simp⟩
  have hrestore (d : Finset {v // v ∉ S}) :
      (RGraph.suspendEdge s d).image k = S ∪ d.image Subtype.val := by
    simp only [RGraph.suspendEdge, Finset.image_union, Finset.map_eq_image,
      Finset.image_image]
    change (Finset.univ.image (fun i => (roots i).val)) ∪ d.image Subtype.val = _
    rw [hrootImage]
  refine ⟨k.symm, k.symm.injective, ?_⟩
  intro e he
  let d : Finset {v // v ∉ S} :=
    (e \ S).preimage Subtype.val Subtype.val_injective.injOn
  have him : d.image Subtype.val = e \ S := by
    rw [Finset.image_preimage]
    exact Finset.filter_true_of_mem fun v hv => ⟨⟨v, (Finset.mem_sdiff.mp hv).2⟩, rfl⟩
  have hde : S ∪ d.image Subtype.val = e := by
    rw [him]
    exact Finset.union_sdiff_of_subset (hS.subset e he)
  have hd : d ∈ (G.coreLink S).edges := by
    apply (G.mem_coreLink S d).mpr
    refine ⟨?_, hde ▸ he⟩
    calc
      d.card = (d.image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ = (e \ S).card := congrArg Finset.card him
      _ = 3 := hS.sdiff_card he
  apply ((G.coreLink S).mem_suspension s _).mpr
  refine ⟨d, hd, ?_⟩
  apply Finset.image_injective k.injective
  rw [hrestore, hde]
  simp [Finset.image_image]

/-- Every actual common-core admissible graph is canonical. No condition
on isolated vertices of the forbidden graphs is imposed. -/
theorem AdmissibleFamily.canonical {F : Finset (FiniteGraph 3)} {s : ℕ}
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty) {G : RGraph V (s + 3)}
    (hG : AdmissibleFamily F G) : Canonical F G := by
  rcases hG with hempty | ⟨S, hS, hfree⟩
  · exact Canonical.edgeless F hedges G hempty
  · obtain ⟨e, he⟩ := exists_coreLink_suspension_embedding G S hS
    exact (Canonical.suspension F hedges (G.coreLink S) hfree s).of_embedding he

end TuranUniversality.StructuralSuspension
