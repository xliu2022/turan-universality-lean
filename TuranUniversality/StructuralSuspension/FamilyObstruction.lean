module

public import TuranUniversality.StructuralSuspension.FamilyAdmissible

@[expose] public section

/-! # Bounded actual obstructions for finite-family common-core suspensions

One retained reference edge contains every candidate core. For each of its
`choose r 3` candidates, retain either an edge omitting a core vertex or the
full vertex image of a forbidden input graph in that core link. The latter
retains isolated source vertices as well. This gives the explicit bound
`r + choose r 3 * max r (max input order)` without requiring the input
family to be nonempty or its members to have edges.
-/

namespace TuranUniversality.StructuralSuspension

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {r : ℕ}

def familyObstructionBound (r : ℕ) (F : Finset (FiniteGraph 3)) : ℕ :=
  r + r.choose 3 * max r (F.sup (fun A => A.1))

/-- A retained vertex set invalidates one proposed common core. All
vertices in a forbidden homomorphic image are included, even isolated ones. -/
def FamilyCoreFailure (F : Finset (FiniteGraph 3)) (G : RGraph V r)
    (S W : Finset V) : Prop :=
  (∃ e ∈ G.edges, e ⊆ W ∧ ¬ S ⊆ e) ∨
  ∃ A ∈ F, ∃ f : Fin A.1 → {v // v ∉ S},
    A.2.IsHom (G.coreLink S) f ∧ ∀ x, (f x).val ∈ W

theorem exists_familyCoreFailure (F : Finset (FiniteGraph 3)) (G : RGraph V r)
    (hG : ¬ AdmissibleFamily F G) (S : Finset V) (hcard : S.card + 3 = r) :
    ∃ W : Finset V, W.card ≤ max r (F.sup (fun A => A.1)) ∧
      FamilyCoreFailure F G S W := by
  classical
  by_cases hc : ∀ e ∈ G.edges, S ⊆ e
  · obtain ⟨A, hA, f, hf⟩ :
        ∃ A ∈ F, ∃ f : Fin A.1 → {v // v ∉ S}, A.2.IsHom (G.coreLink S) f := by
      by_contra hnone
      apply hG
      refine Or.inr ⟨S, ⟨hcard, hc⟩, ?_⟩
      intro A hA hhom
      exact hnone ⟨A, hA, hhom⟩
    refine ⟨Finset.univ.image (fun x => (f x).val), ?_, Or.inr ⟨A, hA, f, hf, ?_⟩⟩
    · calc
        (Finset.univ.image (fun x => (f x).val)).card ≤
            (Finset.univ : Finset (Fin A.1)).card := Finset.card_image_le
        _ = A.1 := by simp
        _ ≤ F.sup (fun B => B.1) := Finset.le_sup hA
        _ ≤ max r (F.sup (fun B => B.1)) := Nat.le_max_right _ _
    · intro x
      exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
  · push Not at hc
    obtain ⟨e, he, hnot⟩ := hc
    exact ⟨e, by rw [G.uniform e he]; exact Nat.le_max_left _ _,
      Or.inl ⟨e, he, Finset.Subset.refl _, hnot⟩⟩

/-- Every failure has an actual induced failure with the explicit
finite-family order bound. No source vertices are silently discarded. -/
theorem small_nonadmissibleFamily_subgraph (F : Finset (FiniteGraph 3))
    (G : RGraph V r) (hr : 3 ≤ r) (hG : ¬ AdmissibleFamily F G) :
    ∃ T : Finset V, T.card ≤ familyObstructionBound r F ∧
      ¬ AdmissibleFamily F (G.pullback (Function.Embedding.subtype (· ∈ T))) := by
  classical
  have hne : G.edges ≠ ∅ := fun h => hG (Or.inl h)
  obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  let candidates := e₀.powersetCard (r - 3)
  have hw (S : candidates) : ∃ W : Finset V,
      W.card ≤ max r (F.sup (fun A => A.1)) ∧ FamilyCoreFailure F G S.val W := by
    apply exists_familyCoreFailure F G hG S.val
    have hc := (Finset.mem_powersetCard.mp S.property).2
    omega
  choose W hW using hw
  let T : Finset V := e₀ ∪ Finset.univ.biUnion W
  have heT : e₀ ⊆ T := Finset.subset_union_left
  have hWT (S : candidates) : W S ⊆ T := by
    intro v hv
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨S, Finset.mem_univ _, hv⟩)
  have hcandidates : Fintype.card candidates = r.choose 3 := by
    simp only [Fintype.card_coe, candidates, Finset.card_powersetCard,
      G.uniform e₀ he₀, Nat.choose_symm hr]
  have hsize : T.card ≤ familyObstructionBound r F := by
    calc
      T.card ≤ e₀.card + (Finset.univ.biUnion W).card := Finset.card_union_le _ _
      _ ≤ r + (Finset.univ : Finset candidates).card * max r (F.sup (fun A => A.1)) := by
        rw [G.uniform e₀ he₀]
        exact Nat.add_le_add_left
          (Finset.card_biUnion_le_card_mul _ _ _ (fun S _ => (hW S).1)) _
      _ = familyObstructionBound r F := by
        simp only [Finset.card_univ, hcandidates, familyObstructionBound]
  refine ⟨T, hsize, ?_⟩
  obtain ⟨d₀, hd₀, hde₀⟩ := G.exists_pullback_edge T he₀ heT
  rintro (hempty | ⟨U, hU, hfree⟩)
  · rw [hempty] at hd₀
    exact Finset.notMem_empty _ hd₀
  let S : Finset V := U.image Subtype.val
  have hScard : S.card + 3 = r := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact hU.card
  have hSe : S ⊆ e₀ := by
    rw [← hde₀]
    exact Finset.image_mono _ (hU.subset d₀ hd₀)
  have hSmem : S ∈ candidates := Finset.mem_powersetCard.mpr ⟨hSe, by omega⟩
  let c : candidates := ⟨S, hSmem⟩
  rcases (hW c).2 with ⟨e, he, heW, hnot⟩ | ⟨A, hA, f, hf, hfW⟩
  · obtain ⟨d, hd, hde⟩ := G.exists_pullback_edge T he (heW.trans (hWT c))
    apply hnot
    change U.image Subtype.val ⊆ e
    rw [← hde]
    exact Finset.image_mono _ (hU.subset d hd)
  · obtain ⟨g, hg⟩ := RGraph.coreLink_hom_into_subset A.2 G T U hf
      (fun x => hWT c (hfW x))
    exact hfree A hA ⟨g, hg⟩

/-- Relabel the complete retained vertex set onto `Fin n`, preserving the
ordinary embedding and the nonadmissibility certificate. -/
theorem bounded_nonadmissibleFamily (F : Finset (FiniteGraph 3))
    (r : ℕ) (hr : 3 ≤ r) (G : FiniteGraph r) (hG : ¬ AdmissibleFamily F G.2) :
    ∃ A : FiniteGraph r, A.1 ≤ familyObstructionBound r F ∧
      ¬ AdmissibleFamily F A.2 ∧ A.Contains G := by
  classical
  obtain ⟨T, hT, hbad⟩ := small_nonadmissibleFamily_subgraph F G.2 hr hG
  let J := G.2.pullback (Function.Embedding.subtype (· ∈ T))
  let e : Fin T.card ≃ T := Fintype.equivOfCardEq (by simp)
  let K := J.pullback e.toEmbedding
  refine ⟨⟨T.card, K⟩, hT, ?_, ?_⟩
  · intro h
    exact hbad (h.of_embedding (J.pullback_equiv_inverse e))
  · exact ⟨Subtype.val ∘ e,
      (show J.IsEmbedding G.2 Subtype.val from
        ⟨Subtype.val_injective, G.2.pullback_isHom _⟩).comp
          (J.pullback_equiv_embedding e)⟩

/-- Explicit finite enumeration of the bounded common-core nonmembers. -/
def admissibleFamilyBasis (F : Finset (FiniteGraph 3)) (r : ℕ) : Finset (FiniteGraph r) :=
  FiniteGraph.forbiddenBasis (fun G : FiniteGraph r => AdmissibleFamily F G.2)
    (familyObstructionBound r F)

@[simp] theorem mem_admissibleFamilyBasis (F : Finset (FiniteGraph 3))
    (r : ℕ) (A : FiniteGraph r) :
    A ∈ admissibleFamilyBasis F r ↔
      A.1 ≤ familyObstructionBound r F ∧ ¬ AdmissibleFamily F A.2 := by
  simp only [admissibleFamilyBasis, FiniteGraph.mem_forbiddenBasis]

theorem admissibleFamilyBasis_has_edges (F : Finset (FiniteGraph 3)) (r : ℕ)
    {A : FiniteGraph r} (hA : A ∈ admissibleFamilyBasis F r) : A.2.edges.Nonempty := by
  by_contra h
  exact ((mem_admissibleFamilyBasis F r A).mp hA).2
    (Or.inl (Finset.not_nonempty_iff_eq_empty.mp h))

theorem admissibleFamilyBasis_spec (F : Finset (FiniteGraph 3))
    (r : ℕ) (hr : 3 ≤ r) (G : FiniteGraph r) :
    AdmissibleFamily F G.2 ↔ familyFree (admissibleFamilyBasis F r) G.2 :=
  FiniteGraph.forbiddenBasis_spec _ _ (admissibleFamily_classMonotone F r)
    (bounded_nonadmissibleFamily F r hr) G

/-- The same exact basis specification holds on every actual finite
carrier, retaining ordinary injectivity on all vertices. -/
theorem admissibleFamilyBasis_spec_finite (F : Finset (FiniteGraph 3))
    (r : ℕ) (hr : 3 ≤ r) (G : RGraph V r) :
    AdmissibleFamily F G ↔ familyFree (admissibleFamilyBasis F r) G := by
  classical
  let e := (Fintype.equivFin V).symm
  let K := G.pullback e.toEmbedding
  constructor
  · intro h A hA ⟨f, hf⟩
    exact ((mem_admissibleFamilyBasis F r A).mp hA).2 (h.of_embedding hf)
  · intro h
    have hK : familyFree (admissibleFamilyBasis F r) K :=
      familyFree_of_embedding _ _ G (G.pullback_equiv_embedding e) h
    have ha := (admissibleFamilyBasis_spec F r hr ⟨Fintype.card V, K⟩).mpr hK
    exact ha.of_embedding (G.pullback_equiv_inverse e)

end TuranUniversality.StructuralSuspension
