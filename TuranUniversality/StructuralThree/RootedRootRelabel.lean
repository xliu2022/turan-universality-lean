module

public import TuranUniversality.StructuralThree.RootedCanonicalFamily

@[expose] public section

/-! # Root numbering preserves the actual ordinary compiled family

This is an exact renaming of all distinguished roots. The ordinary host is
unchanged, and the data subtype still consists precisely of unassigned
ordinary vertices. Thus the output finite family is equal, not merely equal
in Turan density, after a root numbering.
-/

namespace TuranUniversality.StructuralThree.RootedRootRelabel

open PartialRootedPresentations

universe u v w
variable {Roots : Type u} {Roots' : Type v} {V : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Roots'] [DecidableEq Roots']
  [DecidableEq V]

set_option backward.isDefEq.respectTransparency false

def vertexEquiv (e : Roots' ≃ Roots) (D : Type*) : Roots' ⊕ D ≃ Roots ⊕ D :=
  Equiv.sumCongr e (Equiv.refl D)

def pattern (e : Roots' ≃ Roots) (A : RootedGraphPatterns.Packed Roots) :
    RootedGraphPatterns.Packed Roots' :=
  ⟨A.1, A.2.pullback (vertexEquiv e (Fin A.1)).toEmbedding⟩

def family (e : Roots' ≃ Roots) (F : Finset (RootedGraphPatterns.Packed Roots)) :
    Finset (RootedGraphPatterns.Packed Roots') := F.image (pattern e)

def rooting (e : Roots' ≃ Roots) (μ : Rooting Roots V) : Rooting Roots' V :=
  μ.precompose e.toEmbedding

omit [DecidableEq Roots] [DecidableEq Roots'] in
theorem rooting_range (e : Roots' ≃ Roots) (μ : Rooting Roots V) :
    (rooting e μ).range = μ.range := by
  ext x
  simp only [Rooting.mem_range]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨e r, hr⟩
  · rintro ⟨r, hr⟩
    refine ⟨e.symm r, ?_⟩
    simpa only [rooting, Rooting.precompose, Function.comp_apply, Equiv.toEmbedding_apply,
      Equiv.apply_symm_apply] using hr

def dataEquiv (e : Roots' ≃ Roots) (μ : Rooting Roots V) : Data (rooting e μ) ≃ Data μ where
  toFun d := ⟨d.val, by simpa only [rooting_range] using d.property⟩
  invFun d := ⟨d.val, by simpa only [rooting_range] using d.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def presentationEquiv (e : Roots' ≃ Roots) (μ : Rooting Roots V) :
    Roots' ⊕ Data (rooting e μ) ≃ Roots ⊕ Data μ := Equiv.sumCongr e (dataEquiv e μ)

omit [DecidableEq Roots] [DecidableEq Roots'] in
theorem presentationEquiv_encode (e : Roots' ≃ Roots) (μ : Rooting Roots V) (x : V) :
    presentationEquiv e μ (encode (rooting e μ) x) = encode μ x := by
  cases hx : encode (rooting e μ) x with
  | inl r =>
      have hr : μ.val (e r) = some x := (encode_eq_root_iff _ x r).mp hx
      exact (encode_root μ (e r) x hr).symm
  | inr d =>
      have hd : x = d.val := (encode_eq_data_iff _ x d).mp hx
      subst x
      exact (encode_data μ (dataEquiv e μ d)).symm

omit [DecidableEq Roots] [DecidableEq Roots'] in
theorem presentationEquiv_symm_encode (e : Roots' ≃ Roots) (μ : Rooting Roots V) (x : V) :
    (presentationEquiv e μ).symm (encode μ x) = encode (rooting e μ) x := by
  rw [← presentationEquiv_encode e μ x, Equiv.symm_apply_apply]

theorem graph_hom (e : Roots' ≃ Roots) (μ : Rooting Roots V) (G : RGraph V 3) :
    (graph G (rooting e μ)).IsHom (graph G μ) (presentationEquiv e μ) := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
  refine Finset.mem_image.mpr ⟨s, hs, ?_⟩
  rw [Finset.image_image]
  exact Finset.image_congr (fun x _ => (presentationEquiv_encode e μ x).symm)

theorem graph_hom_symm (e : Roots' ≃ Roots) (μ : Rooting Roots V) (G : RGraph V 3) :
    (graph G μ).IsHom (graph G (rooting e μ)) (presentationEquiv e μ).symm := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
  refine Finset.mem_image.mpr ⟨s, hs, ?_⟩
  rw [Finset.image_image]
  exact Finset.image_congr (fun x _ => (presentationEquiv_symm_encode e μ x).symm)

theorem realizes_iff (e : Roots' ≃ Roots) (A : RootedGraphPatterns.Packed Roots)
    (μ : Rooting Roots V) (G : RGraph V 3) :
    RootedGraphPatterns.Realizes (pattern e A) (graph G (rooting e μ)) ↔
      RootedGraphPatterns.Realizes A (graph G μ) := by
  constructor
  · rintro ⟨f, hf⟩
    let f' : Fin A.1 → Data μ := dataEquiv e μ ∘ f
    refine ⟨f', ?_⟩
    have hh := (graph_hom e μ G).comp
      (hf.comp (A.2.pullback_equiv_inverse (vertexEquiv e (Fin A.1))).isHom)
    have heq : presentationEquiv e μ ∘ Sum.map id f ∘ (vertexEquiv e (Fin A.1)).symm =
        Sum.map id f' := by
      funext x
      cases x <;> simp [vertexEquiv, presentationEquiv, f', Function.comp_def]
    rwa [heq] at hh
  · rintro ⟨f, hf⟩
    let f' : Fin A.1 → Data (rooting e μ) := (dataEquiv e μ).symm ∘ f
    refine ⟨f', ?_⟩
    have hh := (graph_hom_symm e μ G).comp
      (hf.comp (A.2.pullback_isHom (vertexEquiv e (Fin A.1)).toEmbedding))
    have heq : (presentationEquiv e μ).symm ∘ Sum.map id f ∘
        (vertexEquiv e (Fin A.1)).toEmbedding = Sum.map id f' := by
      funext x
      cases x <;> simp [vertexEquiv, presentationEquiv, f', Function.comp_def]
    rwa [heq] at hh

theorem free_iff (e : Roots' ≃ Roots) (F : Finset (RootedGraphPatterns.Packed Roots))
    (μ : Rooting Roots V) (G : RGraph V 3) :
    RootedGraphPatterns.Free (family e F) (graph G (rooting e μ)) ↔
      RootedGraphPatterns.Free F (graph G μ) := by
  constructor
  · intro h A hA hh
    exact h (pattern e A) (Finset.mem_image.mpr ⟨A, hA, rfl⟩)
      ((realizes_iff e A μ G).mpr hh)
  · intro h B hB hh
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
    exact h A hA ((realizes_iff e A μ G).mp hh)

omit [Fintype Roots] [DecidableEq Roots] [Fintype Roots'] [DecidableEq Roots'] [DecidableEq V] in
theorem rooting_symm (e : Roots' ≃ Roots) (μ : Rooting Roots' V) :
    rooting e (rooting e.symm μ) = μ := by
  apply Subtype.ext
  funext r
  change μ.val (e.symm (e r)) = μ.val r
  rw [Equiv.symm_apply_apply]

theorem admits_iff [Fintype V] (e : Roots' ≃ Roots) (F : Finset (RootedGraphPatterns.Packed Roots))
    (G : RGraph V 3) :
    Admits (family e F) G ↔ Admits F G := by
  rw [PartialRootedPresentations.admits_iff, PartialRootedPresentations.admits_iff]
  constructor
  · rintro ⟨μ, hμ⟩
    refine ⟨rooting e.symm μ, (free_iff e F (rooting e.symm μ) G).mp ?_⟩
    rw [rooting_symm]
    exact hμ
  · rintro ⟨μ, hμ⟩
    exact ⟨rooting e μ, (free_iff e F μ G).mpr hμ⟩

theorem canonical_iff (e : Roots' ≃ Roots) (F : Finset (RootedGraphPatterns.Packed Roots))
    (G : RGraph V 3) :
    RootedCanonicalClass.Canonical (family e F) G ↔ RootedCanonicalClass.Canonical F G := by
  unfold RootedCanonicalClass.Canonical
  exact exists_congr (fun D => and_congr (admits_iff e F D.2) Iff.rfl)

theorem pattern_order (e : Roots' ≃ Roots) (A : RootedGraphPatterns.Packed Roots) :
    RootedGraphPatterns.order (pattern e A) = RootedGraphPatterns.order A := by
  simp only [RootedGraphPatterns.order, pattern, Fintype.card_congr e]

theorem sourceBound_eq (e : Roots' ≃ Roots) (F : Finset (RootedGraphPatterns.Packed Roots)) :
    OrdinaryRootElimination.sourceBound (family e F) = OrdinaryRootElimination.sourceBound F := by
  unfold OrdinaryRootElimination.sourceBound family
  rw [Finset.sup_image]
  exact Finset.sup_congr rfl (fun A _ => pattern_order e A)

theorem cutoff_eq (e : Roots' ≃ Roots) (F : Finset (RootedGraphPatterns.Packed Roots)) :
    RootedCanonicalFamily.cutoff (family e F) = RootedCanonicalFamily.cutoff F := by
  simp only [RootedCanonicalFamily.cutoff, sourceBound_eq, Fintype.card_congr e]

theorem ordinaryFamily_eq (e : Roots' ≃ Roots)
    (F : Finset (RootedGraphPatterns.Packed Roots)) (M : ℕ) :
    RootedCanonicalFamily.family (family e F) M = RootedCanonicalFamily.family F M := by
  ext A
  rw [RootedCanonicalFamily.mem_family, RootedCanonicalFamily.mem_family, canonical_iff]

end TuranUniversality.StructuralThree.RootedRootRelabel
