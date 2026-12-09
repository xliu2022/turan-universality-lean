module

public import TuranUniversality.StructuralThree.PositivePatternLegality
public import TuranUniversality.Hypergraph.Restriction

@[expose] public section

/-!
# Positive forbidden witnesses are ordinary avoidance on positive support

The concrete finite graph on strictly positive vertices has precisely the
old edges among those vertices.  Thus absence of positive homomorphism
witnesses agrees with ordinary avoidance of the finite homomorphic-image
basis on the actual positive induced support.  This equivalence makes the
'homomorphic overlap quotients' requirement of the V5 grammar explicit.
-/

namespace TuranUniversality.StructuralThree

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {r : ℕ}

/-- Restrict to vertices with strictly positive weight, including isolated
positive vertices.  No sign assumption on the remaining weights is needed. -/
noncomputable def positiveSupportGraph (G : RGraph V r) (x : V → ℝ) :
    RGraph {v : V // 0 < x v} r := by
  classical
  exact G.pullback (Function.Embedding.subtype _)

theorem positiveSupportGraph_hom (G : RGraph V r) (x : V → ℝ) :
    (positiveSupportGraph G x).IsHom G Subtype.val := by
  classical
  exact G.pullback_isHom (Function.Embedding.subtype _)

/-- In a positive induced support, homomorphisms are exactly old
homomorphisms all of whose image vertices have positive weights. -/
theorem positiveHomFree_iff_supported_homFree
    (F : Finset (FiniteGraph r)) (G : RGraph V r) (x : V → ℝ) :
    PositiveHomFree F G x ↔ familyHomFree F (positiveSupportGraph G x) := by
  classical
  constructor
  · intro h A hA
    rintro ⟨g, hg⟩
    have hcomp : A.2.IsHom G (Subtype.val ∘ g) :=
      (positiveSupportGraph_hom G x).comp hg
    exact h A hA ⟨Subtype.val ∘ g, hcomp, fun a => (g a).property⟩
  · intro h A hA
    rintro ⟨f, hf, hpos⟩
    let g : Fin A.1 → {v : V // 0 < x v} := fun a => ⟨f a, hpos a⟩
    have hgraph : A.2.IsHom (positiveSupportGraph G x) g := by
      intro e he
      have himage : (e.image g).map (Function.Embedding.subtype
          (fun v : V => 0 < x v)) = e.image f := by
        simp only [Finset.map_eq_image, Finset.image_image]
        rfl
      have hcard : (e.image g).card = r := by
        calc
          (e.image g).card = ((e.image g).map (Function.Embedding.subtype
                (fun v : V => 0 < x v))).card := (Finset.card_map _).symm
          _ = (e.image f).card := congrArg Finset.card himage
          _ = r := G.uniform (e.image f) (hf e he)
      exact (G.mem_pullback (Function.Embedding.subtype _) (e.image g)).mpr
        ⟨hcard, by simpa only [himage] using (hf e he)⟩
    exact h A hA ⟨g, hgraph⟩

/-- The ordinary finite homomorphic-image forbidden basis, restricted to
positive support, is the same positive witness condition. -/
theorem positiveHomFree_iff_supported_free
    (F : Finset (FiniteGraph r)) (G : RGraph V r) (x : V → ℝ) :
    PositiveHomFree F G x ↔
      familyFree (homomorphicClosure F) (positiveSupportGraph G x) := by
  rw [positiveHomFree_iff_supported_homFree]
  exact (familyFree_homomorphicClosure_iff F _).symm

end TuranUniversality.StructuralThree
