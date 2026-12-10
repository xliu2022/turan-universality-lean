module

public import TuranUniversality.Effective.RootedDirectChecker
public import TuranUniversality.StructuralThree.RootedRootRelabel

@[expose] public section

/-! # Numeric rooted hosts with their original named roots

The finite root numbering is used only by the numeric code.  Decoding back
to the original root type preserves every edge and the entire rooted-family
avoidance predicate.  In particular, a numeric checker may use the existing
root codes and block map without constructing another renamed catalogue.
-/

namespace TuranUniversality.Effective.RootedNumberedGraph

open StructuralThree RootedPatternCodes

set_option backward.isDefEq.respectTransparency false

universe u
variable {Roots : Type u} [Fintype Roots] [DecidableEq Roots] {q : ℕ}

def vertexEquiv (e : Fin q ≃ Roots) (n : ℕ) : Roots ⊕ Fin n ≃ Fin (q+n) :=
  (RootedRootRelabel.vertexEquiv e.symm (Fin n)).trans (RootedPatternCodes.vertexEquiv q n)

def numericVertex (e : Fin q ≃ Roots) (n : ℕ) (v : Roots ⊕ Fin n) : ℕ :=
  ((vertexEquiv e n) v).val

omit [Fintype Roots] [DecidableEq Roots] in
@[simp] theorem numericVertex_root (e : Fin q ≃ Roots) (n : ℕ) (r : Roots) :
    numericVertex e n (.inl r) = (e.symm r).val := rfl

omit [Fintype Roots] [DecidableEq Roots] in
@[simp] theorem numericVertex_data (e : Fin q ≃ Roots) (n : ℕ) (d : Fin n) :
    numericVertex e n (.inr d) = q+d.val := rfl

def graph (e : Fin q ≃ Roots) (c : Code) : RGraph (Roots ⊕ Fin c.1) 3 :=
  (Uniform.decode 3 (ordinary q c)).pullback (vertexEquiv e c.1).toEmbedding

theorem edge_iff (e : Fin q ≃ Roots) (c : Code)
    (s : Finset (Roots ⊕ Fin c.1)) (w : List ℕ) (hw : w.length = 3)
    (hs : s.image (numericVertex e c.1) = w.toFinset) :
    Uniform.Edge 3 (ordinary q c) w ↔ s ∈ (graph e c).edges := by
  change s.image (fun x => ((vertexEquiv e c.1) x).val) = w.toFinset at hs
  have hv : (s.map (vertexEquiv e c.1).toEmbedding).image Fin.val = w.toFinset := by
    simpa only [Finset.map_eq_image, Finset.image_image, Function.comp_def,
      Equiv.toEmbedding_apply] using hs
  have hh := Uniform.edge_iff_of_image 3 (ordinary q c)
    (s.map (vertexEquiv e c.1).toEmbedding) w hw hv
  rw [graph, RGraph.mem_pullback]
  constructor
  · intro h
    have hm := hh.mp h
    refine ⟨?_, hm⟩
    simpa only [Finset.card_map] using (Uniform.decode 3 (ordinary q c)).uniform _ hm
  · exact fun h => hh.mpr h.2

theorem graph_eq_pullback (e : Fin q ≃ Roots) (c : Code) :
    graph e c = (decode q c).pullback
      (RootedRootRelabel.vertexEquiv e.symm (Fin c.1)).toEmbedding := by
  apply RGraph.ext
  ext s
  simp only [graph, decode, RGraph.mem_pullback]
  rw [Finset.card_map]
  have heq : (s.map (RootedRootRelabel.vertexEquiv e.symm (Fin c.1)).toEmbedding).map
      (RootedPatternCodes.vertexEquiv q c.1).toEmbedding = s.map (vertexEquiv e c.1).toEmbedding := by
    rw [Finset.map_map]
    rfl
  rw [heq]
  tauto

theorem graph_to_decode (e : Fin q ≃ Roots) (c : Code) :
    (graph e c).IsHom (decode q c) (RootedRootRelabel.vertexEquiv e.symm (Fin c.1)) := by
  rw [graph_eq_pullback]
  exact (decode q c).pullback_isHom _

theorem decode_to_graph (e : Fin q ≃ Roots) (c : Code) :
    (decode q c).IsHom (graph e c) (RootedRootRelabel.vertexEquiv e (Fin c.1)) := by
  rw [graph_eq_pullback]
  exact ((decode q c).pullback_equiv_inverse
    (RootedRootRelabel.vertexEquiv e.symm (Fin c.1))).isHom

theorem realizes_iff (e : Fin q ≃ Roots) (c : Code)
    (A : RootedGraphPatterns.Packed Roots) :
    RootedGraphPatterns.Realizes (RootedRootRelabel.pattern e A) (decode q c) ↔
      RootedGraphPatterns.Realizes A (graph e c) := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨f,?_⟩
    have hh := (decode_to_graph e c).comp
      (hf.comp (A.2.pullback_equiv_inverse
        (RootedRootRelabel.vertexEquiv e (Fin A.1))).isHom)
    have heq : RootedRootRelabel.vertexEquiv e (Fin c.1) ∘ Sum.map id f ∘
        (RootedRootRelabel.vertexEquiv e (Fin A.1)).symm = Sum.map id f := by
      funext x
      cases x <;> simp [RootedRootRelabel.vertexEquiv, Function.comp_def]
    rwa [heq] at hh
  · rintro ⟨f,hf⟩
    refine ⟨f,?_⟩
    have hh := (graph_to_decode e c).comp
      (hf.comp (A.2.pullback_isHom (RootedRootRelabel.vertexEquiv e (Fin A.1)).toEmbedding))
    have heq : RootedRootRelabel.vertexEquiv e.symm (Fin c.1) ∘ Sum.map id f ∘
        (RootedRootRelabel.vertexEquiv e (Fin A.1)).toEmbedding = Sum.map id f := by
      funext x
      cases x <;> simp [RootedRootRelabel.vertexEquiv, Function.comp_def]
    rwa [heq] at hh

theorem free_iff (e : Fin q ≃ Roots) (c : Code)
    (F : Finset (RootedGraphPatterns.Packed Roots)) :
    RootedGraphPatterns.Free (RootedRootRelabel.family e F) (decode q c) ↔
      RootedGraphPatterns.Free F (graph e c) := by
  constructor
  · intro h A hA hh
    exact h (RootedRootRelabel.pattern e A) (Finset.mem_image.mpr ⟨A,hA,rfl⟩)
      ((realizes_iff e c A).mpr hh)
  · intro h B hB hh
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hB
    exact h A hA ((realizes_iff e c A).mp hh)

end TuranUniversality.Effective.RootedNumberedGraph
