module

public import TuranUniversality.Effective.RootedPatternEncoding

@[expose] public section

/-! # Primitive-recursive codes for the complete inner obstruction

Every source vertex remains a data vertex, including isolates. The edgeless
source with a nonempty root carrier uses the actual zero-data obstruction
of `RootedInnerObstructions.compile`. Thus the algorithm covers all numeric
graph inputs, with no promise of a nonempty forbidden edge set.
-/

namespace TuranUniversality.Effective.RootedPatternCodes

open StructuralThree

set_option backward.isDefEq.respectTransparency false

def validRows (c : Code) : List (List ℕ) :=
  (Uniform.allRows 3 c.1).filter (Uniform.Edge 3 c)

def shiftRow (q : ℕ) (w : List ℕ) : List ℕ := w.map (q + ·)

def innerDirect (q : ℕ) (c : Code) : Code := (c.1, (validRows c).map (shiftRow q))

theorem validRows_primrec : Primrec validRows := by
  have hp : PrimrecRel (fun c : Code => Uniform.Edge 3 c) :=
    Uniform.edge_primrec.comp (Primrec.pair (Primrec.const 3) Primrec.fst) Primrec.snd
  exact (filter_primrec hp).comp Primrec.id
    (Uniform.allRows_primrec.comp (Primrec.const 3) Primrec.fst)

theorem shiftRow_primrec : Primrec₂ shiftRow :=
  Primrec.list_map Primrec.snd
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂

theorem innerDirect_primrec : Primrec₂ innerDirect :=
  Primrec.pair (Primrec.fst.comp Primrec.snd)
    (Primrec.list_map (validRows_primrec.comp Primrec.snd)
      (shiftRow_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)

theorem inr_numeric_image (q n : ℕ) (d : Finset (Fin n)) (w : List ℕ)
    (hd : d.image Fin.val = w.toFinset) :
    ((d.image (Sum.inr : Fin n → Fin q ⊕ Fin n)).map (vertexEquiv q n).toEmbedding).image
      Fin.val = (shiftRow q w).toFinset := by
  rw [Finset.map_eq_image, Finset.image_image, Finset.image_image,
    shiftRow, Uniform.list_map_toFinset, ← hd, Finset.image_image]
  rfl

theorem decode_innerDirect (q : ℕ) (c : Code) :
    decode q (innerDirect q c) = RootedInnerObstructions.graph (Uniform.decode 3 c) := by
  apply RGraph.ext
  ext s
  change s ∈ ((Uniform.decode 3 (ordinary q (innerDirect q c))).pullback
    (vertexEquiv q c.1).toEmbedding).edges ↔
      s ∈ (RootedInnerObstructions.graph (Roots := Fin q) (Uniform.decode 3 c)).edges
  rw [RGraph.mem_pullback]
  constructor
  · rintro ⟨_, hs⟩
    obtain ⟨_, t, ht, _, hst⟩ := (Uniform.mem_decode _ _ _).mp hs
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
    have hwedge : Uniform.Edge 3 c w := of_decide_eq_true (List.mem_filter.mp hw).2
    let d := Uniform.rowSet c.1 w
    have hd := Uniform.edge_rowSet 3 c w hwedge
    have him := inr_numeric_image q c.1 d w (Uniform.rowSet_image _ _ hwedge.1.2.2)
    have hsd : s = d.image Sum.inr :=
      Finset.map_injective (vertexEquiv q c.1).toEmbedding
        (Finset.image_injective Fin.val_injective (hst.trans him.symm))
    exact Finset.mem_image.mpr ⟨d, hd, hsd.symm⟩
  · intro hs
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hs
    have hc : (d.image (Sum.inr : Fin c.1 → Fin q ⊕ Fin c.1)).card = 3 := by
      rw [Finset.card_image_of_injective _ Sum.inr_injective]
      exact (Uniform.decode 3 c).uniform d hd
    refine ⟨hc, (Uniform.mem_decode _ _ _).mpr ⟨by simpa only [Finset.card_map] using hc, ?_⟩⟩
    let w := d.toList.map Fin.val
    have hwedge : Uniform.Edge 3 c w := Uniform.edge_canonical 3 c d hd
    have hw : w ∈ validRows c := List.mem_filter.mpr
      ⟨(Uniform.mem_allRows _ _ _).mpr ⟨hwedge.1.1, hwedge.1.2.2⟩, decide_eq_true hwedge⟩
    refine ⟨shiftRow q w, List.mem_map.mpr ⟨w, hw, rfl⟩,
      by simp [shiftRow, hwedge.1.1], inr_numeric_image q c.1 d w ?_⟩
    rw [Uniform.list_map_toFinset]
    simp

theorem packed_innerDirect (q : ℕ) (c : Code) :
    packed q (innerDirect q c) = RootedInnerObstructions.direct (Roots := Fin q) (Uniform.decode 3 c) := by
  change (⟨c.1, decode q (innerDirect q c)⟩ : RootedGraphPatterns.Packed (Fin q)) =
    ⟨c.1, RootedInnerObstructions.graph (Uniform.decode 3 c)⟩
  rw [decode_innerDirect]

theorem packed_empty (q : ℕ) :
    packed q (0, []) = RootedInnerObstructions.universal (Roots := Fin q) := by
  have hg : decode q (0, []) = RGraph.empty (Fin q ⊕ Fin 0) 3 := by
    apply RGraph.ext
    ext s
    change s ∈ ((Uniform.decode 3 (q, [])).pullback (vertexEquiv q 0).toEmbedding).edges ↔
      s ∈ (∅ : Finset (Finset (Fin q ⊕ Fin 0)))
    rw [RGraph.mem_pullback, Uniform.mem_decode]
    simp
  change (⟨0, decode q (0, [])⟩ : RootedGraphPatterns.Packed (Fin q)) =
    ⟨0, RGraph.empty (Fin q ⊕ Fin 0) 3⟩
  rw [hg]

def inner (q : ℕ) (c : Code) : Code :=
  if Uniform.Edgeless 3 c ∧ 0 < q then (0, []) else innerDirect q c

theorem inner_primrec : Primrec₂ inner :=
  Primrec.ite
    ((Uniform.edgeless_primrec.comp (Primrec.const 3) Primrec.snd).and
      (Primrec.nat_lt.comp (Primrec.const 0) Primrec.fst))
    (Primrec.const (0, [])) innerDirect_primrec

/-- Exact agreement with the total semantic inner compiler. -/
theorem packed_inner (q : ℕ) (c : Code) :
    packed q (inner q c) = RootedInnerObstructions.compile (Roots := Fin q) (Uniform.decode 3 c) := by
  unfold inner RootedInnerObstructions.compile
  simp only [Uniform.edgeless_iff, Fintype.card_fin]
  split_ifs
  · exact packed_empty q
  · exact packed_innerDirect q c

def completeCodes (q : ℕ) (innerGraph : Code) (grammarCodes : List Code) : List Code :=
  inner q innerGraph :: grammarCodes

theorem completeCodes_primrec :
    Primrec (fun p : ℕ × Code × List Code => completeCodes p.1 p.2.1 p.2.2) :=
  Primrec.list_cons.comp (inner_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)

theorem family_completeCodes (q : ℕ) (c : Code) (cs : List Code) :
    family q (completeCodes q c cs) =
      RootedInnerObstructions.family (Roots := Fin q) (Uniform.decode 3 c) ∪ family q cs := by
  simp [family, completeCodes, packed_inner, RootedInnerObstructions.family]

end TuranUniversality.Effective.RootedPatternCodes
