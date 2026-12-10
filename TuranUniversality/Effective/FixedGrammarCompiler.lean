module

public import TuranUniversality.Effective.RootedInnerCodes

@[expose] public section

/-! # A genuine primitive-recursive ordinary compiler for every fixed grammar

The inner forbidden three-graph varies as an arbitrary numeric graph code.
The finite code table, payload kind, block map and complete supplied grammar
are fixed constants. Root numbering and the total inner obstruction agree
exactly with `RootedStrictComplete.ordinaryFamily`.

A varying machine input-prefix grammar is not asserted to be fixed here;
its additional primitive-recursive front end remains a separate task.
-/

namespace TuranUniversality.Effective.RootedPatternCodes

open StructuralThree

set_option backward.isDefEq.respectTransparency false

universe u v w
variable {Roots : Type u} [Fintype Roots] [DecidableEq Roots]

omit [Fintype Roots] in
theorem innerGraph_relabel {q n : ℕ} (e : Fin q ≃ Roots) (P : RGraph (Fin n) 3) :
    (RootedInnerObstructions.graph (Roots := Roots) P).pullback
      (RootedRootRelabel.vertexEquiv e (Fin n)).toEmbedding =
        RootedInnerObstructions.graph (Roots := Fin q) P := by
  apply RGraph.ext
  ext s
  rw [RGraph.mem_pullback]
  have him (d : Finset (Fin n)) :
      (d.image (Sum.inr : Fin n → Fin q ⊕ Fin n)).map
        (RootedRootRelabel.vertexEquiv e (Fin n)).toEmbedding =
          d.image (Sum.inr : Fin n → Roots ⊕ Fin n) := by
    rw [Finset.map_eq_image, Finset.image_image]
    rfl
  constructor
  · rintro ⟨_, hs⟩
    obtain ⟨d, hd, hds⟩ := Finset.mem_image.mp hs
    have hsd : s = d.image Sum.inr := by
      apply Finset.map_injective (RootedRootRelabel.vertexEquiv e (Fin n)).toEmbedding
      rw [him]
      exact hds.symm
    exact Finset.mem_image.mpr ⟨d, hd, hsd.symm⟩
  · intro hs
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hs
    refine ⟨?_, ?_⟩
    · rw [Finset.card_image_of_injective _ Sum.inr_injective]
      exact P.uniform d hd
    · rw [him]
      exact Finset.mem_image.mpr ⟨d, hd, rfl⟩

theorem innerCompile_relabel {q n : ℕ} (e : Fin q ≃ Roots) (P : RGraph (Fin n) 3) :
    RootedRootRelabel.pattern e (RootedInnerObstructions.compile (Roots := Roots) P) =
      RootedInnerObstructions.compile (Roots := Fin q) P := by
  have hq : Fintype.card Roots = q := by simpa only [Fintype.card_fin] using (Fintype.card_congr e).symm
  unfold RootedInnerObstructions.compile
  simp only [hq, Fintype.card_fin]
  split_ifs
  · change (⟨0, (RGraph.empty (Roots ⊕ Fin 0) 3).pullback
      (RootedRootRelabel.vertexEquiv e (Fin 0)).toEmbedding⟩ : RootedGraphPatterns.Packed (Fin q)) =
        ⟨0, RGraph.empty (Fin q ⊕ Fin 0) 3⟩
    congr 1
    apply RGraph.ext
    ext s
    simp [RGraph.mem_pullback, RGraph.empty]
  · change (⟨n, (RootedInnerObstructions.graph (Roots := Roots) P).pullback
      (RootedRootRelabel.vertexEquiv e (Fin n)).toEmbedding⟩ : RootedGraphPatterns.Packed (Fin q)) =
        ⟨n, RootedInnerObstructions.graph (Roots := Fin q) P⟩
    rw [innerGraph_relabel]

theorem innerFamily_relabel {q n : ℕ} (e : Fin q ≃ Roots) (P : RGraph (Fin n) 3) :
    RootedRootRelabel.family e (RootedInnerObstructions.family (Roots := Roots) P) =
      RootedInnerObstructions.family (Roots := Fin q) P := by
  simp [RootedRootRelabel.family, RootedInnerObstructions.family, innerCompile_relabel]

variable {Kind : Type v} {Block : Type w}
  [Fintype Kind] [DecidableEq Kind] [DecidableEq Block]

noncomputable def fixedGrammarCodes {q : ℕ} (e : Fin q ≃ Roots)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (DecodedGuardedPatterns.Pattern Kind Block)) : List Code :=
  numberedCodes e (RootedPatternFlattening.flattenFamily
    (RootedGuardedCompiler.family E payload block (RootedStrictComplete.separated L)))

theorem family_fixedGrammarCodes {q : ℕ} (e : Fin q ≃ Roots)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (DecodedGuardedPatterns.Pattern Kind Block)) (c : Code) :
    family q (completeCodes q c (fixedGrammarCodes e E payload block L)) =
      RootedRootRelabel.family e
        (RootedStrictComplete.rootedFamily (Uniform.decode 3 c) E payload block L) := by
  rw [family_completeCodes, fixedGrammarCodes, numberedCodes, family_encodeFamily]
  unfold RootedStrictComplete.rootedFamily RootedCompleteCompiler.family
  rw [← innerFamily_relabel e (Uniform.decode 3 c)]
  exact (Finset.image_union _ _).symm

noncomputable def fixedGrammarCompiler {q : ℕ} (e : Fin q ≃ Roots)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (DecodedGuardedPatterns.Pattern Kind Block)) (c : Code) : List Code :=
  compiler q (completeCodes q c (fixedGrammarCodes e E payload block L))

/-- No primitive-recursiveness assumption is supplied: the only varying
input is the complete numeric inner graph, and every search is explicit. -/
theorem fixedGrammarCompiler_primrec {q : ℕ} (e : Fin q ≃ Roots)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (DecodedGuardedPatterns.Pattern Kind Block)) :
    Primrec (fixedGrammarCompiler e E payload block L) :=
  compiler_primrec.comp (Primrec.const q)
    (Primrec.list_cons.comp (inner_primrec.comp (Primrec.const q) Primrec.id)
      (Primrec.const (fixedGrammarCodes e E payload block L)))

theorem fixedGrammarCompiler_decode {q : ℕ} (e : Fin q ≃ Roots)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (DecodedGuardedPatterns.Pattern Kind Block)) (c : Code) :
    Uniform.decodeFamily 3 (fixedGrammarCompiler e E payload block L c) =
      RootedStrictComplete.ordinaryFamily (Uniform.decode 3 c) E payload block L := by
  rw [fixedGrammarCompiler, compiler_decode, family_fixedGrammarCodes,
    RootedRootRelabel.cutoff_eq, RootedRootRelabel.ordinaryFamily_eq]
  rfl

end TuranUniversality.Effective.RootedPatternCodes
