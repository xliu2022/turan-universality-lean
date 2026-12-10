module

public import TuranUniversality.Effective.RootedCanonicalCompiler
public import TuranUniversality.StructuralThree.RootedRootRelabel
public import TuranUniversality.StructuralThree.RootedStrictComplete

@[expose] public section

/-! # Encoding existing rooted families for the actual numeric backend

The output decoding is exactly the existing `RootedStrictComplete.ordinaryFamily`.
This separates the already proved primitive-recursive root-elimination
backend from the remaining task of generating machine-dependent rooted
pattern codes primitively recursively. Encoding an arbitrary semantic
finite family by itself does not assert that a varying family is primitive
recursive.
-/

namespace TuranUniversality.Effective.RootedPatternCodes

open StructuralThree

set_option backward.isDefEq.respectTransparency false

def encode {q n : ℕ} (G : RGraph (Fin q ⊕ Fin n) 3) : Code :=
  (n, (Uniform.encode (G.pullback (vertexEquiv q n).symm.toEmbedding)).2)

theorem ordinary_encode {q n : ℕ} (G : RGraph (Fin q ⊕ Fin n) 3) :
    Uniform.decode 3 (ordinary q (encode G)) =
      G.pullback (vertexEquiv q n).symm.toEmbedding := by
  exact Uniform.decode_encode (G.pullback (vertexEquiv q n).symm.toEmbedding)

@[simp] theorem decode_encode {q n : ℕ} (G : RGraph (Fin q ⊕ Fin n) 3) :
    decode q (encode G) = G := by
  unfold decode
  change (Uniform.decode 3 (ordinary q (encode G))).pullback
    (vertexEquiv q n).toEmbedding = G
  rw [ordinary_encode]
  apply RGraph.ext
  ext s
  rw [RGraph.mem_pullback, RGraph.mem_pullback]
  have hmap : (s.map (vertexEquiv q n).toEmbedding).map
      (vertexEquiv q n).symm.toEmbedding = s := by
    rw [Finset.map_eq_image, Finset.map_eq_image, Finset.image_image]
    change s.image (fun x => (vertexEquiv q n).symm (vertexEquiv q n x)) = s
    simp
  simp only [Finset.card_map, hmap]
  constructor
  · exact fun h => h.2.2
  · exact fun hs => ⟨G.uniform s hs, G.uniform s hs, hs⟩

def encodePacked {q : ℕ} (A : RootedGraphPatterns.Packed (Fin q)) : Code := encode A.2

@[simp] theorem packed_encodePacked {q : ℕ} (A : RootedGraphPatterns.Packed (Fin q)) :
    packed q (encodePacked A) = A := by
  rcases A with ⟨n, G⟩
  change (⟨n, decode q (encode G)⟩ : RootedGraphPatterns.Packed (Fin q)) = ⟨n, G⟩
  rw [decode_encode]

noncomputable def encodeFamily {q : ℕ} (F : Finset (RootedGraphPatterns.Packed (Fin q))) : List Code :=
  F.toList.map encodePacked

@[simp] theorem family_encodeFamily {q : ℕ} (F : Finset (RootedGraphPatterns.Packed (Fin q))) :
    family q (encodeFamily F) = F := by
  ext A
  rw [mem_family]
  constructor
  · rintro ⟨c, hc, hcA⟩
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hc
    rw [packed_encodePacked] at hcA
    exact hcA ▸ (Finset.mem_toList.mp hB)
  · intro hA
    exact ⟨encodePacked A, List.mem_map.mpr ⟨A, Finset.mem_toList.mpr hA, rfl⟩,
      packed_encodePacked A⟩

theorem compiler_encodeFamily {q : ℕ} (F : Finset (RootedGraphPatterns.Packed (Fin q))) :
    Uniform.decodeFamily 3 (compiler q (encodeFamily F)) =
      RootedCanonicalFamily.family F (RootedCanonicalFamily.cutoff F) := by
  rw [compiler_decode, family_encodeFamily]

section ArbitraryRoots

universe u v w
variable {Roots : Type u} [Fintype Roots] [DecidableEq Roots]

/-- Root numbering changes only distinguished labels, and preserves all
ordinary vertices and isolated data positions. -/
noncomputable def numberedCodes {q : ℕ} (e : Fin q ≃ Roots)
    (F : Finset (RootedGraphPatterns.Packed Roots)) : List Code :=
  encodeFamily (RootedRootRelabel.family e F)

theorem compiler_numberedCodes {q : ℕ} (e : Fin q ≃ Roots)
    (F : Finset (RootedGraphPatterns.Packed Roots)) :
    Uniform.decodeFamily 3 (compiler q (numberedCodes e F)) =
      RootedCanonicalFamily.family F (RootedCanonicalFamily.cutoff F) := by
  rw [numberedCodes, compiler_encodeFamily, RootedRootRelabel.cutoff_eq,
    RootedRootRelabel.ordinaryFamily_eq]

variable {Kind : Type v} {Block : Type w}
  [Fintype Kind] [DecidableEq Kind] [DecidableEq Block]

noncomputable def strictCodes {q n : ℕ} (e : Fin q ≃ Roots) (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (DecodedGuardedPatterns.Pattern Kind Block)) : List Code :=
  numberedCodes e (RootedStrictComplete.rootedFamily P E payload block L)

/-- The numeric backend has exactly the output family used in the actual
ordinary density, normalization and machine-readback theorems. -/
theorem compiler_strictCodes {q n : ℕ} (e : Fin q ≃ Roots) (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (DecodedGuardedPatterns.Pattern Kind Block)) :
    Uniform.decodeFamily 3 (compiler q (strictCodes e P E payload block L)) =
      RootedStrictComplete.ordinaryFamily P E payload block L := by
  exact compiler_numberedCodes e (RootedStrictComplete.rootedFamily P E payload block L)

end ArbitraryRoots

end TuranUniversality.Effective.RootedPatternCodes
