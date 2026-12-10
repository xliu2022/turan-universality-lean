module

public import TuranUniversality.StructuralThree.RootedStrictCompiler
public import TuranUniversality.StructuralThree.RootedCompleteDensity
public import TuranUniversality.StructuralThree.RootedFreeReduction

@[expose] public section

/-! # Complete and ordinary compilation with exact strict rule semantics

The complete graph compiler expands compatible identifications of logical
roles. A finite list that already uses the strict `CoreGuarded` semantics
must therefore make its inequalities explicit. This adapter retains the
exact original list, including matching forks, through complete rooted and
ordinary compilation and through the actual weighted density identity.
-/

namespace TuranUniversality.StructuralThree.RootedStrictComplete

open DecodedGuardedPatterns DecodedIdentifications DecodedIdentificationFamilies RootedGraphSplit

universe u v w t
variable {Roots : Type u} {Kind : Type v} {Block : Type w} {Data : Type t}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kind] [DecidableEq Kind]
  [DecidableEq Block]

def separated (L : Finset (Pattern Kind Block)) : Finset (Pattern Kind Block) :=
  L.image separateAll

omit [Fintype Kind] in
theorem positive_separated (L : Finset (Pattern Kind Block))
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q) :
    ∀ Q ∈ separated L, DecodedPositiveCertificates.Positive Q :=
  RootedStrictCompiler.positive_separated L hpos

omit [Fintype Kind] in
theorem separated_count_le (L : Finset (Pattern Kind Block)) (N : ℕ)
    (hN : ∀ Q ∈ L, Q.count ≤ N) (Q : Pattern Kind Block) (hQ : Q ∈ separated L) :
    Q.count ≤ N := by
  obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hQ
  exact hN P hP

omit [Fintype Kind] in
theorem separated_atoms_le (L : Finset (Pattern Kind Block)) (N M : ℕ)
    (hN : ∀ Q ∈ L, Q.count ≤ N) (hM : ∀ Q ∈ L, Q.atoms.card ≤ M)
    (Q : Pattern Kind Block) (hQ : Q ∈ separated L) : Q.atoms.card ≤ M + N ^ 2 := by
  obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hQ
  exact (separateAll_atoms_card_le P).trans
    (Nat.add_le_add (hM P hP) (pow_le_pow_left' (hN P hP) 2))

variable [DecidableEq Data]

omit [Fintype Roots] in
theorem free_expanded_separated_iff (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (L : Finset (Pattern Kind Block))
    (G I : RGraph (Roots ⊕ Data) 3) :
    Free E block (expand (separated L)) G I ↔ Free E block L G I := by
  rw [← weakFree_iff_expand]
  exact RootedStrictCompiler.weakFree_separated_iff E block L G I

omit [Fintype Roots] in
theorem semantic_iff {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G I : RGraph (Roots ⊕ Data) 3) (U : Finset Data) :
    DecodedModelNormalization.IsModel P E payload block (expand (separated L)) G I U ↔
      DecodedModelNormalization.IsModel P E payload block L G I U := by
  constructor
  · intro h
    exact ⟨h.endpoint, (free_expanded_separated_iff E block L G I).mp h.rules, h.code_legal⟩
  · intro h
    exact ⟨h.endpoint, (free_expanded_separated_iff E block L G I).mpr h.rules, h.code_legal⟩

def rootedFamily {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) : Finset (RootedGraphPatterns.Packed Roots) :=
  RootedCompleteCompiler.family P E payload block (separated L)

def ordinaryFamily {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) : Finset (FiniteGraph 3) :=
  RootedCompleteCanonical.family P E payload block (separated L)

/-- Complete graph avoidance has exactly the strict original semantics,
with no additional identifications introduced by compilation. -/
theorem model_iff {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (H : RGraph (Roots ⊕ Data) 3)
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q) :
    RootedGraphPatterns.Free (rootedFamily P E payload block L) H ↔
      DecodedModelNormalization.IsModel P E payload block L
        (outer H) (inner H) (endpointData H) := by
  rw [rootedFamily, RootedCompleteCompiler.model_iff P E payload block (separated L) H
    (positive_separated L hpos), semantic_iff]

theorem rootedFamily_order_le {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (N M : ℕ)
    (hN : ∀ Q ∈ L, Q.count ≤ N) (hM : ∀ Q ∈ L, Q.atoms.card ≤ M)
    (A : RootedGraphPatterns.Packed Roots) (hA : A ∈ rootedFamily P E payload block L) :
    RootedGraphPatterns.order A ≤ Fintype.card Roots + max n (max 6 (N + 2 * (M + N ^ 2))) :=
  RootedCompleteCompiler.family_order_le P E payload block (separated L) N (M + N ^ 2)
    (separated_count_le L N hN) (separated_atoms_le L N M hN hM) A hA

/-- The values are taken over actual models of the original strict list. -/
def weightedValues {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) : Set ℝ :=
  insert 0 {z | ∃ (m : ℕ) (H : RGraph (Roots ⊕ Fin m) 3) (x : Roots ⊕ Fin m → ℝ),
    DecodedModelNormalization.IsModel P E payload block L
      (outer H) (inner H) (endpointData H) ∧ ProbabilityWeights x ∧ z = H.edgePolynomial x}

theorem weightedValues_eq {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) :
    weightedValues P E payload block L =
      RootedCompleteDensity.modelWeightedValues P E payload block (separated L) := by
  ext z
  simp only [weightedValues, RootedCompleteDensity.modelWeightedValues, semantic_iff]

/-- Ordinary density is the supremum of the original strict legal models. -/
theorem density_eq {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q) :
    familyTuranDensity (ordinaryFamily P E payload block L) =
      6 * sSup (weightedValues P E payload block L) := by
  rw [ordinaryFamily, RootedCompleteDensity.density_eq P E payload block (separated L)
    (positive_separated L hpos), weightedValues_eq]
  rfl

/-- Strict density excess has an actual finite complete model of the original list. -/
theorem lt_density_iff {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (b : ℝ) (hb : 0 ≤ b) :
    6 * b < familyTuranDensity (ordinaryFamily P E payload block L) ↔
      ∃ (m : ℕ) (H : RGraph (Roots ⊕ Fin m) 3) (x : Roots ⊕ Fin m → ℝ),
        DecodedModelNormalization.IsModel P E payload block L
          (outer H) (inner H) (endpointData H) ∧
        ProbabilityWeights x ∧ b < H.edgePolynomial x := by
  rw [ordinaryFamily, RootedCompleteDensity.lt_density_iff_exists_model P E payload block
    (separated L) (positive_separated L hpos) b hb]
  simp only [semantic_iff]

end TuranUniversality.StructuralThree.RootedStrictComplete
