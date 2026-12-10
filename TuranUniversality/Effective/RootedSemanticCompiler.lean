module

public import TuranUniversality.Effective.RootedPatternEncoding
public import TuranUniversality.StructuralThree.RootedCanonicalDensity

/-!
# Bounded semantic replacement of a rooted forbidden catalogue

Enumerate all bounded rooted graphs which fail the exact finite legality
test.  This enlarged catalogue contains the original obstructions and has
exactly the same rooted avoidance class.  Its ordinary compiler has a
provably larger sufficient cutoff, contains the old ordinary family, has
the same density, and retains every canonical finite approximant.

The generic primitive-recursion theorem concerns the explicit finite
enumeration. An application must prove primitive recursion of its actual
finite legality test and an actual witness-size bound.
-/

@[expose] public section

namespace TuranUniversality.Effective.RootedSemanticCompiler

open StructuralThree RootedPatternCodes

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000

def codesAt (q n : ℕ) : List Code :=
  (Uniform.graphCodes 3 (q+n)).map fun c => (n, c.2)

def boundedCodes (q N : ℕ) : List Code :=
  (List.range (N+1)).flatMap fun n => codesAt q n

theorem codesAt_primrec : Primrec₂ codesAt :=
  Primrec.list_map (Uniform.graphCodes_primrec.comp (Primrec.const 3)
    (Primrec.nat_add.comp Primrec.fst Primrec.snd))
    (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)).to₂

theorem boundedCodes_primrec : Primrec₂ boundedCodes :=
  Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd))
    (codesAt_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂

theorem encode_mem_codesAt {q n : ℕ} (G : RGraph (Fin q ⊕ Fin n) 3) :
    RootedPatternCodes.encode G ∈ codesAt q n := by
  refine List.mem_map.mpr ⟨Uniform.encode (G.pullback (vertexEquiv q n).symm.toEmbedding), ?_, rfl⟩
  exact Uniform.encode_mem_graphCodes ⟨q+n, G.pullback (vertexEquiv q n).symm.toEmbedding⟩

theorem encode_mem_boundedCodes {q n : ℕ} (G : RGraph (Fin q ⊕ Fin n) 3)
    (N : ℕ) (hn : n ≤ N) : RootedPatternCodes.encode G ∈ boundedCodes q N :=
  List.mem_flatMap.mpr ⟨n, List.mem_range.mpr (by omega), encode_mem_codesAt G⟩

def badCodes (q N : ℕ) (legal : Code → Bool) : List Code :=
  (boundedCodes q N).filter fun c => legal c = false

theorem badCodes_primrec {A : Type} [Primcodable A]
    {q N : A → ℕ} {legal : A → Code → Bool}
    (hq : Primrec q) (hN : Primrec N) (hlegal : Primrec₂ legal) :
    Primrec (fun a => badCodes (q a) (N a) (legal a)) := by
  have hc : PrimrecRel (fun a c => legal a c = false) :=
    Primrec.eq.comp (hlegal.comp Primrec.fst Primrec.snd) (Primrec.const false)
  exact (filter_primrec hc).comp Primrec.id (boundedCodes_primrec.comp hq hN)

def output (q N : ℕ) (legal : Code → Bool) : List Code :=
  RootedPatternCodes.compiler q (badCodes q N legal)

theorem output_primrec {A : Type} [Primcodable A]
    {q N : A → ℕ} {legal : A → Code → Bool}
    (hq : Primrec q) (hN : Primrec N) (hlegal : Primrec₂ legal) :
    Primrec (fun a => output (q a) (N a) (legal a)) :=
  RootedPatternCodes.compiler_primrec.comp hq (badCodes_primrec hq hN hlegal)

section Semantics

variable {q N : ℕ} (F : Finset (RootedGraphPatterns.Packed (Fin q)))
  (legal : Code → Bool)
  (hlegal : ∀ c, legal c = true ↔ RootedGraphPatterns.Free F (decode q c))
  (hbound : ∀ A ∈ F, A.1 ≤ N)

local notation "K" => RootedPatternCodes.family q (badCodes q N legal)

include hlegal hbound in
theorem original_subset : F ⊆ K := by
  intro A hA
  refine (RootedPatternCodes.mem_family q _ A).mpr
    ⟨encodePacked A, List.mem_filter.mpr ⟨encode_mem_boundedCodes A.2 N (hbound A hA), ?_⟩,
      packed_encodePacked A⟩
  apply decide_eq_true
  apply Bool.eq_false_iff.mpr
  intro hc
  have hfree := (hlegal (encodePacked A)).mp hc
  have hdecode : decode q (encodePacked A) = A.2 := decode_encode A.2
  rw [hdecode] at hfree
  apply hfree A hA
  refine ⟨id, ?_⟩
  intro e he
  simpa using he

include hlegal hbound in
theorem free_iff {V : Type*} [DecidableEq V] (H : RGraph (Fin q ⊕ V) 3) :
    RootedGraphPatterns.Free K H ↔ RootedGraphPatterns.Free F H := by
  constructor
  · exact RootedGraphPatterns.free_of_subset F K H (original_subset F legal hlegal hbound)
  · intro hF A hA hreal
    obtain ⟨c, hc, rfl⟩ := (RootedPatternCodes.mem_family q _ A).mp hA
    have hbad : legal c = false := of_decide_eq_true (List.mem_filter.mp hc).2
    obtain ⟨f, hf⟩ := hreal
    have h := RootedGraphPatterns.free_of_hom F (decode q c) H f hf hF
    have htrue := (hlegal c).mpr h
    simp [hbad] at htrue

include hlegal hbound in
theorem admits_iff {V : Type*} [Fintype V] [DecidableEq V] (G : RGraph V 3) :
    PartialRootedPresentations.Admits K G ↔ PartialRootedPresentations.Admits F G := by
  rw [PartialRootedPresentations.admits_iff, PartialRootedPresentations.admits_iff]
  exact exists_congr fun μ => free_iff F legal hlegal hbound _

include hlegal hbound in
theorem canonical_iff {V : Type*} [DecidableEq V] (G : RGraph V 3) :
    RootedCanonicalClass.Canonical K G ↔ RootedCanonicalClass.Canonical F G := by
  unfold RootedCanonicalClass.Canonical
  exact exists_congr fun D => and_congr (admits_iff F legal hlegal hbound D.2) Iff.rfl

include hlegal hbound in
theorem cutoff_ge : RootedCanonicalFamily.cutoff F ≤ RootedCanonicalFamily.cutoff K := by
  apply RootedCanonicalFamily.extensionOrder_mono
  apply OrdinaryRootElimination.witnessBound_mono
  exact Finset.sup_mono (original_subset F legal hlegal hbound)

include hlegal hbound in
/-- Exact output identification at the new effective cutoff, with the
original canonical predicate retained verbatim. -/
theorem output_decode : Uniform.decodeFamily 3 (output q N legal) =
    RootedCanonicalFamily.family F (RootedCanonicalFamily.cutoff K) := by
  rw [output, RootedPatternCodes.compiler_decode]
  ext D
  simp only [RootedCanonicalFamily.mem_family, canonical_iff F legal hlegal hbound]

include hlegal hbound in
/-- Every old ordinary obstruction remains in the effective output. -/
theorem ordinary_subset :
    RootedCanonicalFamily.family F (RootedCanonicalFamily.cutoff F) ⊆
      Uniform.decodeFamily 3 (output q N legal) := by
  rw [output_decode F legal hlegal hbound]
  exact RootedCanonicalFamily.family_mono F (cutoff_ge F legal hlegal hbound)

include hlegal hbound in
theorem density_eq : familyTuranDensity (Uniform.decodeFamily 3 (output q N legal)) =
    familyTuranDensity (RootedCanonicalFamily.family F (RootedCanonicalFamily.cutoff F)) := by
  rw [output_decode F legal hlegal hbound]
  exact RootedCanonicalDensity.density_independent_cutoff F _ _
    (cutoff_ge F legal hlegal hbound) le_rfl

include hlegal hbound in
/-- All actual canonical approximants remain hom-free, even though the
ordinary output has been enlarged at its explicitly sufficient cutoff. -/
theorem canonical_homFree {V : Type*} [DecidableEq V] (G : RGraph V 3)
    (hG : RootedCanonicalClass.Canonical F G) :
    familyHomFree (Uniform.decodeFamily 3 (output q N legal)) G := by
  rw [output_decode F legal hlegal hbound]
  exact RootedCanonicalFamily.canonical_familyHomFree F _ G hG

end Semantics

end TuranUniversality.Effective.RootedSemanticCompiler
