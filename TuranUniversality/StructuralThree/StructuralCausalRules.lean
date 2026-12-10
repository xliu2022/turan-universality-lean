module

public import TuranUniversality.StructuralThree.CausalCommutationSemantics
public import TuranUniversality.StructuralThree.StructuralLocalCompiler
public import TuranUniversality.StructuralThree.PhysicalComputationalArrows

@[expose] public section

/-! # Compiled commuting squares and horizontally constant boundary flags

This strengthens the actual local forbidden family by positive commuting
square rules and by equality of the initial and terminal flags along H.
The alphabet and these two flags remain supplied finite data. Machine
transition windows, input prefixes and their correctness are separate tasks.
-/

namespace TuranUniversality.StructuralThree.StructuralCausalRules

open DecodedGuardedPatterns StructuralPhysicalTypes RootedGraphSplit
  CausalCommutationSemantics DecodedMatchingExtraction ComputationalArrows

universe u v w
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)

def allowedHorizontal : Finset (Kind State terminal × Kind State terminal) :=
  ((Finset.univ : Finset (State × State)).filter
    (fun p => terminal p.1 = terminal p.2 ∧ initial p.1 = initial p.2)).image
      (fun p => (master terminal p.1, master terminal p.2))

@[simp] theorem mem_allowedHorizontal (s t : State) :
    (master terminal s, master terminal t) ∈ allowedHorizontal terminal initial ↔
      terminal s = terminal t ∧ initial s = initial t := by
  simp [allowedHorizontal, Prod.exists]

def family : Finset (Pattern (Kind State terminal) Block) :=
  StructuralLocalGrammar.family terminal initial seed ∪
    CausalCommutationGrammar.squares (schema terminal initial) ∪
    CausalCommutationGrammar.horizontal (schema terminal initial)
      (allowedHorizontal terminal initial)

theorem positive (Q : Pattern (Kind State terminal) Block)
    (hQ : Q ∈ family terminal initial seed) : DecodedPositiveCertificates.Positive Q := by
  simp only [family, Finset.mem_union] at hQ
  rcases hQ with (hQ | hQ) | hQ
  · exact StructuralLocalGrammar.positive terminal initial seed Q hQ
  · exact CausalCommutationGrammar.squares_positive _ Q hQ
  · exact CausalCommutationGrammar.horizontal_positive _ _ Q hQ

theorem count_le (Q : Pattern (Kind State terminal) Block)
    (hQ : Q ∈ family terminal initial seed) : Q.count ≤ 11 := by
  simp only [family, Finset.mem_union] at hQ
  rcases hQ with (hQ | hQ) | hQ
  · exact (StructuralLocalGrammar.count_le terminal initial seed Q hQ).trans (by omega)
  · exact CausalCommutationGrammar.squares_count_le _ Q hQ
  · exact (CausalCommutationGrammar.horizontal_count_le _ _ Q hQ).trans (by omega)

theorem atoms_le (Q : Pattern (Kind State terminal) Block)
    (hQ : Q ∈ family terminal initial seed) : Q.atoms.card ≤ 24 := by
  simp only [family, Finset.mem_union] at hQ
  rcases hQ with (hQ | hQ) | hQ
  · exact (StructuralLocalGrammar.atoms_le terminal initial seed Q hQ).trans (by omega)
  · exact CausalCommutationGrammar.squares_atoms_le _ Q hQ
  · exact (CausalCommutationGrammar.horizontal_atoms_le _ _ Q hQ).trans (by omega)

variable {Roots : Type v} [Fintype Roots] [DecidableEq Roots]

def rootedFamily {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block) :
    Finset (RootedGraphPatterns.Packed Roots) :=
  RootedStrictComplete.rootedFamily P E (payload terminal) block (family terminal initial seed)

def ordinaryFamily {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block) :
    Finset (FiniteGraph 3) :=
  RootedStrictComplete.ordinaryFamily P E (payload terminal) block (family terminal initial seed)

/-- The bound includes the square positions, physical relation witnesses
and all explicit inequalities used by the strict graph compiler. -/
theorem rooted_order_le {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (A : RootedGraphPatterns.Packed Roots)
    (hA : A ∈ rootedFamily terminal initial seed P E block) :
    RootedGraphPatterns.order A ≤ Fintype.card Roots + max n 301 := by
  simpa using RootedStrictComplete.rootedFamily_order_le P E (payload terminal) block
    (family terminal initial seed) 11 24 (count_le terminal initial seed)
    (atoms_le terminal initial seed) A hA

theorem ordinary_order_le {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (A : FiniteGraph 3) (hA : A ∈ ordinaryFamily terminal initial seed P E block) :
    A.1 ≤ RootedCanonicalFamily.extensionOrder
      (OrdinaryRootElimination.witnessBound (Fintype.card Roots)
        (Fintype.card Roots + max n 301)) := by
  simpa using RootedCompleteCanonical.family_order_le P E (payload terminal) block
    (RootedStrictComplete.separated (family terminal initial seed)) 11 145
    (RootedStrictComplete.separated_count_le _ 11 (count_le terminal initial seed))
    (RootedStrictComplete.separated_atoms_le _ 11 24
      (count_le terminal initial seed) (atoms_le terminal initial seed)) A hA

theorem density_eq {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block) :
    familyTuranDensity (ordinaryFamily terminal initial seed P E block) =
      6 * sSup (RootedStrictComplete.weightedValues P E (payload terminal) block
        (family terminal initial seed)) :=
  RootedStrictComplete.density_eq P E (payload terminal) block _
    (positive terminal initial seed)

variable {Data : Type w} [DecidableEq Data]

omit [Fintype Roots] in
theorem free_iff (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) :
    Free E block (family terminal initial seed) G J ↔
      Free E block (StructuralLocalGrammar.family terminal initial seed) G J ∧
      SquareLaw E block G (schema terminal initial) ∧
      HorizontalLaw E block G (schema terminal initial) (allowedHorizontal terminal initial) := by
  rw [family, DecodedPatternFamilies.free_union, DecodedPatternFamilies.free_union,
    free_squares_iff, free_horizontal_iff]
  tauto

theorem model_iff {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (H : RGraph (Roots ⊕ Data) 3) :
    RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block) H ↔
      DecodedModelNormalization.IsModel P E (payload terminal) block
        (family terminal initial seed) (outer H) (inner H) (endpointData H) :=
  RootedStrictComplete.model_iff P E (payload terminal) block _ H
    (positive terminal initial seed)

theorem rules_of_free {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block) H) :
    Free E block (family terminal initial seed) (outer H) (inner H) :=
  ((model_iff terminal initial seed P E block H).mp hH).rules

/-- Every old physical, phase and energy theorem remains available for a
graph avoiding the stronger, explicitly compiled family. -/
theorem local_avoidance {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block) H) :
    RootedGraphPatterns.Free (StructuralLocalCompiler.rootedFamily terminal initial seed P E block) H := by
  have hm := (model_iff terminal initial seed P E block H).mp hH
  apply (StructuralLocalCompiler.model_iff terminal initial seed P E block H).mpr
  exact ⟨hm.endpoint,
    ((free_iff terminal initial seed E block (outer H) (inner H)).mp hm.rules).1,
    hm.code_legal⟩

theorem commute {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block) H)
    (S : Finset Data) (hcover : Covered (outer H) S) {a b c d e : Data}
    (hab : Horizontal E block (outer H) (schema terminal initial) S a b)
    (hac : Vertical E block (outer H) (schema terminal initial) S a c)
    (hcd : Horizontal E block (outer H) (schema terminal initial) S c d)
    (hbe : Vertical E block (outer H) (schema terminal initial) S b e) : d = e := by
  have hrules := rules_of_free terminal initial seed P E block H hH
  have hsq := ((free_iff terminal initial seed E block (outer H) (inner H)).mp hrules).2.1
  exact commute_of_free E block (outer H) (inner H) (schema terminal initial) S
    ((free_squares_iff E block (outer H) (inner H) _).mpr hsq) hcover hab hac hcd hbe

theorem horizontal_flags {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block) H)
    (S : Finset Data) (hcover : Covered (outer H) S) {a b : Data} {s t : State}
    (ha : GuardedRootCode.candidates E (outer H) a = {master terminal s})
    (hb : GuardedRootCode.candidates E (outer H) b = {master terminal t})
    (hab : Horizontal E block (outer H) (schema terminal initial) S a b) :
    terminal s = terminal t ∧ initial s = initial t := by
  have hrules := rules_of_free terminal initial seed P E block H hH
  have hhor := ((free_iff terminal initial seed E block (outer H) (inner H)).mp hrules).2.2
  apply (mem_allowedHorizontal terminal initial s t).mp
  exact horizontal_allowed_of_free E block (outer H) (inner H) (schema terminal initial) S
    (allowedHorizontal terminal initial)
    ((free_horizontal_iff E block (outer H) (inner H) _ _).mpr hhor) hcover ha hb hab

end TuranUniversality.StructuralThree.StructuralCausalRules
