module

public import TuranUniversality.StructuralThree.RootedPatternFamilies
public import TuranUniversality.StructuralThree.GuardedRootCode
public import TuranUniversality.StructuralThree.RootShadowEndpointBridge

@[expose] public section

/-! # Actual finite rooted obstructions for endpoint conditions

An endpoint with a forbidden payload root pair has a positive witness with
one core position and two private inner partners. Two shadow-adjacent inner
endpoints have a positive witness with two core positions and four private
partners. These are finite families of actual rooted three-graphs, whose
homomorphisms preserve the named roots and the data sort.

The forbidden root-pair test is static input data. Realization uses only
present outer and inner edges and no candidate-set or weight test.
-/

namespace TuranUniversality.StructuralThree.RootedEndpointCertificates

open RootedPatternFamilies

universe u v w
variable {Roots : Type u} {Data : Type v} {Kind : Type w}
  [DecidableEq Roots] [DecidableEq Data] [Fintype Roots]

def EndpointCompatible (E : Kind → Finset (Finset Roots)) (payload : Kind)
    (G J : RGraph (Roots ⊕ Data) 3) : Prop :=
  ∀ a : Data, EndpointPatternLegality.HasInnerEdge J (Sum.inr a) →
    GuardedRootCode.CodeCompatible E G a payload

def EndpointIndependent (G J : RGraph (Roots ⊕ Data) 3) : Prop :=
  ∀ a b : Data, EndpointPatternLegality.HasInnerEdge J (Sum.inr a) →
    EndpointPatternLegality.HasInnerEdge J (Sum.inr b) → ¬ RootShadow.Adjacent G a b

/-- Ordered root-pair choices are finite; the resulting graph family can
identify the two orders of one pair without any choice principle. -/
def badRootPairs (E : Kind → Finset (Finset Roots)) (payload : Kind) : Finset (Roots × Roots) :=
  Finset.univ.filter fun p => p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset Roots) ∉ E payload

@[simp] theorem mem_badRootPairs (E : Kind → Finset (Finset Roots)) (payload : Kind)
    (p : Roots × Roots) : p ∈ badRootPairs E payload ↔
      p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset Roots) ∉ E payload := by
  simp [badRootPairs]

def codeGraph (i j : Roots) (hij : i ≠ j) : RGraph (Roots ⊕ Fin 1) 3 where
  edges := {{Sum.inl i, Sum.inl j, Sum.inr 0}}
  uniform e he := by
    obtain rfl := Finset.mem_singleton.mp he
    simp [hij]

def codePattern (i j : Roots) (hij : i ≠ j) :
    RootedPositivePatterns.Pattern Roots (Fin 1) where
  outer := codeGraph i j hij
  endpoints := {0}

omit [Fintype Roots] in
theorem codeGraph_isOuter (i j : Roots) (hij : i ≠ j) :
    RootShadow.IsOuter (codeGraph i j hij) := by
  intro e he
  obtain rfl := Finset.mem_singleton.mp he
  exact ⟨i, by simp⟩

omit [Fintype Roots] in
theorem codeGraph_hom_iff (i j : Roots) (hij : i ≠ j)
    (G : RGraph (Roots ⊕ Data) 3) (f : Fin 1 → Data) :
    (codeGraph i j hij).IsHom G (Sum.map id f) ↔
      ({Sum.inl i, Sum.inl j, Sum.inr (f 0)} : Finset (Roots ⊕ Data)) ∈ G.edges := by
  simp [RGraph.IsHom, codeGraph]

omit [Fintype Roots] in
theorem codePattern_realizes_iff (i j : Roots) (hij : i ≠ j)
    (G J : RGraph (Roots ⊕ Data) 3) (hJ : RootedPositivePatterns.DataOnly J) :
    (codePattern i j hij).Realizes G J ↔
      ∃ a : Data,
        ({Sum.inl i, Sum.inl j, Sum.inr a} : Finset (Roots ⊕ Data)) ∈ G.edges ∧
        EndpointPatternLegality.HasInnerEdge J (Sum.inr a) := by
  rw [RootedPositivePatterns.Pattern.realizes_iff _ G J hJ]
  constructor
  · rintro ⟨f, hf, hend⟩
    exact ⟨f 0, (codeGraph_hom_iff i j hij G f).mp hf, hend 0 (by simp [codePattern])⟩
  · rintro ⟨a, he, hend⟩
    refine ⟨fun _ => a, (codeGraph_hom_iff i j hij G _).mpr he, ?_⟩
    intro c _
    exact hend

def codeFamily (E : Kind → Finset (Finset Roots)) (payload : Kind) : Finset (Packed Roots) :=
  (badRootPairs E payload).attach.image
    (fun p => pack (codePattern p.val.1 p.val.2 ((mem_badRootPairs E payload p.val).mp p.property).1))

/-- Payload compatibility at every actual inner endpoint is exactly the
avoidance of the explicit finite present-edge family. -/
theorem codeFree_iff_endpointCompatible (E : Kind → Finset (Finset Roots)) (payload : Kind)
    (G J : RGraph (Roots ⊕ Data) 3) (hJ : RootedPositivePatterns.DataOnly J) :
    Free (codeFamily E payload) G J ↔ EndpointCompatible E payload G J := by
  constructor
  · intro h a ha i j hij he
    by_contra hbad
    let p : ↥(badRootPairs E payload) :=
      ⟨(i, j), (mem_badRootPairs E payload (i, j)).mpr ⟨hij, hbad⟩⟩
    apply h (pack (codePattern i j hij))
    · exact Finset.mem_image.mpr ⟨p, Finset.mem_attach _ _, rfl⟩
    · exact (codePattern_realizes_iff i j hij G J hJ).mpr ⟨a, he, ha⟩
  · intro h A hA hreal
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hA
    have hp := (mem_badRootPairs E payload p.val).mp p.property
    obtain ⟨a, he, ha⟩ := (codePattern_realizes_iff p.val.1 p.val.2 hp.1 G J hJ).mp hreal
    exact hp.2 (h a ha p.val.1 p.val.2 hp.1 he)

theorem codeFamily_outer_isOuter (E : Kind → Finset (Finset Roots)) (payload : Kind)
    (A : Packed Roots) (hA : A ∈ codeFamily E payload) : RootShadow.IsOuter A.2.outer := by
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hA
  exact codeGraph_isOuter p.val.1 p.val.2 ((mem_badRootPairs E payload p.val).mp p.property).1

theorem codeUnionFree_iff_endpointCompatible (E : Kind → Finset (Finset Roots)) (payload : Kind)
    (G J : RGraph (Roots ⊕ Data) 3) (hG : RootShadow.IsOuter G)
    (hJ : RootedPositivePatterns.DataOnly J) :
    UnionFree (codeFamily E payload) G J ↔ EndpointCompatible E payload G J := by
  rw [unionFree_iff_free _ G J (codeFamily_outer_isOuter E payload) hG hJ]
  exact codeFree_iff_endpointCompatible E payload G J hJ

theorem codeFamily_order (E : Kind → Finset (Finset Roots)) (payload : Kind)
    (A : Packed Roots) (hA : A ∈ codeFamily E payload) : order A = Fintype.card Roots + 3 := by
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hA
  simp [order, pack, codePattern, Nat.add_assoc]

theorem codeFamily_card_le (E : Kind → Finset (Finset Roots)) (payload : Kind) :
    (codeFamily E payload).card ≤ Fintype.card Roots ^ 2 := by
  calc
    _ ≤ (badRootPairs E payload).card := Finset.card_image_le.trans_eq Finset.card_attach
    _ ≤ (Finset.univ : Finset (Roots × Roots)).card := Finset.card_filter_le _ _
    _ = _ := by simp [pow_two]

def independenceGraph (i : Roots) : RGraph (Roots ⊕ Fin 2) 3 where
  edges := {{Sum.inl i, Sum.inr 0, Sum.inr 1}}
  uniform e he := by
    obtain rfl := Finset.mem_singleton.mp he
    simp

def independencePattern (i : Roots) : RootedPositivePatterns.Pattern Roots (Fin 2) where
  outer := independenceGraph i
  endpoints := Finset.univ

omit [Fintype Roots] in
theorem independenceGraph_isOuter (i : Roots) : RootShadow.IsOuter (independenceGraph i) := by
  intro e he
  obtain rfl := Finset.mem_singleton.mp he
  exact ⟨i, by simp⟩

omit [Fintype Roots] in
theorem independenceGraph_hom_iff (i : Roots) (G : RGraph (Roots ⊕ Data) 3)
    (f : Fin 2 → Data) :
    (independenceGraph i).IsHom G (Sum.map id f) ↔
      ({Sum.inl i, Sum.inr (f 0), Sum.inr (f 1)} : Finset (Roots ⊕ Data)) ∈ G.edges := by
  simp [RGraph.IsHom, independenceGraph]

omit [Fintype Roots] in
theorem independencePattern_realizes_iff (i : Roots)
    (G J : RGraph (Roots ⊕ Data) 3) (hJ : RootedPositivePatterns.DataOnly J) :
    (independencePattern i).Realizes G J ↔
      ∃ a b : Data,
        ({Sum.inl i, Sum.inr a, Sum.inr b} : Finset (Roots ⊕ Data)) ∈ G.edges ∧
        EndpointPatternLegality.HasInnerEdge J (Sum.inr a) ∧
        EndpointPatternLegality.HasInnerEdge J (Sum.inr b) := by
  rw [RootedPositivePatterns.Pattern.realizes_iff _ G J hJ]
  constructor
  · rintro ⟨f, hf, hend⟩
    exact ⟨f 0, f 1, (independenceGraph_hom_iff i G f).mp hf,
      hend 0 (by simp [independencePattern]), hend 1 (by simp [independencePattern])⟩
  · rintro ⟨a, b, he, ha, hb⟩
    refine ⟨![a, b], (independenceGraph_hom_iff i G _).mpr he, ?_⟩
    intro c _
    fin_cases c <;> assumption

def independenceFamily : Finset (Packed Roots) :=
  Finset.univ.image (fun i : Roots => pack (independencePattern i))

/-- Root-shadow independence of all actual inner endpoints is exactly
avoidance of finite positive patterns with separate private partner positions. -/
theorem independenceFree_iff_endpointIndependent
    (G J : RGraph (Roots ⊕ Data) 3) (hJ : RootedPositivePatterns.DataOnly J) :
    Free independenceFamily G J ↔ EndpointIndependent G J := by
  constructor
  · intro h a b ha hb hadj
    obtain ⟨i, he⟩ := hadj
    apply h (pack (independencePattern i))
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    · exact (independencePattern_realizes_iff i G J hJ).mpr ⟨a, b, he, ha, hb⟩
  · intro h A hA hreal
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨a, b, he, ha, hb⟩ := (independencePattern_realizes_iff i G J hJ).mp hreal
    exact h a b ha hb ⟨i, he⟩

theorem independenceFamily_outer_isOuter (A : Packed Roots) (hA : A ∈ independenceFamily) :
    RootShadow.IsOuter A.2.outer := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
  exact independenceGraph_isOuter i

theorem independenceUnionFree_iff_endpointIndependent
    (G J : RGraph (Roots ⊕ Data) 3) (hG : RootShadow.IsOuter G)
    (hJ : RootedPositivePatterns.DataOnly J) :
    UnionFree independenceFamily G J ↔ EndpointIndependent G J := by
  rw [unionFree_iff_free _ G J independenceFamily_outer_isOuter hG hJ]
  exact independenceFree_iff_endpointIndependent G J hJ

theorem independenceFamily_order (A : Packed Roots) (hA : A ∈ independenceFamily) :
    order A = Fintype.card Roots + 6 := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
  simp [order, pack, independencePattern, Nat.add_assoc]

theorem independenceFamily_card_le :
    (independenceFamily (Roots := Roots)).card ≤ Fintype.card Roots := by
  exact Finset.card_image_le.trans_eq Finset.card_univ

omit [Fintype Roots] in
theorem hasInnerEdge_iff_mem (J : RGraph (Roots ⊕ Data) 3) (U : Finset Data)
    (hU : U.image Sum.inr = InnerEndpoints.endpoints J) (a : Data) :
    EndpointPatternLegality.HasInnerEdge J (Sum.inr a) ↔ a ∈ U := by
  rw [EndpointPatternLegality.hasInnerEdge_iff_mem_endpoints, ← hU]
  simp

omit [Fintype Roots] in
theorem endpointCompatible_iff_on_set (E : Kind → Finset (Finset Roots)) (payload : Kind)
    (G J : RGraph (Roots ⊕ Data) 3) (U : Finset Data)
    (hU : U.image Sum.inr = InnerEndpoints.endpoints J) :
    EndpointCompatible E payload G J ↔
      ∀ a ∈ U, GuardedRootCode.CodeCompatible E G a payload := by
  simp only [EndpointCompatible, hasInnerEdge_iff_mem J U hU]

omit [Fintype Roots] in
theorem endpointIndependent_iff_on_set (G J : RGraph (Roots ⊕ Data) 3) (U : Finset Data)
    (hU : U.image Sum.inr = InnerEndpoints.endpoints J) :
    EndpointIndependent G J ↔ RootShadowEndpointBridge.ShadowIndependent G U := by
  constructor
  · intro h a ha b hb _
    exact h a b ((hasInnerEdge_iff_mem J U hU a).mpr ha)
      ((hasInnerEdge_iff_mem J U hU b).mpr hb)
  · intro h a b ha hb
    by_cases hab : a = b
    · subst b
      exact RootShadow.adjacent_irrefl G a
    · exact h a ((hasInnerEdge_iff_mem J U hU a).mp ha)
        b ((hasInnerEdge_iff_mem J U hU b).mp hb) hab

end TuranUniversality.StructuralThree.RootedEndpointCertificates
