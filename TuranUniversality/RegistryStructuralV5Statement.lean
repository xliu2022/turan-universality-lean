module

public import TuranUniversality.RegistryStructuralStatement
public import Mathlib.RingTheory.Algebraic.Defs

@[expose] public section

/-!
# The full V5 structural target, stated independently of its construction

This is a specification, not a proof of strengthened Theorem 1.3. In
particular, no theorem in this module asserts `structuralV5Statement`.

Compared with `Registry.structuralStatement`, the rank starts at three,
the nonhalting density is an explicitly algebraic fixed number, and the
two test coordinates are specified separately. A difference of coordinates
equal to `c` would not by itself imply that the coordinates are `(c, 0)`.
The output is primitive recursive in the input at each fixed rank and
computable jointly in the rank and input, as stated in the V5 manuscript.

The profile, its proportions, its balanced rounding, both tests, and the
threshold are selected before the input word. The near-extremal conclusion
uses the original-vertex edge-edit predicate from the independent V4
statement; it is not replaced by convergence of homomorphism densities.
-/

namespace TuranUniversality.Registry.StructuralV5

open TuranUniversality.Registry.Structural

/-- The two individual ordinary test densities distinguish the phases.
The entire ordinary inner extremal space occurs in each phase. -/
def ExactTwoPhases {r : ℕ} (F : Finset (FiniteGraph r)) (P : FiniteGraph 3)
    (T₁ T₂ : FiniteGraph r) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ phase : Bool → Set (SetFamily.Profile r),
    SetFamily.extremalProfiles F = phase false ∪ phase true ∧
    Disjoint (phase false) (phase true) ∧
    (∀ s, IsCompact (phase s) ∧ (phase s).Nonempty ∧
      Nonempty (SetFamily.extremalProfiles {P} ≃ₜ phase s) ∧
      ∀ W ∈ phase s,
        W T₁ = (if s then 0 else c) ∧ W T₂ = (if s then c else 0))

/-- The V5 phase requirement includes a uniform nonzero separating gap.
Both signs are attained, and every extremal profile has one of those signs. -/
theorem exactTwoPhases_separator {r : ℕ} {F : Finset (FiniteGraph r)}
    {P : FiniteGraph 3} {T₁ T₂ : FiniteGraph r}
    (h : ExactTwoPhases F P T₁ T₂) :
    ∃ c : ℝ, 0 < c ∧
      (∃ W ∈ SetFamily.extremalProfiles F, Separator T₁ T₂ W = c) ∧
      (∃ W ∈ SetFamily.extremalProfiles F, Separator T₁ T₂ W = -c) ∧
      ∀ W ∈ SetFamily.extremalProfiles F,
        Separator T₁ T₂ W = c ∨ Separator T₁ T₂ W = -c := by
  obtain ⟨c, hc, phase, hext, _, hphase⟩ := h
  have hsep (s : Bool) (W : SetFamily.Profile r) (hW : W ∈ phase s) :
      Separator T₁ T₂ W = if s then -c else c := by
    obtain ⟨h₁, h₂⟩ := (hphase s).2.2.2 W hW
    unfold Separator
    rw [h₁, h₂]
    cases s <;> simp
  refine ⟨c, hc, ?_, ?_, ?_⟩
  · obtain ⟨W, hW⟩ := (hphase false).2.1
    exact ⟨W, hext.symm ▸ Or.inl hW, by simpa using hsep false W hW⟩
  · obtain ⟨W, hW⟩ := (hphase true).2.1
    exact ⟨W, hext.symm ▸ Or.inr hW, by simpa using hsep true W hW⟩
  · intro W hW
    rw [hext] at hW
    rcases hW with hW | hW
    · exact Or.inl (by simpa using hsep false W hW)
    · exact Or.inr (by simpa using hsep true W hW)

/-- Exact nonempty phases exclude a singleton extremal space. -/
theorem exactTwoPhases_not_singleton {r : ℕ} {F : Finset (FiniteGraph r)}
    {P : FiniteGraph 3} {T₁ T₂ : FiniteGraph r}
    (h : ExactTwoPhases F P T₁ T₂) (W₀ : SetFamily.Profile r) :
    SetFamily.extremalProfiles F ≠ {W₀} := by
  obtain ⟨c, hc, ⟨W₁, hW₁, h₁⟩, ⟨W₂, hW₂, h₂⟩, _⟩ :=
    exactTwoPhases_separator h
  intro heq
  have h₁₀ : W₁ = W₀ := Set.mem_singleton_iff.mp (heq ▸ hW₁)
  have h₂₀ : W₂ = W₀ := Set.mem_singleton_iff.mp (heq ▸ hW₂)
  rw [h₁₀] at h₁
  rw [h₂₀] at h₂
  have : c = -c := h₁.symm.trans h₂
  linarith

/-- The ordinary singleton compiler used as the same inner problem for
every structural rank. Its fixed threshold is rational as required by
Theorem 1.1; the outer structural threshold below may be algebraic. -/
def InnerDichotomy (inner : Computation.BinaryWord → Effective.GraphCode) : Prop :=
  ∃ τ : ℚ, 0 < τ ∧ τ < 1 ∧
    ∀ β,
      (Effective.decodeGraph (inner β)).edges.Nonempty ∧
      (turanDensity (Effective.decodeGraph (inner β)) = (τ : ℝ) ↔
        ¬ Computation.WordHalts β) ∧
      ((τ : ℝ) < turanDensity (Effective.decodeGraph (inner β)) ↔
        Computation.WordHalts β)

/-- All fixed-rank conclusions. Every witness outside `∀ β` is independent
of the machine input, including the fixed profile proportions. -/
def FamilyRankSpecification (r : ℕ)
    (inner : Computation.BinaryWord → Effective.GraphCode)
    (family : Computation.BinaryWord → Finset (FiniteGraph r)) : Prop :=
  ∃ (θ : ℝ) (k : ℕ) (P : FiniteRolePattern (Fin k) r) (z : Fin k → ℝ)
      (d : ℕ → Fin k → ℕ) (T₁ T₂ : FiniteGraph r),
    0 < θ ∧ θ < 1 ∧ IsAlgebraic ℚ θ ∧
    0 < k ∧ ProbabilityWeights z ∧ BalancedCounts z d ∧
    ∀ β,
      let F := family β
      (¬ Computation.WordHalts β →
        familyTuranDensity F = θ ∧
        SetFamily.extremalProfiles F = {P.profile z} ∧
        P.profile z T₁ = 0 ∧ P.profile z T₂ = 0 ∧
        StableWithPattern F P d) ∧
      (Computation.WordHalts β →
        θ < familyTuranDensity F ∧
        ExactTwoPhases F (Effective.decodeGraphCode (inner β)) T₁ T₂)

/-- The semantic rank specification for the literal decoded compiler
output. The unencoded version above is useful for proved family transfers;
effectivity of the code map remains a separate obligation. -/
def RankSpecification (r : ℕ)
    (inner : Computation.BinaryWord → Effective.GraphCode)
    (compiler : Computation.BinaryWord → List Effective.Uniform.Code) : Prop :=
  FamilyRankSpecification r inner
    (fun β => Effective.Uniform.decodeFamily r (compiler β))

/-- Strengthened Theorem 1.3 relative to the already specified inner
singleton compiler. The construction has no semantic correctness premise. -/
def StatementFor (inner : Computation.BinaryWord → Effective.GraphCode) : Prop :=
  ∃ compiler : ℕ → Computation.BinaryWord → List Effective.Uniform.Code,
    Computable₂ compiler ∧
    (∀ r, 3 ≤ r → Primrec (compiler r)) ∧
    ∀ r, 3 ≤ r → RankSpecification r inner (compiler r)

/-- The strengthened target includes rank three itself, with no hidden
large-rank threshold inherited from the V4 registry statement. -/
theorem statementFor_rank_three
    {inner : Computation.BinaryWord → Effective.GraphCode} (h : StatementFor inner) :
    ∃ compiler : Computation.BinaryWord → List Effective.Uniform.Code,
      Primrec compiler ∧ RankSpecification 3 inner compiler := by
  obtain ⟨compiler, _, hprim, hspec⟩ := h
  exact ⟨compiler 3, hprim 3 (by decide), hspec 3 (by decide)⟩

end StructuralV5

/-- The full V5 target, retaining the same effective inner singleton
problem across all ranks. This definition is not an assertion of completion. -/
def structuralV5Statement : Prop :=
  ∃ inner : Computation.BinaryWord → Effective.GraphCode,
    Primrec inner ∧ StructuralV5.InnerDichotomy inner ∧
      StructuralV5.StatementFor inner

end TuranUniversality.Registry
