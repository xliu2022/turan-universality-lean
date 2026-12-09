module

public import TuranUniversality.StructuralThree.FunctionalPullback

@[expose] public section

/-!
# Fully guarded cores and their private partners

Only the core has pair guards.  Additional positions (e.g. private partners
witnessing an inner edge) need not be pair covered.  Consequently the correct
injectivity statement is on the core, NOT necessarily on the full witness.

A positive witness may be represented by a homomorphism with injective core.
Composing with a vertex collapse retains core injectivity if each pair of
core positions is covered by a source edge.  This is the precise finite
core argument used when copying a row.
-/

namespace TuranUniversality.StructuralThree.GuardedCore

universe u v w
variable {U : Type u} {V : Type v} {W : Type w}
  [DecidableEq U] [DecidableEq V] [DecidableEq W] {r : ℕ}

/-- Every pair of distinct core positions shares an actual positive edge. -/
def PairGuarded (P : RGraph U r) (C : Finset U) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, a ≠ b → ∃ e ∈ P.edges, a ∈ e ∧ b ∈ e

/-- The noncore vertices, including private inner-edge partners, may collapse. -/
def CoreHomFree (P : RGraph U r) (C : Finset U) (G : RGraph V r) : Prop :=
  ¬ ∃ f : U → V, P.IsHom G f ∧ Set.InjOn f (C : Set U)

/-- A homomorphism is automatically injective on a fully guarded core. -/
theorem PairGuarded.injOn {P : RGraph U r} {C : Finset U}
    (hC : PairGuarded P C) {G : RGraph V r} {f : U → V}
    (hf : P.IsHom G f) : Set.InjOn f (C : Set U) := by
  intro a ha b hb hab
  by_contra hne
  obtain ⟨e, he, hae, hbe⟩ := hC a ha b hb hne
  exact hne (hf.injOn_edge he hae hbe hab)

/-- A forbidden positive core cannot first appear after a graph collapse.
No injectivity is required on the private partner positions. -/
theorem CoreHomFree.of_hom {P : RGraph U r} {C : Finset U}
    (hC : PairGuarded P C) {G : RGraph V r} {H : RGraph W r}
    {f : W → V} (hf : H.IsHom G f) (h : CoreHomFree P C G) :
    CoreHomFree P C H := by
  rintro ⟨g, hg, _⟩
  have hfg : P.IsHom G (f ∘ g) := hf.comp hg
  exact h ⟨f ∘ g, hfg, hC.injOn hfg⟩

/-- For guarded cores the homomorphism formulation and the
core-injective formulation really are equivalent. -/
theorem coreHomFree_iff_homFree (P : RGraph U r) (C : Finset U)
    (G : RGraph V r) (hC : PairGuarded P C) :
    CoreHomFree P C G ↔ P.HomFree G := by
  constructor
  · intro h ⟨f, hf⟩
    exact h ⟨f, hf, hC.injOn hf⟩
  · intro h ⟨f, hf, _⟩
    exact h ⟨f, hf⟩

end TuranUniversality.StructuralThree.GuardedCore
