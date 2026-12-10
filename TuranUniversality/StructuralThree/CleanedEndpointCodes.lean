module

public import TuranUniversality.StructuralThree.PositiveDataEndpointSet
public import TuranUniversality.StructuralThree.GuardedRootCode

@[expose] public section

/-!
# The concrete V5 protected endpoint-code rule after cleaning and row cloning

Besides abstract positive-pattern legality, the manuscript explicitly
requires every inner endpoint's two-root link to lie in the fixed allowed
endpoint code E_P.  The formula below applies the existing exact code
pullback calculation to the precise cleaned endpoint set.  It also
checks that the cleaned endpoints remain pairwise root-shadow independent.
-/

namespace TuranUniversality.StructuralThree.CleanedEndpointCodes

universe u v w
variable {Roots : Type u} {Data : Type v} {Kind : Type w}
  [DecidableEq Roots] [DecidableEq Data]
  [Fintype Roots] [Fintype Data]

/-- Every cleaned inner endpoint has exactly the selected endpoint's
entire candidate set after row cloning.  This set is determined by the
selected endpoint's actual root links.  It need not equal the old candidate
set of the endpoint being overwritten. -/
theorem candidates_after_cloning
    [Fintype Kind] [DecidableEq Kind]
    (E : Kind → Finset (Finset Roots))
    (G J : RGraph (Roots ⊕ Data) 3)
    (x : Roots ⊕ Data → ℝ) (picked a : Data)
    (ha : a ∈ PositiveDataEndpointSet.endpoints J x) :
    GuardedRootCode.candidates E
      (GuardedRootClone.graph G (PositiveDataEndpointSet.endpoints J x) picked) a =
    GuardedRootCode.candidates E G picked := by
  exact GuardedRootCode.candidateSets_cloned E G
    (PositiveDataEndpointSet.endpoints J x) picked a ha

/-- The actual V5 endpoint link restriction is preserved by the operation:
if the chosen old endpoint has a permitted two-root code, every cleaned
endpoint has that same permitted code after cloning. -/
theorem endpoint_code_preserved
    (E : Kind → Finset (Finset Roots)) (k : Kind)
    (G J : RGraph (Roots ⊕ Data) 3)
    (x : Roots ⊕ Data → ℝ) (picked : Data)
    (hp : GuardedRootCode.CodeCompatible E G picked k) :
    ∀ a ∈ PositiveDataEndpointSet.endpoints J x,
      GuardedRootCode.CodeCompatible E
        (GuardedRootClone.graph G (PositiveDataEndpointSet.endpoints J x) picked) a k := by
  intro a ha
  exact (GuardedRootCode.compatible_cloned_iff E G
    (PositiveDataEndpointSet.endpoints J x) picked a ha k).2 hp

/-- Distinct cleaned inner endpoints never become adjacent in the
root-shadow after cloning, so the endpoint-shadow independence rule is
preserved even if the old outer graph has other unrelated links. -/
theorem cleaned_endpoints_shadow_independent
    (G J : RGraph (Roots ⊕ Data) 3)
    (x : Roots ⊕ Data → ℝ) (picked : Data)
    (a b : Data)
    (ha : a ∈ PositiveDataEndpointSet.endpoints J x)
    (hb : b ∈ PositiveDataEndpointSet.endpoints J x)
    (hab : a ≠ b) :
    ¬ RootShadow.Adjacent
      (GuardedRootClone.graph G (PositiveDataEndpointSet.endpoints J x) picked)
      a b := by
  exact GuardedRootClone.shadow_independent G
    (PositiveDataEndpointSet.endpoints J x) picked a b ha hb hab

end TuranUniversality.StructuralThree.CleanedEndpointCodes
