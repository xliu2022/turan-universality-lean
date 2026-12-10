module

public import TuranUniversality.Effective.GraphEncoding
public import TuranUniversality.Density.FamilyExtremal

@[expose] public section

/-! # Ordinary singleton families of literal three-graph codes -/

namespace TuranUniversality.Effective.GraphCodeSingleton

def family (P : GraphCode) : Finset (FiniteGraph 3) := {decodeGraphCode P}

theorem homFree_iff (P : GraphCode) {V : Type*} [DecidableEq V] (G : RGraph V 3) :
    familyHomFree (family P) G ↔ (decodeGraph P).HomFree G :=
  familyHomFree_singleton (decodeGraphCode P) G

theorem density_eq (P : GraphCode) :
    familyTuranDensity (family P) = turanDensity (decodeGraph P) :=
  familyTuranDensity_singleton (decodeGraphCode P)

end TuranUniversality.Effective.GraphCodeSingleton
