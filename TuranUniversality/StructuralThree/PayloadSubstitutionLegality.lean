module

public import TuranUniversality.StructuralThree.PayloadSubstitutionScore
public import TuranUniversality.StructuralThree.RootedStrictComplete

/-!
# Guarded legality of actual finite payload substitution

Outer witnesses project through the literal inverse-image map.  Their
private endpoint certificate is reselected at the original payload.
The separate inner graph retracts to the supplied hom-free inner template.
Together these facts prove the complete semantic model and hence ordinary
compiled-family avoidance for the actual union graph.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.PayloadSubstitution

open DecodedGuardedPatterns

set_option backward.isDefEq.respectTransparency false

universe u v w t s
variable {Roots : Type u} {Data : Type v} {Inner : Type w}
  {Kind : Type t} {Block : Type s}
  [Fintype Roots] [DecidableEq Roots] [Fintype Data] [DecidableEq Data]
  [Fintype Inner] [DecidableEq Inner] [Fintype Kind] [DecidableEq Kind]

def certificate (r s : Roots) (hrs : r ≠ s) (o : Data) : RGraph (Roots ⊕ Data) 3 where
  edges := {{Sum.inl r, Sum.inl s, Sum.inr o}}
  uniform e he := by
    have heq := Finset.mem_singleton.mp he
    rw [heq]
    simp [hrs]

omit [Fintype Roots] [Fintype Data] in
theorem certificate_endpoint (r s : Roots) (hrs : r ≠ s) (o : Data) :
    EndpointPatternLegality.HasInnerEdge (certificate r s hrs o) (.inr o) :=
  ⟨_, Finset.mem_singleton.mpr rfl, by simp⟩

/-- Only outer witnesses are projected.  The actual inner edges are not
collapsed by the projection. -/
theorem rules_free (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G : RGraph (Roots ⊕ Data) 3) (o : Data)
    (J : RGraph Inner 3) (r s : Roots) (hrs : r ≠ s)
    (hfree : Free E block L G (certificate r s hrs o)) :
    Free E block L (outer G o) (inner J) := by
  apply RootedFunctionalPullback.free E block L G (certificate r s hrs o) (inner J)
    (collapse o) _ hfree
  intro a ha
  obtain ⟨i, rfl⟩ := inner_data_vertex J a ha
  exact certificate_endpoint r s hrs o

theorem endpoint_collapse (G : RGraph (Roots ⊕ Data) 3) (o : Data) (J : RGraph Inner 3)
    (hG : RootShadow.IsOuter G) (a : Data ⊕ Inner)
    (ha : a ∈ RootedGraphSplit.endpointData (graph G o J)) : collapse o a = o := by
  have hh := (RootedGraphSplit.mem_endpointData (graph G o J) a).mp ha
  rw [inner_part G o J hG] at hh
  obtain ⟨i, rfl⟩ := inner_data_vertex J a hh
  rfl

/-- Concrete outer legality and concrete inner hom-freeness give the
complete model of the actual substituted graph, including exact endpoint
set, shadow independence, payload compatibility and all decoded rules. -/
theorem model {q : ℕ} (P : RGraph (Fin q) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G : RGraph (Roots ⊕ Data) 3) (o : Data)
    (J : RGraph Inner 3) (i : Inner) (hJ : P.HomFree J)
    (hG : RootShadow.IsOuter G) (r s : Roots) (hrs : r ≠ s)
    (hpayload : payload ∈ GuardedRootCode.candidates E G o)
    (hlegal : ∀ a, (GuardedRootCode.candidates E G a).Nonempty)
    (hfree : Free E block L G (certificate r s hrs o)) :
    DecodedModelNormalization.IsModel P E payload block L
      (RootedGraphSplit.outer (graph G o J)) (RootedGraphSplit.inner (graph G o J))
      (RootedGraphSplit.endpointData (graph G o J)) := by
  rw [outer_part G o J hG, inner_part G o J hG]
  apply DecodedModelNormalization.of_conditions
  · simpa only [inner_part G o J hG] using RootedGraphSplit.endpointData_eq (graph G o J)
  · exact inner_homFree P J i hJ
  · exact outer_isOuter G o hG
  · intro a ha b hb _ hab
    have h := RootedFunctionalPullback.adjacent G (collapse o) a b hab
    rw [endpoint_collapse G o J hG a ha, endpoint_collapse G o J hG b hb] at h
    exact RootShadow.adjacent_irrefl G o h
  · intro a ha
    have hc : payload ∈ GuardedRootCode.candidates E (outer G o) a := by
      rw [outer, RootedFunctionalPullback.candidates, endpoint_collapse G o J hG a ha]
      exact hpayload
    simpa only [GuardedRootCode.candidates, Finset.mem_filter,
      Finset.mem_univ, true_and] using hc
  · exact rules_free E block L G o J r s hrs hfree
  · intro a
    rw [outer, RootedFunctionalPullback.candidates]
    exact hlegal _

variable [DecidableEq Block]

/-- Avoidance of the complete rooted catalogue, for the actual union. -/
theorem rooted_free {q : ℕ} (P : RGraph (Fin q) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (G : RGraph (Roots ⊕ Data) 3) (o : Data) (J : RGraph Inner 3) (i : Inner)
    (hJ : P.HomFree J) (hG : RootShadow.IsOuter G) (r s : Roots) (hrs : r ≠ s)
    (hpayload : payload ∈ GuardedRootCode.candidates E G o)
    (hlegal : ∀ a, (GuardedRootCode.candidates E G a).Nonempty)
    (hfree : Free E block L G (certificate r s hrs o)) :
    RootedGraphPatterns.Free (RootedStrictComplete.rootedFamily P E payload block L)
      (graph G o J) :=
  (RootedStrictComplete.model_iff P E payload block L (graph G o J) hpos).mpr
    (model P E payload block L G o J i hJ hG r s hrs hpayload hlegal hfree)

/-- The very same finite graph is hom-free for the ordinary compiled
family; arbitrary ordinary blowups therefore give density lower bounds. -/
theorem ordinary_homFree {q : ℕ} (P : RGraph (Fin q) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (G : RGraph (Roots ⊕ Data) 3) (o : Data) (J : RGraph Inner 3) (i : Inner)
    (hJ : P.HomFree J) (hG : RootShadow.IsOuter G) (r s : Roots) (hrs : r ≠ s)
    (hpayload : payload ∈ GuardedRootCode.candidates E G o)
    (hlegal : ∀ a, (GuardedRootCode.candidates E G a).Nonempty)
    (hfree : Free E block L G (certificate r s hrs o)) :
    familyHomFree (RootedStrictComplete.ordinaryFamily P E payload block L) (graph G o J) := by
  have hf := rooted_free P E payload block L hpos G o J i hJ hG r s hrs hpayload hlegal hfree
  exact RootedCanonicalFamily.canonical_familyHomFree _ _ _
    (RootedCanonicalPresentation.canonical_of_rooted_free _ _ hf)

end TuranUniversality.StructuralThree.PayloadSubstitution
