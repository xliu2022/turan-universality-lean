module

public import TuranUniversality.StructuralThree.GuardedMixedGrammar
public import TuranUniversality.StructuralThree.InnerEndpoints

@[expose] public section

/-! # Edge-positive endpoint patterns, independent of all vertex weights

Here a positive pattern means a pattern witnessed by present edges. Its
vertices may have zero weight. This is distinct from `PositiveMixedLegal`,
which tests witnesses only on positive-weight vertices.

The marked outer core has one existential inner-edge certificate. During
literal outer-row copying, the selected endpoint supplies a new certificate
with its own private partners. The entire original inner graph is retained;
no cleaning or positive-weight assumption is necessary.

The families of uncoloured outer patterns and marked patterns remain
parameters. Compiling all of the manuscript's typed and rooted rules into
these families is a separate obligation.
-/

namespace TuranUniversality.StructuralThree.EndpointPatternLegality

universe u v
variable {V : Type u} {C : Type v} [DecidableEq V] [DecidableEq C]

/-- An actual inner edge through a vertex, including a zero-weight edge. -/
def HasInnerEdge (J : RGraph V 3) (v : V) : Prop :=
  ∃ e ∈ J.edges, v ∈ e

@[simp] theorem hasInnerEdge_iff_mem_endpoints (J : RGraph V 3) (v : V) :
    HasInnerEdge J v ↔ v ∈ InnerEndpoints.endpoints J :=
  (InnerEndpoints.mem_endpoints J v).symm

/-- The two other vertices of the certifying inner edge are private
partners, not designated positions of the outer pattern. -/
def EndpointWitness (P : RGraph C 3) (marked : C)
    (G J : RGraph V 3) : Prop :=
  ∃ f : C → V, P.IsHom G f ∧ HasInnerEdge J (f marked)

def EndpointFree (P : RGraph C 3) (marked : C)
    (G J : RGraph V 3) : Prop :=
  ¬ EndpointWitness P marked G J

def MarkedFree (M : Finset MarkedOuterPattern) (G J : RGraph V 3) : Prop :=
  ∀ A ∈ M, EndpointFree A.outer A.endpoint G J

/-- Ordinary edge-positive legality, with outer and inner edge roles kept
separate. Every target vertex is tested, regardless of its weight. -/
def MixedLegal (F : Finset (FiniteGraph 3)) (M : Finset MarkedOuterPattern)
    (G J : RGraph V 3) : Prop :=
  familyHomFree F G ∧ MarkedFree M G J

theorem HasInnerEdge.of_edge_subset (J K : RGraph V 3)
    (hsub : K.edges ⊆ J.edges) {v : V} (h : HasInnerEdge K v) :
    HasInnerEdge J v := by
  obtain ⟨e, he, hv⟩ := h
  exact ⟨e, hsub he, hv⟩

/-- Inner-edge deletion cannot create an edge-positive endpoint witness. -/
theorem MixedLegal.of_inner_subgraph
    (F : Finset (FiniteGraph 3)) (M : Finset MarkedOuterPattern)
    (G J K : RGraph V 3) (hsub : K.edges ⊆ J.edges)
    (hlegal : MixedLegal F M G J) : MixedLegal F M G K := by
  refine ⟨hlegal.1, ?_⟩
  intro A hA
  rintro ⟨f, hf, he⟩
  exact hlegal.2 A hA ⟨f, hf, HasInnerEdge.of_edge_subset J K hsub he⟩

/-- An unweighted prohibition also forbids every positive-weight witness. -/
theorem EndpointFree.positive
    (P : RGraph C 3) (marked : C) (G J : RGraph V 3)
    (hfree : EndpointFree P marked G J) (x : V → ℝ) :
    PositiveEndpointFree P marked G J x := by
  rintro ⟨f, hf, _, e, he, hmarked, _⟩
  exact hfree ⟨f, hf, e, he, hmarked⟩

theorem MixedLegal.positive
    (F : Finset (FiniteGraph 3)) (M : Finset MarkedOuterPattern)
    (G J : RGraph V 3) (hlegal : MixedLegal F M G J) (x : V → ℝ) :
    PositiveMixedLegal F M G J x := by
  refine ⟨PositiveHomFree.of_familyHomFree F G x hlegal.1, ?_⟩
  intro A hA
  exact EndpointFree.positive A.outer A.endpoint G J (hlegal.2 A hA) x

section Rooted

variable {Roots Data : Type*}
  [Fintype Roots] [Fintype Data] [DecidableEq Roots] [DecidableEq Data]

/-- Copying an endpoint's outer row preserves a marked forbidden pattern.
The certificate is reselected at the old endpoint; its private partners
are never collapsed. Neither its weight nor their weights matter. -/
theorem EndpointFree.clone
    (P : RGraph C 3) (marked : C)
    (G J : RGraph (Roots ⊕ Data) 3)
    (U : Finset Data) (picked : Data)
    (hJ : ∀ e ∈ J.edges, e ⊆ U.image Sum.inr)
    (hp : HasInnerEdge J (Sum.inr picked))
    (hfree : EndpointFree P marked G J) :
    EndpointFree P marked (GuardedRootClone.graph G U picked) J := by
  rintro ⟨f, hf, e, he, hmarked⟩
  obtain ⟨a, ha, hfa⟩ := Finset.mem_image.mp (hJ e he hmarked)
  have hpoint : GuardedRootClone.collapse U picked (f marked) = Sum.inr picked := by
    rw [← hfa]
    exact GuardedRootClone.collapse_data_mem U picked a ha
  apply hfree
  refine ⟨GuardedRootClone.collapse U picked ∘ f,
    (GuardedRootClone.graph_hom G U picked).comp hf, ?_⟩
  change HasInnerEdge J (GuardedRootClone.collapse U picked (f marked))
  rw [hpoint]
  exact hp

/-- Literal outer-row cloning preserves both edge-positive forbidden
families while keeping every original inner edge. -/
theorem MixedLegal.clone
    (F : Finset (FiniteGraph 3)) (M : Finset MarkedOuterPattern)
    (G J : RGraph (Roots ⊕ Data) 3)
    (U : Finset Data) (picked : Data)
    (hJ : ∀ e ∈ J.edges, e ⊆ U.image Sum.inr)
    (hp : HasInnerEdge J (Sum.inr picked))
    (hlegal : MixedLegal F M G J) :
    MixedLegal F M (GuardedRootClone.graph G U picked) J := by
  refine ⟨familyHomFree_of_hom F _ G
    (GuardedRootClone.graph_hom G U picked) hlegal.1, ?_⟩
  intro A hA
  exact EndpointFree.clone A.outer A.endpoint G J U picked hJ hp (hlegal.2 A hA)

/-- Membership in the actual endpoint set supplies the certificate needed
for cloning, including endpoints incident only with zero-product edges. -/
theorem MixedLegal.clone_of_mem_endpoints
    (F : Finset (FiniteGraph 3)) (M : Finset MarkedOuterPattern)
    (G J : RGraph (Roots ⊕ Data) 3)
    (U : Finset Data) (picked : Data)
    (hJ : ∀ e ∈ J.edges, e ⊆ U.image Sum.inr)
    (hp : Sum.inr picked ∈ InnerEndpoints.endpoints J)
    (hlegal : MixedLegal F M G J) :
    MixedLegal F M (GuardedRootClone.graph G U picked) J :=
  MixedLegal.clone F M G J U picked hJ
    ((hasInnerEdge_iff_mem_endpoints J (Sum.inr picked)).2 hp) hlegal

end Rooted

end TuranUniversality.StructuralThree.EndpointPatternLegality
