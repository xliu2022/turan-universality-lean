module

public import TuranUniversality.StructuralThree.EndpointPatternLegality
public import TuranUniversality.Hypergraph.FiniteBasis

@[expose] public section

/-! # Actual rooted positive patterns with private inner partners

A finite outer graph and a set of marked core positions expand to two actual
three-graphs on one finite carrier. Each marked position gets two private
data slots. Homomorphisms fix every named root and send data slots to data;
they do not impose unrelated injectivity on the private partners.

The exact realization theorem turns existential inner-edge certificates into
ordinary edge-preserving maps for these two actual edge colors. It is still
a rooted, two-color construction, not unlabelled root elimination.
-/

namespace TuranUniversality.StructuralThree.RootedPositivePatterns

universe u v w
structure Pattern (Roots : Type u) (Core : Type v)
    [DecidableEq Roots] [DecidableEq Core] where
  outer : RGraph (Roots ⊕ Core) 3
  endpoints : Finset Core

variable {Roots : Type u} {Core : Type v} {Data : Type w}
  [DecidableEq Roots] [DecidableEq Core] [DecidableEq Data]

@[ext] theorem Pattern.ext {P Q : Pattern Roots Core}
    (ho : P.outer = Q.outer) (he : P.endpoints = Q.endpoints) : P = Q := by
  cases P
  cases Q
  cases ho
  cases he
  rfl

@[instance_reducible] def patternDecidableEq : DecidableEq (Pattern Roots Core) := fun P Q =>
  if ho : P.outer = Q.outer then
    if he : P.endpoints = Q.endpoints then isTrue (Pattern.ext ho he)
    else isFalse (fun h => he (congrArg Pattern.endpoints h))
  else isFalse (fun h => ho (congrArg Pattern.outer h))

attribute [instance] patternDecidableEq

def DataOnly (J : RGraph (Roots ⊕ Data) 3) : Prop :=
  ∀ e ∈ J.edges, e.toLeft = ∅

theorem DataOnly.mem_inr {J : RGraph (Roots ⊕ Data) 3} (h : DataOnly J)
    {e : Finset (Roots ⊕ Data)} (he : e ∈ J.edges) {v : Roots ⊕ Data} (hv : v ∈ e) :
    ∃ a : Data, v = Sum.inr a := by
  cases v with
  | inr a => exact ⟨a, rfl⟩
  | inl i =>
      have hi : i ∈ e.toLeft := Finset.mem_toLeft.mpr hv
      rw [h e he] at hi
      exact False.elim (Finset.notMem_empty i hi)

/-- Uniformity supplies exactly two actual private partners; neither a
default data vertex nor a global injectivity assumption is used. -/
theorem endpoint_iff_private_partners (J : RGraph (Roots ⊕ Data) 3)
    (hJ : DataOnly J) (a : Data) :
    EndpointPatternLegality.HasInnerEdge J (Sum.inr a) ↔
      ∃ b c : Data, ({Sum.inr a, Sum.inr b, Sum.inr c} : Finset (Roots ⊕ Data)) ∈ J.edges := by
  constructor
  · rintro ⟨e, he, ha⟩
    have hcard : (e.erase (Sum.inr a)).card = 2 := by
      rw [Finset.card_erase_of_mem ha, J.uniform e he]
    obtain ⟨v, w, _, hvw⟩ := Finset.card_eq_two.mp hcard
    have hv : v ∈ e := Finset.mem_of_mem_erase (hvw.symm ▸ (by simp : v ∈ ({v, w} : Finset _)))
    have hw : w ∈ e := Finset.mem_of_mem_erase (hvw.symm ▸ (by simp : w ∈ ({v, w} : Finset _)))
    obtain ⟨b, rfl⟩ := hJ.mem_inr he hv
    obtain ⟨c, rfl⟩ := hJ.mem_inr he hw
    refine ⟨b, c, ?_⟩
    have heq : e = {Sum.inr a, Sum.inr b, Sum.inr c} := by
      calc
        e = insert (Sum.inr a) (e.erase (Sum.inr a)) := (Finset.insert_erase ha).symm
        _ = _ := by rw [hvw]
    exact heq ▸ he
  · rintro ⟨b, c, he⟩
    exact ⟨_, he, by simp⟩

namespace Pattern

variable (P : Pattern Roots Core)

/-- Two separate formal data slots for every marked core position. -/
abbrev DataSlots := Core ⊕ (↥P.endpoints × Bool)

def coreMap : Roots ⊕ Core → Roots ⊕ P.DataSlots :=
  Sum.map id Sum.inl

theorem coreMap_injective : Function.Injective P.coreMap := by
  intro a b h
  cases a <;> cases b
  · simpa [coreMap] using h
  · simp [coreMap] at h
  · simp [coreMap] at h
  · simpa [coreMap] using h

def outerGraph : RGraph (Roots ⊕ P.DataSlots) 3 where
  edges := P.outer.edges.image (fun e => e.image P.coreMap)
  uniform e he := by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.card_image_of_injective _ P.coreMap_injective]
    exact P.outer.uniform d hd

def privateEdge (a : ↥P.endpoints) : Finset (Roots ⊕ P.DataSlots) :=
  {Sum.inr (Sum.inl a.val), Sum.inr (Sum.inr (a, false)), Sum.inr (Sum.inr (a, true))}

theorem privateEdge_card (a : ↥P.endpoints) : (P.privateEdge a).card = 3 := by
  simp [privateEdge]

def innerGraph : RGraph (Roots ⊕ P.DataSlots) 3 where
  edges := Finset.univ.image P.privateEdge
  uniform e he := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
    exact P.privateEdge_card a

/-- A map preserving the distinguished roots and the data sort. -/
def rootedMap (f : P.DataSlots → Data) : Roots ⊕ P.DataSlots → Roots ⊕ Data :=
  Sum.map id f

def Realizes (G J : RGraph (Roots ⊕ Data) 3) : Prop :=
  ∃ f : P.DataSlots → Data,
    P.outerGraph.IsHom G (P.rootedMap f) ∧ P.innerGraph.IsHom J (P.rootedMap f)

/-- The lifted outer graph has exactly the original edge-preservation test. -/
theorem outer_hom_iff (G : RGraph (Roots ⊕ Data) 3) (f : P.DataSlots → Data) :
    P.outerGraph.IsHom G (P.rootedMap f) ↔
      P.outer.IsHom G (Sum.map id (fun a => f (Sum.inl a))) := by
  constructor
  · intro h e he
    have hi := h (e.image P.coreMap) (Finset.mem_image.mpr ⟨e, he, rfl⟩)
    simpa [rootedMap, coreMap, Finset.image_image, Function.comp_def, Sum.map_map] using hi
  · intro h e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    simpa [rootedMap, coreMap, Finset.image_image, Function.comp_def, Sum.map_map] using h d hd

theorem privateEdge_image (f : P.DataSlots → Data) (a : ↥P.endpoints) :
    (P.privateEdge a).image (P.rootedMap f) =
      {Sum.inr (f (Sum.inl a.val)), Sum.inr (f (Sum.inr (a, false))),
        Sum.inr (f (Sum.inr (a, true)))} := by
  simp [privateEdge, rootedMap]

theorem inner_hom_iff (J : RGraph (Roots ⊕ Data) 3) (f : P.DataSlots → Data) :
    P.innerGraph.IsHom J (P.rootedMap f) ↔
      ∀ a : ↥P.endpoints,
        ({Sum.inr (f (Sum.inl a.val)), Sum.inr (f (Sum.inr (a, false))),
          Sum.inr (f (Sum.inr (a, true)))} : Finset (Roots ⊕ Data)) ∈ J.edges := by
  constructor
  · intro h a
    have he := h (P.privateEdge a) (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
    simpa only [privateEdge_image] using he
  · intro h e he
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
    simpa only [privateEdge_image] using h a

/-- Exact conversion from positive endpoint witnesses to homomorphisms of
the two concrete finite graphs, with named roots fixed. -/
theorem realizes_iff (G J : RGraph (Roots ⊕ Data) 3) (hJ : DataOnly J) :
    P.Realizes G J ↔
      ∃ f : Core → Data, P.outer.IsHom G (Sum.map id f) ∧
        ∀ a ∈ P.endpoints, EndpointPatternLegality.HasInnerEdge J (Sum.inr (f a)) := by
  constructor
  · rintro ⟨f, houter, hinner⟩
    refine ⟨fun a => f (Sum.inl a), (P.outer_hom_iff G f).mp houter, ?_⟩
    intro a ha
    apply (endpoint_iff_private_partners J hJ _).mpr
    exact ⟨f (Sum.inr (⟨a, ha⟩, false)), f (Sum.inr (⟨a, ha⟩, true)),
      (P.inner_hom_iff J f).mp hinner ⟨a, ha⟩⟩
  · rintro ⟨f, houter, hend⟩
    have hpartners : ∀ a : ↥P.endpoints, ∃ b c : Data,
        ({Sum.inr (f a.val), Sum.inr b, Sum.inr c} : Finset (Roots ⊕ Data)) ∈ J.edges := by
      intro a
      exact (endpoint_iff_private_partners J hJ _).mp (hend a.val a.property)
    choose b c hbc using hpartners
    let g : P.DataSlots → Data := Sum.elim f (fun p => if p.2 then c p.1 else b p.1)
    refine ⟨g, (P.outer_hom_iff G g).mpr houter, (P.inner_hom_iff J g).mpr ?_⟩
    intro a
    exact hbc a

/-- Actual two-color realization is monotone under edge addition. -/
theorem Realizes.mono {G J H K : RGraph (Roots ⊕ Data) 3}
    (hGH : G.edges ⊆ H.edges) (hJK : J.edges ⊆ K.edges) (h : P.Realizes G J) :
    P.Realizes H K := by
  obtain ⟨f, ho, hi⟩ := h
  exact ⟨f, fun e he => hGH (ho e he), fun e he => hJK (hi e he)⟩

variable [Fintype Roots] [Fintype Core]

/-- The carrier bound counts each private partner separately before mapping. -/
theorem vertex_card : Fintype.card (Roots ⊕ P.DataSlots) =
    Fintype.card Roots + Fintype.card Core + 2 * P.endpoints.card := by
  simp [DataSlots, Nat.add_assoc, Nat.mul_comm]

end Pattern

variable [Fintype Roots] [Fintype Core]

/-- Concrete finite enumeration of all rooted positive patterns on this core. -/
def enumerate : Finset (Pattern Roots Core) :=
  (RGraph.enumerate (Roots ⊕ Core) 3 ×ˢ (Finset.univ : Finset Core).powerset).image
    (fun p => ⟨p.1, p.2⟩)

@[simp] theorem mem_enumerate (P : Pattern Roots Core) : P ∈ enumerate := by
  apply Finset.mem_image.mpr
  exact ⟨(P.outer, P.endpoints), Finset.mem_product.mpr
    ⟨RGraph.mem_enumerate _, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩, rfl⟩

@[instance_reducible] def patternFintype : Fintype (Pattern Roots Core) :=
  ⟨enumerate, mem_enumerate⟩

attribute [instance] patternFintype

end TuranUniversality.StructuralThree.RootedPositivePatterns
