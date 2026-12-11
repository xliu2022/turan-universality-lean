module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.Halting
public import Mathlib.RingTheory.Algebraic.Defs

/-!
# Structural universality in hypergraph Turán theory

Theorem 1.3 of Heng Li and Xizhi Liu's V5 manuscript concerns finite forbidden
families of ordinary simple hypergraphs. In each uniformity at least three,
a nonhalting input gives one stable extremal profile. On a halting input the
extremal space splits into two disjoint compact phases, each homeomorphic to
the entire extremal space for the same inner forbidden three-graph.

The final theorem quantifies over the two algorithms. The definitions below
specify the binary evaluator, ordinary Turán density, and the topology and
edge-edit distance in the two conclusions.
-/

@[expose] public section

open scoped BigOperators symmDiff
open Filter Topology

namespace TuranUniversality

universe u v

/-- A simple uniform hypergraph consists of a finite set of edges, each an
unordered vertex subset of the indicated cardinality. -/
structure RGraph (V : Type u) [DecidableEq V] (r : ℕ) where
  edges : Finset (Finset V)
  uniform : ∀ e ∈ edges, e.card = r

/-- An injective map of vertices that preserves every edge. -/
def RGraph.IsEmbedding {V : Type u} {W : Type v}
    [DecidableEq V] [DecidableEq W] {r : ℕ}
    (F : RGraph V r) (H : RGraph W r) (f : V → W) : Prop :=
  Function.Injective f ∧ ∀ e ∈ F.edges, e.image f ∈ H.edges

namespace RGraph

variable {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W] {r : ℕ}

@[ext] theorem ext {G H : RGraph V r} (h : G.edges = H.edges) : G = H := by
  cases G
  cases H
  cases h
  rfl

instance : DecidableEq (RGraph V r) := fun G H =>
  if h : G.edges = H.edges then isTrue (ext h)
  else isFalse (fun h' => h (congrArg RGraph.edges h'))

/-- A homomorphism sends each edge onto an edge. -/
def IsHom (F : RGraph V r) (G : RGraph W r) (f : V → W) : Prop :=
  ∀ e ∈ F.edges, e.image f ∈ G.edges

end RGraph

/-- An ordinary finite simple uniform hypergraph on a numbered vertex set. -/
abbrev FiniteGraph (r : ℕ) := Σ n : ℕ, RGraph (Fin n) r

/-- The host contains no injective copy of any member of the forbidden family. -/
def familyFree {r : ℕ} {V : Type u} [DecidableEq V]
    (F : Finset (FiniteGraph r)) (G : RGraph V r) : Prop :=
  ∀ A ∈ F, ¬ ∃ f, A.2.IsEmbedding G f

/-- Nonnegative vertex weights with total mass one. -/
def ProbabilityWeights {V : Type u} [Fintype V] (x : V → ℝ) : Prop :=
  (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1

noncomputable section

/-- The largest edge count of an ordinary `F`-free simple uniform hypergraph
on `Fin n`, with zero as the default if there is no such host. -/
def extremalNumber {r k : ℕ} (F : RGraph (Fin k) r) (n : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun m => ∃ H : RGraph (Fin n) r,
    (¬ ∃ f, F.IsEmbedding H f) ∧ H.edges.card = m) (n.choose r)

/-- The ordinary binomial normalization `ex(n,F) / choose(n,r)`. -/
def extremalDensity {r k : ℕ} (F : RGraph (Fin k) r) (n : ℕ) : ℝ :=
  (extremalNumber F n : ℝ) / (n.choose r : ℝ)

/-- The infimum of the normalized extremal numbers for orders at least the rank. -/
def turanDensity {r k : ℕ} (F : RGraph (Fin k) r) : ℝ :=
  ⨅ n : ℕ, extremalDensity F (n + r)

namespace RGraph

variable {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W] {r : ℕ}

instance [Fintype V] (F : RGraph V r) (H : RGraph W r) (f : V → W) :
    Decidable (F.IsEmbedding H f) :=
  inferInstanceAs (Decidable (Function.Injective f ∧ ∀ e ∈ F.edges, e.image f ∈ H.edges))

end RGraph

namespace RGraph

variable {V : Type u} [DecidableEq V] [Fintype V] {r : ℕ}

/-- Explicit enumeration fixes the finite search used by the family extremal number. -/
def enumerate (V : Type u) [DecidableEq V] [Fintype V] (r : ℕ) : Finset (RGraph V r) :=
  ((Finset.univ : Finset V).powersetCard r).powerset.attach.image fun p =>
    ⟨p.val, fun _e he => (Finset.mem_powersetCard.mp
      (Finset.mem_powerset.mp p.property he)).2⟩

@[simp] theorem mem_enumerate (G : RGraph V r) : G ∈ enumerate V r := by
  let p : ((Finset.univ : Finset V).powersetCard r).powerset :=
    ⟨G.edges, Finset.mem_powerset.mpr (fun e he =>
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, G.uniform e he⟩)⟩
  exact Finset.mem_image.mpr ⟨p, Finset.mem_attach _ _, RGraph.ext rfl⟩

instance : Fintype (RGraph V r) := ⟨enumerate V r, mem_enumerate⟩

end RGraph

instance {r : ℕ} {V : Type u} [DecidableEq V] [Fintype V]
    (F : Finset (FiniteGraph r)) (G : RGraph V r) : Decidable (familyFree F G) :=
  inferInstanceAs (Decidable (∀ A ∈ F, ¬ ∃ f, A.2.IsEmbedding G f))

/-- Ordinary extremal number for a finite forbidden family. -/
def familyExtremalNumber {r : ℕ} (F : Finset (FiniteGraph r)) (n : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun m => ∃ G : RGraph (Fin n) r,
    familyFree F G ∧ G.edges.card = m) (n.choose r)

/-- Maximum edge count divided by the number of possible edges. -/
def familyExtremalDensity {r : ℕ} (F : Finset (FiniteGraph r)) (n : ℕ) : ℝ :=
  (familyExtremalNumber F n : ℝ) / (n.choose r : ℝ)

/-- The infimum of the normalized extremal numbers over orders at least the rank. -/
def familyTuranDensity {r : ℕ} (F : Finset (FiniteGraph r)) : ℝ :=
  ⨅ n : ℕ, familyExtremalDensity F (n + r)

end

namespace Effective

/-- An ordered triple of natural-number vertex labels. -/
abbrev Triple := ℕ × ℕ × ℕ

/-- A graph code records its number of vertices and a finite list of triples.
Order and repeated listed triples do not create directed edges or multiplicity. -/
abbrev GraphCode := ℕ × List Triple

/-- Forget the ordering and repeated vertices of one listed triple. -/
def tripleSet (t : Triple) : Finset ℕ := {t.1, t.2.1, t.2.2}

/-- Decode a finite simple three-uniform hypergraph. A listed triple creates
an edge exactly when it names three distinct vertices within the recorded
vertex range; every other listed triple is ignored. -/
def decodeGraph (g : GraphCode) : RGraph (Fin g.1) 3 where
  edges := (Finset.univ.powersetCard 3).filter fun e =>
    ∃ t ∈ g.2, e.image Fin.val = tripleSet t
  uniform := by
    intro e he
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

/-- The decoded three-graph together with its vertex count. -/
def decodeGraphCode (g : GraphCode) : FiniteGraph 3 := ⟨g.1, decodeGraph g⟩

namespace Uniform

/-- A rank-independent code records the vertex count and the listed edges. -/
abbrev Code := ℕ × List (List ℕ)

/-- Keep exactly the rank-sized vertex sets specified by the lists in the code. -/
def decode (r : ℕ) (g : Code) : RGraph (Fin g.1) r where
  edges := (Finset.univ.powersetCard r).filter fun e =>
    ∃ w ∈ g.2, w.length = r ∧ e.image Fin.val = w.toFinset
  uniform := by
    intro e he
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

/-- Attach the vertex count to the decoded graph. -/
def decodeFinite (r : ℕ) (g : Code) : FiniteGraph r := ⟨g.1, decode r g⟩

/-- Decode each listed graph and collect the results in a finite set. -/
noncomputable def decodeFamily (r : ℕ) (gs : List Code) : Finset (FiniteGraph r) := by
  classical
  exact (gs.map (decodeFinite r)).toFinset

end Uniform
end Effective

namespace Computation

open Nat.Partrec (Code)

/-- A literal finite word over the two-symbol alphabet. -/
abbrev BinaryWord := List Bool

/-- The numerical value of a little-endian word. This payload decoder does
not identify the input words themselves; the compiler accepts literal lists. -/
def binaryValue (w : BinaryWord) : ℕ :=
  w.foldr (fun b n => bif b then 2 * n + 1 else 2 * n) 0

/-- The tail of an input is interpreted as the standard natural-number code
of a Mathlib partial-recursive program. -/
def decodeProgram (w : BinaryWord) : Code :=
  Denumerable.ofNat Code (binaryValue w.tail)

/-- A leading true bit enables execution. The empty word and words with a
leading false bit are reserved divergent inputs. -/
def inputEnabled (w : BinaryWord) : Bool := w.head?.getD false

/-- Run the decoded partial-recursive program on zero when enabled; diverge
otherwise. Every partial-recursive program occurs among the enabled inputs. -/
def wordEval (w : BinaryWord) : Part ℕ :=
  bif inputEnabled w then (decodeProgram w).eval 0 else Part.none

/-- Halting means that the explicitly specified partial evaluation is defined. -/
def WordHalts (w : BinaryWord) : Prop := (wordEval w).Dom

end Computation

namespace RGraph

variable {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W] {r : ℕ}

instance (F : RGraph V r) (G : RGraph W r) (f : V → W) : Decidable (F.IsHom G f) :=
  inferInstanceAs (Decidable (∀ e ∈ F.edges, e.image f ∈ G.edges))

/-- The indicator that the given vertex map preserves edges. -/
noncomputable def homIndicator (F : RGraph V r) (G : RGraph W r) (f : V → W) : ℝ := by
  classical
  exact if F.IsHom G f then 1 else 0

/-- The single-edge test graph on exactly as many vertices as its rank. -/
def oneEdge (r : ℕ) : RGraph (Fin r) r where
  edges := {Finset.univ}
  uniform e he := by
    rw [Finset.mem_singleton] at he
    rw [he]
    exact Finset.card_fin r

end RGraph

namespace RGraph

variable {U V : Type*} [DecidableEq U] [DecidableEq V] {r : ℕ}

/-- Edges belonging to exactly one of two graphs on the same vertex set. -/
def edgeSymmDifference (G H : RGraph V r) : RGraph V r where
  edges := G.edges ∆ H.edges
  uniform e he := by
    rcases Finset.mem_symmDiff.mp he with h | h
    · exact G.uniform e h.1
    · exact H.uniform e h.1

end RGraph

/-- The number of differing edges divided by the vertex count to the power of the rank. -/
noncomputable def RGraph.normalizedEditDistance {V : Type u}
    [DecidableEq V] [Fintype V] {r : ℕ} (G H : RGraph V r) : ℝ :=
  ((G.edgeSymmDifference H).edges.card : ℝ) / (Fintype.card V : ℝ) ^ r

namespace Selector
/-- Expectation over the uniform distribution on a finite type. -/
noncomputable def mean {α : Type*} [Fintype α] (f : α → ℝ) : ℝ := 𝔼 x, f x
end Selector

/-- The fraction of vertex maps from the test graph to the host that preserve all edges. -/
noncomputable def RGraph.homDensity {V : Type u} {W : Type v}
    [DecidableEq V] [DecidableEq W] {r : ℕ} [Fintype V] [Fintype W]
    (F : RGraph V r) (G : RGraph W r) : ℝ := Selector.mean (F.homIndicator G)

namespace SetFamily

/-- One real coordinate for each finite test graph, with the product topology. -/
abbrev Profile (r : ℕ) := FiniteGraph r → ℝ

/-- The homomorphism-density coordinates of a finite graph. -/
noncomputable def profile {r : ℕ} (G : FiniteGraph r) : Profile r :=
  fun A => A.2.homDensity G.2

/-- Profiles realized by finite graphs of positive order. -/
noncomputable def finiteProfiles (r : ℕ) : Set (Profile r) :=
  {W | ∃ G : FiniteGraph r, 0 < G.1 ∧ W = profile G}

/-- Membership in the closure of the finite profiles. -/
def IsLimitProfile {r : ℕ} (W : Profile r) : Prop := W ∈ closure (finiteProfiles r)

/-- The coordinate measuring edge density. -/
def edgeTest (r : ℕ) : FiniteGraph r := ⟨r, RGraph.oneEdge r⟩

/-- Each forbidden graph has homomorphism density zero. -/
def Vanishes {r : ℕ} (F : Set (FiniteGraph r)) (W : Profile r) : Prop :=
  ∀ A ∈ F, W A = 0

/-- Limit profiles on which every member of the forbidden family vanishes. -/
def freeLimitProfiles {r : ℕ} (F : Set (FiniteGraph r)) : Set (Profile r) :=
  {W | IsLimitProfile W ∧ Vanishes F W}

/-- Free limit profiles whose edge density equals the ordinary Turán density. -/
noncomputable def extremalProfiles {r : ℕ} (F : Finset (FiniteGraph r)) : Set (Profile r) :=
  freeLimitProfiles (F : Set (FiniteGraph r)) ∩ {W | W (edgeTest r) = familyTuranDensity F}

end SetFamily

namespace Density

variable {A B V : Type*}

/-- The weight of one assignment of independent roles. -/
def productWeight [Fintype A] (x : V → ℝ) (f : A → V) : ℝ :=
  ∏ a, x (f a)

/-- Sum over role assignments with their product weights. -/
def weightedMean [Fintype A] [DecidableEq A] [Fintype V]
    (x : V → ℝ) (F : (A → V) → ℝ) : ℝ := ∑ f, productWeight x f * F f

/-- The real-valued indicator of a proposition. -/
noncomputable def truth (p : Prop) : ℝ := by classical exact if p then 1 else 0

end Density

/-- A finite collection of allowed edge patterns, recording each role with multiplicity. -/
structure FiniteRolePattern (R : Type*) (r : ℕ) where
  edges : Finset (Multiset R)
  uniform : ∀ m ∈ edges, m.card = r

namespace FiniteRolePattern

variable {R V W : Type*} [DecidableEq R] [DecidableEq V] [DecidableEq W]
variable [Fintype V] {r : ℕ}

/-- Use exactly the edges whose assigned roles form an allowed multiset. -/
def graph (P : FiniteRolePattern R r) (ρ : V → R) : RGraph V r where
  edges := (Finset.univ.powersetCard r).filter (fun e => e.val.map ρ ∈ P.edges)
  uniform _e he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

end FiniteRolePattern

namespace FiniteRolePattern

variable {R U V : Type*} [DecidableEq R] [DecidableEq U] [DecidableEq V]
variable [Fintype R] [Fintype U] [Fintype V] {r : ℕ}

/-- Every edge of the test graph has an allowed multiset of roles. -/
def Compatible (P : FiniteRolePattern R r) (H : RGraph U r) (θ : U → R) : Prop :=
  ∀ e ∈ H.edges, e.val.map θ ∈ P.edges

/-- The probability that an independent assignment of roles is compatible. -/
noncomputable def coordinate (P : FiniteRolePattern R r) (H : RGraph U r) (z : R → ℝ) : ℝ :=
  Density.weightedMean z (fun θ => Density.truth (P.Compatible H θ))

/-- The homomorphism-density profile determined by the pattern and its role weights. -/
noncomputable def profile (P : FiniteRolePattern R r) (z : R → ℝ) : SetFamily.Profile r :=
  fun H => P.coordinate H.2 z

end FiniteRolePattern

namespace PartitionRounding

variable {V : Type u} {A : Type v} [Fintype V] [DecidableEq V]
  [Fintype A] [DecidableEq A]

/-- The number of original vertices assigned the given role. -/
def fiberSize (ρ : V → A) (a : A) : ℕ := (Finset.univ.filter fun v => ρ v = a).card

end PartitionRounding

end TuranUniversality

namespace TuranUniversality.Registry.Structural

/-- A fixed balanced rounding for the role proportions, valid at every order. -/
def BalancedCounts {k : ℕ} (z : Fin k → ℝ) (d : ℕ → Fin k → ℕ) : Prop :=
  ∀ n, (∑ a, d n a) = n ∧
    ∀ a, d n a = ⌊(n : ℝ) * z a⌋₊ ∨ d n a = ⌈(n : ℝ) * z a⌉₊

/-- Every ordinary near-extremal free sequence is close, on its original
vertex set, to the same finite multiset pattern with the fixed class sizes. -/
def StableWithPattern {r k : ℕ} (F : Finset (FiniteGraph r))
    (P : FiniteRolePattern (Fin k) r) (d : ℕ → Fin k → ℕ) : Prop :=
  ∀ (n : ℕ → ℕ) (G : ∀ i, RGraph (Fin (n i)) r),
    (∀ i, 0 < n i) → Tendsto n atTop atTop →
    (∀ i, familyFree F (G i)) →
    Tendsto (fun i => (RGraph.oneEdge r).homDensity (G i)) atTop
      (𝓝 (familyTuranDensity F)) →
    ∃ θ : ∀ i, Fin (n i) → Fin k,
      (∀ i a, PartitionRounding.fiberSize (θ i) a = d (n i) a) ∧
      Tendsto (fun i => (G i).normalizedEditDistance (P.graph (θ i))) atTop (𝓝 0)

end TuranUniversality.Registry.Structural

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

/-- The same forbidden three-graph compiler detects halting at a fixed rational density. -/
def InnerDichotomy (inner : Computation.BinaryWord → Effective.GraphCode) : Prop :=
  ∃ τ : ℚ, 0 < τ ∧ τ < 1 ∧
    ∀ β,
      (Effective.decodeGraph (inner β)).edges.Nonempty ∧
      (turanDensity (Effective.decodeGraph (inner β)) = (τ : ℝ) ↔
        ¬ Computation.WordHalts β) ∧
      ((τ : ℝ) < turanDensity (Effective.decodeGraph (inner β)) ↔
        Computation.WordHalts β)

/-- Fix the threshold, role pattern, proportions, rounding and tests before choosing the word. -/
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

/-- Apply the rank specification to the finite family decoded from the compiler output. -/
def RankSpecification (r : ℕ)
    (inner : Computation.BinaryWord → Effective.GraphCode)
    (compiler : Computation.BinaryWord → List Effective.Uniform.Code) : Prop :=
  FamilyRankSpecification r inner
    (fun β => Effective.Uniform.decodeFamily r (compiler β))

/-- One jointly computable compiler realizes the rank specification and is primitive recursive in the word at each fixed rank. -/
def StatementFor (inner : Computation.BinaryWord → Effective.GraphCode) : Prop :=
  ∃ compiler : ℕ → Computation.BinaryWord → List Effective.Uniform.Code,
    Computable₂ compiler ∧
    (∀ r, 3 ≤ r → Primrec (compiler r)) ∧
    ∀ r, 3 ≤ r → RankSpecification r inner (compiler r)

end StructuralV5

/-- One primitive-recursive inner compiler supplies the forbidden three-graph
whose extremal space occurs in both phases, at every uniformity. -/
def structuralV5Statement : Prop :=
  ∃ inner : Computation.BinaryWord → Effective.GraphCode,
    Primrec inner ∧ StructuralV5.InnerDichotomy inner ∧
      StructuralV5.StatementFor inner

/-- V5 Theorem 1.3. For every rank at least three, a nonhalting word gives a
unique stable extremal profile at a fixed algebraic density. A halting word
gives a strictly larger density and two compact phases with distinct test values. -/
theorem structural_v5_main_theorem : structuralV5Statement := by
  sorry

end TuranUniversality.Registry
