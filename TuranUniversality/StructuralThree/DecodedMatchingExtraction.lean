module

public import TuranUniversality.StructuralThree.DecodedMatchingCatalogue
public import TuranUniversality.Weighted.Matching

@[expose] public section

/-! # Actual partial matchings extracted from finite decoded rules

On any specified root-shadow pair-covered set, the two finite fork
catalogues make the actual decoded cross incidences into a `PartialMatching`.
The vertices and pairs are finite filters of the actual graph readouts.
No preselected matching or separate capacity hypothesis is supplied.
-/

namespace TuranUniversality.StructuralThree.DecodedMatchingExtraction

open DecodedGuardedPatterns DecodedMatchingCatalogue Weighted

universe u v w t
variable {Roots : Type u} {Data : Type v} {Kind : Type w} {Block : Type t}
  [DecidableEq Roots] [DecidableEq Data] [Fintype Kind] [DecidableEq Kind]
  [DecidableEq Block]

noncomputable def vertices (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (T : Finset Kind) (S : Finset Data) : Finset Data := by
  classical
  exact S.filter (DeclaredIn E G T)

@[simp] theorem mem_vertices (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (T : Finset Kind) (S : Finset Data) (a : Data) :
    a ∈ vertices E G T S ↔ a ∈ S ∧ DeclaredIn E G T a := by
  classical
  simp [vertices]

theorem vertices_subset (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (T : Finset Kind) (S : Finset Data) :
    vertices E G T S ⊆ S := fun _ h => ((mem_vertices E G T S _).mp h).1

theorem vertices_mono (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (T U : Finset Kind) (S : Finset Data) (h : T ⊆ U) :
    vertices E G T S ⊆ vertices E G U S := by
  intro a ha
  obtain ⟨ha, k, hk, hka⟩ := (mem_vertices E G T S a).mp ha
  exact (mem_vertices E G U S a).mpr ⟨ha,k,h hk,hka⟩

theorem vertices_disjoint (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (T U : Finset Kind) (S : Finset Data)
    (h : Disjoint T U) : Disjoint (vertices E G T S) (vertices E G U S) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨_, k, hk, hka⟩ := (mem_vertices E G T S a).mp ha
  obtain ⟨_, l, hl, hla⟩ := (mem_vertices E G U S a).mp hb
  have hkl : k = l := Finset.singleton_inj.mp (hka.symm.trans hla)
  exact Finset.disjoint_left.mp h hk (hkl ▸ hl)

@[simp] theorem mem_vertices_singleton (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (k : Kind) (S : Finset Data) (a : Data) :
    a ∈ vertices E G {k} S ↔ a ∈ S ∧ GuardedRootCode.candidates E G a = {k} := by
  simp [mem_vertices, DeclaredIn]

/-- Finite Boolean root-shadow pair coverage on the selected vertices. -/
def Covered (G : RGraph (Roots ⊕ Data) 3) (S : Finset Data) : Prop :=
  ∀ a ∈ S, ∀ c ∈ S, a ≠ c → RootShadow.Adjacent G a c

noncomputable def pairs (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G : RGraph (Roots ⊕ Data) 3) (T U : Finset Kind) (b : Block) (S : Finset Data) :
    Finset (Data × Data) := by
  classical
  exact (vertices E G T S ×ˢ vertices E G U S).filter
    (fun p => Relation block G b p.1 p.2)

omit [DecidableEq Block] in
@[simp] theorem mem_pairs (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G : RGraph (Roots ⊕ Data) 3) (T U : Finset Kind) (b : Block) (S : Finset Data)
    (p : Data × Data) :
    p ∈ pairs E block G T U b S ↔
      p.1 ∈ vertices E G T S ∧ p.2 ∈ vertices E G U S ∧ Relation block G b p.1 p.2 := by
  classical
  simp only [pairs, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- Both matching capacities are proved from the two actual finite fork
catalogues. The resulting pairs are exactly the actual typed incidences. -/
noncomputable def matching (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G I : RGraph (Roots ⊕ Data) 3)
    (T U : Finset Kind) (b : Block) (S : Finset Data)
    (hforward : catalogue T U b ⊆ L) (hbackward : catalogue U T b ⊆ L)
    (hfree : Free E block L G I) (hcover : Covered G S) :
    PartialMatching (vertices E G T S) (vertices E G U S) where
  pairs := pairs E block G T U b S
  left_mem := fun p hp => ((mem_pairs E block G T U b S p).mp hp).1
  right_mem := fun p hp => ((mem_pairs E block G T U b S p).mp hp).2.1
  left_injective := by
    intro p hp q hq heq
    obtain ⟨hpT,hpU,hpR⟩ := (mem_pairs E block G T U b S p).mp hp
    obtain ⟨hqT,hqU,hqR⟩ := (mem_pairs E block G T U b S q).mp hq
    have hpT' := (mem_vertices E G T S p.1).mp hpT
    have hpU' := (mem_vertices E G U S p.2).mp hpU
    have hqU' := (mem_vertices E G U S q.2).mp hqU
    apply Prod.ext heq
    exact right_unique E block L G I T U b hforward hfree p.1 p.2 q.2
      hpT'.2 hpU'.2 hqU'.2 hpR (heq ▸ hqR)
      (fun hne => hcover p.2 hpU'.1 q.2 hqU'.1 hne)
  right_injective := by
    intro p hp q hq heq
    obtain ⟨hpT,hpU,hpR⟩ := (mem_pairs E block G T U b S p).mp hp
    obtain ⟨hqT,hqU,hqR⟩ := (mem_pairs E block G T U b S q).mp hq
    have hpT' := (mem_vertices E G T S p.1).mp hpT
    have hpU' := (mem_vertices E G U S p.2).mp hpU
    have hqT' := (mem_vertices E G T S q.1).mp hqT
    apply Prod.ext _ heq
    exact left_unique E block L G I T U b hbackward hfree p.1 q.1 p.2
      hpT'.2 hqT'.2 hpU'.2 hpR (heq ▸ hqR)
      (fun hne => hcover p.1 hpT'.1 q.1 hqT'.1 hne)

@[simp] theorem matching_pairs (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G I : RGraph (Roots ⊕ Data) 3)
    (T U : Finset Kind) (b : Block) (S : Finset Data)
    (hf : catalogue T U b ⊆ L) (hb : catalogue U T b ⊆ L)
    (hfree : Free E block L G I) (hcover : Covered G S) :
    (matching E block L G I T U b S hf hb hfree hcover).pairs =
      pairs E block G T U b S := rfl

/-- Reduced positive support supplies exactly the coverage required by extraction. -/
theorem covered_of_reduced [Fintype Data]
    (G : RGraph (Roots ⊕ Data) 3) (x : Roots ⊕ Data → ℝ) (S : Finset Data)
    (houter : RootShadow.IsOuter G)
    (hred : FiniteDecoratedReduction.Reduced G RootedRandomReduction.dataVertices x)
    (hpos : ∀ a ∈ S, 0 < x (Sum.inr a)) : Covered G S := by
  intro a ha c hc hne
  exact ((RootedRandomReduction.reduced_iff_shadow G houter x).mp hred)
    a c (hpos a ha) (hpos c hc) hne

end TuranUniversality.StructuralThree.DecodedMatchingExtraction
