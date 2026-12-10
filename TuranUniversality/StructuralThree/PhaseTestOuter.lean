module

public import TuranUniversality.StructuralThree.ClockedPhaseTests
public import TuranUniversality.StructuralThree.PayloadSubstitutionScore

@[expose] public section

/-! # Ordinary phase tests retain no inner-edge contribution

Actual frame pinning forces the source roots into the roots of the host.
Since each test edge contains a root, all its homomorphisms use only outer
edges. Its density after actual inner substitution is therefore independent
of the substituted graph, with exactly the pushed-forward payload mass.
-/

namespace TuranUniversality.StructuralThree

open Weighted

universe u v w t

namespace OrdinaryCodeFrame

variable {Roots : Type u} {Kinds : Type v} [Fintype Roots] [DecidableEq Roots]

theorem isOuter (C : CodeSystem Roots Kinds) (A : Fin 3 → Kinds) :
    RootShadow.IsOuter (graph C A) := by
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
    have hc := (Finset.mem_powersetCard.mp hp).2
    obtain ⟨r,hr⟩ := Finset.card_pos.mp (by omega : 0 < p.card)
    exact ⟨r,Finset.mem_image.mpr ⟨r,hr,rfl⟩⟩
  · obtain ⟨i,_,he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
    have hc := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hp).1).2
    obtain ⟨r,hr⟩ := Finset.card_pos.mp (by omega : 0 < p.card)
    exact ⟨r,by simpa using hr⟩

end OrdinaryCodeFrame

namespace OrdinaryPhaseTests

variable {Roots : Type u} {Kinds : Type v} [Fintype Roots] [DecidableEq Roots]

theorem isOuter (C : CodeSystem Roots Kinds) (A : Fin 3 → Kinds)
    (baseline selected shared : Roots) : RootShadow.IsOuter (graph C A baseline selected shared) := by
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · exact OrdinaryCodeFrame.isOuter C A e he
  · rcases Finset.mem_union.mp he with he | he
    · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp he
      exact ⟨baseline,by simp⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact ⟨selected,by simp⟩
      · exact ⟨shared,by simp⟩

end OrdinaryPhaseTests

namespace RootedGraphSplit

variable {Roots : Type u} {Source : Type v} {Data : Type w}
  [DecidableEq Roots] [DecidableEq Source] [DecidableEq Data]

theorem hom_to_outer_of_root_images (F : RGraph (Roots ⊕ Source) 3)
    (H : RGraph (Roots ⊕ Data) 3) (hF : RootShadow.IsOuter F)
    (f : Roots ⊕ Source → Roots ⊕ Data)
    (hroot : ∀ r, ∃ s, f (Sum.inl r) = Sum.inl s) (hf : F.IsHom H f) :
    F.IsHom (outer H) f := by
  intro e he
  obtain ⟨r,hr⟩ := hF e he
  obtain ⟨s,hs⟩ := hroot r
  refine (mem_outer H _).mpr ⟨hf e he,s,?_⟩
  exact Finset.mem_toLeft.mpr (Finset.mem_image.mpr ⟨Sum.inl r,hr,hs⟩)

end RootedGraphSplit

namespace ClockedFixedParameters

open TuranUniversality.Computation Density

set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8000

variable {Data : Type u} [Fintype Data] [DecidableEq Data]

theorem Parameters.test_isOuter (p : Parameters) (b : Bool) : RootShadow.IsOuter (p.test b) :=
  OrdinaryPhaseTests.isOuter _ _ _ _ _

theorem Parameters.test_hom_iff_outer (p : Parameters) (β : BinaryWord) (b : Bool)
    (H : RGraph (p.Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
    (f : p.Roots ⊕ Fin 3 → p.Roots ⊕ Data) :
    (p.test b).IsHom H f ↔ (p.test b).IsHom (RootedGraphSplit.outer H) f := by
  constructor
  · intro hf
    have hroot := (p.test_hom_pins β b H hH f hf).1
    exact RootedGraphSplit.hom_to_outer_of_root_images (p.test b) H (p.test_isOuter b) f
      (fun r => ⟨r,hroot r⟩) hf
  · intro hf e he
    exact RootedGraphSplit.outer_edges_subset H (hf e he)

theorem Parameters.test_weightedDensity_outer (p : Parameters) (β : BinaryWord) (b : Bool)
    (H : RGraph (p.Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (p.rootedFamily β) H) (x : p.Roots ⊕ Data → ℝ) :
    (p.test b).weightedHomDensity H x =
      (p.test b).weightedHomDensity (RootedGraphSplit.outer H) x := by
  unfold RGraph.weightedHomDensity
  apply weightedMean_congr
  intro f
  simp only [RGraph.homIndicator, p.test_hom_iff_outer β b H hH f]

variable {Inner : Type v} [Fintype Inner] [DecidableEq Inner]

theorem Parameters.test_weightedDensity_substitution (p : Parameters) (β : BinaryWord) (b : Bool)
    (G : RGraph (p.Roots ⊕ Data) 3) (o : Data) (J : RGraph Inner 3)
    (hG : RootShadow.IsOuter G)
    (hH : RootedGraphPatterns.Free (p.rootedFamily β) (PayloadSubstitution.graph G o J))
    (z : p.Roots → ℝ) (x : Data → ℝ) (a : Inner → ℝ) (ha : ∑ i, a i = 1) :
    (p.test b).weightedHomDensity (PayloadSubstitution.graph G o J)
      (PayloadSubstitution.weights o z x a) = (p.test b).weightedHomDensity G (Sum.elim z x) := by
  rw [p.test_weightedDensity_outer β b _ hH,
    PayloadSubstitution.outer_part G o J hG]
  change (p.test b).weightedHomDensity
    (G.inverseImage (Sum.map id (PayloadSubstitution.collapse o)))
    (PayloadSubstitution.weights o z x a) = _
  rw [RGraph.weightedHomDensity_inverseImage, PayloadSubstitution.pushforward_weights o z x a ha]

end ClockedFixedParameters

end TuranUniversality.StructuralThree
