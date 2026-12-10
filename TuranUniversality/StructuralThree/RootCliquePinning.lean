module

public import TuranUniversality.StructuralThree.CodeCliqueBound
public import TuranUniversality.StructuralThree.RootScalar
public import TuranUniversality.StructuralThree.RootedGraphSplit
public import TuranUniversality.Hypergraph.Clique

@[expose] public section

/-! # A large ordinary root clique cannot use data positions

The proof only uses actual missing perfect matchings and an actual uniform
forbidden clique in the data-only graph. It imposes no rooting on the
homomorphism being analyzed.
-/

namespace TuranUniversality.StructuralThree.RootCliquePinning

open Weighted RootedGraphSplit

universe u v w
variable {Roots : Type u} {Data : Type v} {Kinds : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Data] [DecidableEq Data]
  (C : CodeSystem Roots Kinds) (G : RGraph (Roots ⊕ Data) 3)

theorem cliqueSet_card_lt_of_homFree {h : ℕ}
    {V : Type*} [Fintype V] [DecidableEq V] (K : RGraph V 3)
    (hfree : (RGraph.clique (Fin h) 3).HomFree K) (S : Finset V)
    (hS : S.powersetCard 3 ⊆ K.edges) : S.card < h := by
  by_contra hn
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (le_of_not_gt hn)
  have hc : K.IsCliqueSet h T := ⟨hT, (Finset.powersetCard_mono hTS).trans hS⟩
  obtain ⟨f, hf⟩ := hc.exists_embedding K
  exact hfree ⟨f, hf.2⟩

/-- If q is greater than twice the maximum inner clique size, all q
vertices of any actual ordinary q-clique are roots. -/
theorem clique_roots_only {h : ℕ} (hh : 3 ≤ h)
    (hq : 2*(h-1) < Fintype.card Roots)
    (hinner : (RGraph.clique (Fin h) 3).HomFree (inner G))
    (hcodes : ∀ d : Data, ∃ A : Kinds, GuardedRootCode.CodeCompatible (codePairs C) G d A)
    (S : Finset (Roots ⊕ Data)) (hS : G.IsCliqueSet (Fintype.card Roots) S) : S.toRight = ∅ := by
  let D := S.toRight.image (Sum.inr : Data → Roots ⊕ Data)
  have hDS : D ⊆ S := by
    rintro v hv
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_toRight.mp hd
  have hDclique : D.powersetCard 3 ⊆ (inner G).edges := by
    intro e he
    have hes := (Finset.mem_powersetCard.mp he).1
    refine (GuardedEndpointModel.mem_innerPart G e).mpr ⟨?_, ?_⟩
    · exact hS.2 ((Finset.powersetCard_mono hDS) he)
    · apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨d, _, hd⟩ := Finset.mem_image.mp (hes (Finset.mem_toLeft.mp hr))
      cases hd
  have hDcard := cliqueSet_card_lt_of_homFree (inner G) hinner D hDclique
  have hDc : D.card = S.toRight.card := Finset.card_image_of_injective _ Sum.inr_injective
  rw [hDc] at hDcard
  by_contra hn
  obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr hn
  obtain ⟨A, hA⟩ := hcodes d
  have hR (a : Roots) (ha : a ∈ S.toLeft) (b : Roots) (hb : b ∈ S.toLeft) (hab : a ≠ b) :
      ({a,b} : Finset Roots) ∈ (C.missing A).code := by
    apply hA a b hab
    apply hS.2
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_, by simp [hab]⟩
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact Finset.mem_toLeft.mp ha
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact Finset.mem_toLeft.mp hb
    · have heq := Finset.mem_singleton.mp hv
      rw [heq]
      exact Finset.mem_toRight.mp hd
  have hhalf := (C.missing A).code_clique_card_le_half S.toLeft hR
  have hc := S.card_toLeft_add_card_toRight
  rw [hS.1] at hc
  omega

end TuranUniversality.StructuralThree.RootCliquePinning
