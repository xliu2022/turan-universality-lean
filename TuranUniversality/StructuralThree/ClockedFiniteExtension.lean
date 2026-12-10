module

public import TuranUniversality.StructuralThree.ClockedRoleFrames
public import TuranUniversality.Structural.CanonicalRestriction

@[expose] public section

/-! # A finite role-frame criterion for one-vertex extension

Every failed role of a new vertex has an actual bounded witness. One
three-code frame synchronizes all the old vertices in the union of these
witnesses. The original finite forbidden family then rules out simultaneous
failure of every role. No consistency of separately chosen small rooted
presentations is assumed.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedFixedParameters

open Effective TuranUniversality.Computation RootedCanonicalClass RootedCanonicalPresentation

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def Parameters.roleWitnessSize (p : Parameters) (β : BinaryWord) : ℕ :=
  (Fintype.card p.Roots+1)*RootedRoleWitness.vertexBound (p.rootedFamily β)

def Parameters.extensionFrameOrder (p : Parameters) (β : BinaryWord) : ℕ :=
  p.roleWitnessSize β + Fintype.card p.Roots + 4

omit [Fintype V] in
theorem Parameters.HasRoleFrame.mono (p : Parameters)
    (G H : RGraph V 3) (θ : V → Option p.Roots) (S : Finset V)
    (hframe : p.HasRoleFrame G θ S) (hGH : G.edges ⊆ H.edges) :
    p.HasRoleFrame H θ S := by
  obtain ⟨f,hf,hr,hd⟩ := hframe
  exact ⟨f,(fun e he => hGH (hf e he)),
    (fun y hy r hr' e he => hGH (hr y hy r hr' e he)),
    (fun y hy hy' r => by obtain ⟨s,hs⟩ := hd y hy hy' r; exact ⟨s,hGH hs⟩)⟩

/-- A bounded induced subgraph contains the frame and the failures of all
possible roles of the new vertex. Its own legal presentation contradicts
the relevant failure witness after the frame has synchronized the roles. -/
theorem Parameters.canonical_of_roleFrames (p : Parameters) (β : BinaryWord)
    (G : RGraph V 3) (v : V) (θ : V → Option p.Roots) (M : ℕ)
    (hfree : familyFree (RootedCanonicalFamily.family (p.rootedFamily β) M) G)
    (hcut : p.extensionFrameOrder β ≤ M)
    (hframes : ∀ S : Finset V, v ∉ S → S.card ≤ p.roleWitnessSize β →
      p.HasRoleFrame G θ S) :
    Canonical (p.rootedFamily β) G := by
  classical
  by_contra hbad
  obtain ⟨E,S,hvS,hS,hE,hfail⟩ :=
    RootedRoleWitness.all_roles_witness (p.rootedFamily β) G v θ hbad
  obtain ⟨f,hf,hr,hd⟩ := hframes S hvS hS
  let U : Finset V := Finset.univ.image f
  let T : Finset V := insert v (S ∪ U)
  have hvT : v ∈ T := Finset.mem_insert_self _ _
  have hST : S ⊆ T := fun _ hy => Finset.mem_insert_of_mem (Finset.mem_union_left _ hy)
  have hfT (a : p.Roots ⊕ Fin 3) : f a ∈ T :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩))
  have hU : U.card ≤ Fintype.card p.Roots + 3 :=
    Finset.card_image_le.trans_eq (by simp)
  have hT : T.card ≤ M := by
    change (insert v (S ∪ U)).card ≤ M
    have hins := Finset.card_insert_le v (S ∪ U)
    have hun := Finset.card_union_le S U
    change S.card ≤ p.roleWitnessSize β at hS
    unfold extensionFrameOrder at hcut
    omega
  have hind := RootedCanonicalFamily.canonical_induced_of_free
    (p.rootedFamily β) M G hfree T hT
  have hw : Canonical (p.rootedFamily β) (G.within T) :=
    hind.of_hom (G.within_projection T ⟨v,hvT⟩)
  obtain ⟨σ,hσ⟩ := (canonical_iff_presents (p.rootedFamily β) (G.within T)).mp hw
  have hlocal : p.HasRoleFrame (G.within T) θ S := by
    refine ⟨f,hf.within T hfT,?_,?_⟩
    · intro y hy r hyr
      apply (hr y hy r hyr).within T
      intro a
      by_cases ha : a = Sum.inl r
      · subst a
        simpa only [Function.update_self] using hST hy
      · simpa only [Function.update_of_ne ha] using hfT a
    · intro y hy hyd r
      obtain ⟨s,he⟩ := hd y hy hyd r
      refine ⟨s,(G.mem_within T _).mpr ⟨he,?_⟩⟩
      intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact hfT _
      · exact hfT _
      · exact hST hy
  have hroles := hlocal.roles p β (G.within T) θ S σ hσ
  have hET : E (σ v) ⊆ (G.within T).edges := by
    intro e he
    refine (G.mem_within T e).mpr ⟨(hE (σ v)).1 he,?_⟩
    intro y hy
    have hm := (hE (σ v)).2.2 e he hy
    rcases Finset.mem_insert.mp hm with rfl | hm
    · exact hvT
    · exact hST hm
  apply hfail (σ v) (G.within T) σ hET ?_ hσ
  intro y hy
  by_cases hyV : y = v
  · subst y
    simp only [Function.update_self]
  · rw [Function.update_of_ne hyV]
    exact hroles y ((Finset.mem_insert.mp hy).resolve_left hyV)

end TuranUniversality.StructuralThree.ClockedFixedParameters
