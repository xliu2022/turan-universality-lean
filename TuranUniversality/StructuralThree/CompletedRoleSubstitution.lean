module

public import TuranUniversality.StructuralThree.CompletedRolePattern
public import TuranUniversality.StructuralThree.CompletedRoleWeights
public import TuranUniversality.StructuralThree.RoleSubstitutionProfiles
public import TuranUniversality.Structural.WeightedProfiles

@[expose] public section

/-! # The actual role graph is an inverse image of the actual finite model

This is an equality of finite simple graphs, including the full inserted
inner graph.  The corresponding ordinary weighted profiles are therefore
equal under the exact fiber weights, without an asymptotic replacement.
-/

namespace TuranUniversality.StructuralThree.CompletedRoleSubstitution

open Weighted Density CompletedProfile CompletedRoleWeights
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

section InverseImages

variable {A B C : Type*} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [DecidableEq C] {r : ℕ}

theorem inverseImage_comp (G : RGraph C r) (f : B → C) (g : A → B) :
    (G.inverseImage f).inverseImage g = G.inverseImage (f ∘ g) := by
  ext e
  simp only [RGraph.mem_inverseImage,Finset.image_image]
  constructor
  · rintro ⟨hc,_,he⟩
    exact ⟨hc,he⟩
  · rintro ⟨hc,he⟩
    refine ⟨hc,?_,he⟩
    have hle := Finset.card_image_le (s := e.image g) (f := f)
    rw [Finset.image_image,G.uniform _ he] at hle
    have hle' := Finset.card_image_le (s := e) (f := g)
    omega

omit [Fintype B] [DecidableEq C] in
theorem inverseImage_union (G J : RGraph B r) (f : A → B) :
    (ProtectedPayloadGraph.union G J).inverseImage f =
      ProtectedPayloadGraph.union (G.inverseImage f) (J.inverseImage f) := by
  ext e
  simp only [RGraph.mem_inverseImage,ProtectedPayloadGraph.mem_union_edges]
  tauto

end InverseImages

variable {Roots Data Kinds Modules Components V : Type*}
  [Fintype Roots] [DecidableEq Roots] [Fintype Data] [DecidableEq Data]
  [Fintype Kinds] [DecidableEq Kinds] [Fintype Modules] [DecidableEq Modules]
  [Fintype Components] [Fintype V] [DecidableEq V]
  {S : ScalarData Roots Kinds Modules}

omit [Fintype Roots] [DecidableEq Roots] [Fintype Data]
  [Fintype Kinds] [DecidableEq Kinds] [Fintype V] [DecidableEq V] in
theorem substitutionCollapse_eq_inner (o : Data) (x : Coord Roots Data Kinds × V) (v : V) :
    substitutionCollapse o x = PayloadSubstitution.embedInner v ↔
      x.1 = Sum.inr (Sum.inl o) ∧ x.2 = v := by
  rcases x with ⟨r | (d | k),i⟩
  · simp [substitutionCollapse,PayloadSubstitution.embedInner]
  · by_cases hd : d = o <;> simp [substitutionCollapse,PayloadSubstitution.embedInner,hd]
  · simp [substitutionCollapse,PayloadSubstitution.embedInner]

omit [Fintype Roots] [Fintype Data] [Fintype Kinds] [Fintype V] in
theorem inner_image_iff (o : Data) (J : RGraph V 3)
    (e : Finset (Coord Roots Data Kinds × V)) :
    e.image (substitutionCollapse o) ∈
      (PayloadSubstitution.inner (Roots := Roots) (Data := Data ⊕ (Kinds × V)) J).edges ↔
      e.image Prod.snd ∈ J.edges ∧ ∀ x ∈ e, x.1 = Sum.inr (Sum.inl o) := by
  have himage (hrole : ∀ x ∈ e, x.1 = Sum.inr (Sum.inl o)) :
      e.image (substitutionCollapse o) = (e.image Prod.snd).image PayloadSubstitution.embedInner := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro x hx
    exact (substitutionCollapse_eq_inner o x x.2).mpr ⟨hrole x hx,rfl⟩
  constructor
  · intro he
    obtain ⟨d,hd,hde⟩ := Finset.mem_image.mp he
    have hrole (x) (hx : x ∈ e) : x.1 = Sum.inr (Sum.inl o) := by
      have hm : substitutionCollapse o x ∈ d.image PayloadSubstitution.embedInner := by
        rw [hde]
        exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
      obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hm
      exact ((substitutionCollapse_eq_inner o x v).mp hv.symm).1
    rw [himage hrole] at hde
    have heq : d = e.image Prod.snd :=
      Finset.image_injective PayloadSubstitution.embedInner_injective hde
    exact ⟨heq ▸ hd,hrole⟩
  · rintro ⟨he,hrole⟩
    exact Finset.mem_image.mpr ⟨e.image Prod.snd,he,(himage hrole).symm⟩

theorem inner_inverseImage (o : Data) (J : RGraph V 3) :
    (PayloadSubstitution.inner (Roots := Roots) (Data := Data ⊕ (Kinds × V)) J).inverseImage
      (substitutionCollapse o) =
      (J.inverseImage (Prod.snd : Coord Roots Data Kinds × V → V)).keepVertices
        (Finset.univ.filter (fun x => x.1 = Sum.inr (Sum.inl o))) := by
  ext e
  simp only [RGraph.mem_inverseImage,inner_image_iff,RGraph.mem_keepVertices]
  have hs : e ⊆ Finset.univ.filter (fun x : Coord Roots Data Kinds × V =>
      x.1 = Sum.inr (Sum.inl o)) ↔ ∀ x ∈ e, x.1 = Sum.inr (Sum.inl o) := by
    simp only [Finset.subset_iff,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [hs]
  tauto

theorem outer_inverseImage (P : SaturatedPresentation S Data Components) (o : Data) :
    (PayloadSubstitution.outer
      (SaturatedReservoirExtension.presentation P (Prod.fst : Kinds × V → Kinds)).graph
      (.inl o)).inverseImage (substitutionCollapse o) = (CompletedRolePattern.pattern P).graph Prod.fst := by
  change ((SaturatedReservoirExtension.presentation P Prod.fst).graph.inverseImage
    (Sum.map id (PayloadSubstitution.collapse (.inl o)))).inverseImage (substitutionCollapse o) = _
  rw [inverseImage_comp,collapse_substitution]
  have he : (fun x : Coord Roots Data Kinds × V => CompletedRolePattern.realize x.1 x.2) =
      outerCollapse := by
    funext x
    rcases x with ⟨r | (d | k),v⟩ <;> rfl
  rw [← he]
  exact CompletedRolePattern.graph_eq_pattern P
    (Prod.fst : Coord Roots Data Kinds × V → Coord Roots Data Kinds)
    (Prod.snd : Coord Roots Data Kinds × V → V) (fun _ _ h => h)

/-- Exact graph equality; no homomorphism direction is discarded. -/
theorem graph_eq_inverseImage (P : SaturatedPresentation S Data Components) (o : Data)
    (J : RGraph V 3) :
    RoleSubstitution.graph (CompletedRolePattern.pattern P) (Sum.inr (Sum.inl o)) J =
      (PayloadSubstitution.graph
        (SaturatedReservoirExtension.presentation P (Prod.fst : Kinds × V → Kinds)).graph
        (.inl o) J).inverseImage (substitutionCollapse o) := by
  rw [PayloadSubstitution.graph,inverseImage_union,outer_inverseImage,inner_inverseImage]
  rfl

variable {U : Type*} [Fintype U] [DecidableEq U]

theorem weightedHomDensity (P : SaturatedPresentation S Data Components) (o : Data)
    (J : RGraph V 3) (w : Coord Roots Data Kinds → ℝ) (a : V → ℝ)
    (ha : ∑ v, a v = 1) (K : RGraph U 3) :
    K.weightedHomDensity (RoleSubstitution.graph (CompletedRolePattern.pattern P)
      (Sum.inr (Sum.inl o)) J) (productWeights w a) =
      K.weightedHomDensity
        (PayloadSubstitution.graph
          (SaturatedReservoirExtension.presentation P (Prod.fst : Kinds × V → Kinds)).graph
          (.inl o) J) (substitutionWeights o w a) := by
  rw [graph_eq_inverseImage,RGraph.weightedHomDensity_inverseImage,pushforward_substitution o w a ha]

theorem weightedProfile (P : SaturatedPresentation S Data Components) (o : Data)
    (J : RGraph V 3) (w : Coord Roots Data Kinds → ℝ) (a : V → ℝ)
    (ha : ∑ v, a v = 1) :
    SetFamily.weightedProfile (RoleSubstitution.graph (CompletedRolePattern.pattern P)
      (Sum.inr (Sum.inl o)) J) (productWeights w a) =
      SetFamily.weightedProfile
        (PayloadSubstitution.graph
          (SaturatedReservoirExtension.presentation P (Prod.fst : Kinds × V → Kinds)).graph
          (.inl o) J) (substitutionWeights o w a) := by
  funext K
  exact weightedHomDensity P o J w a ha K.2

end TuranUniversality.StructuralThree.CompletedRoleSubstitution
