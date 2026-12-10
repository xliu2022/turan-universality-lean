module

public import TuranUniversality.StructuralThree.PayloadReadbackSemantics

@[expose] public section

/-! # Exact finite readback, retaining every isolated inner vertex

The proof sums genuine ordinary homomorphisms.  Every omitted homomorphism
has weight zero at the retained old payload.  No injectivity requirement
is imposed on the inner homomorphism, and no collision error is present.
-/

namespace TuranUniversality.StructuralThree.PayloadReadback

open Weighted Density ThreeSlotDensity
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

universe u v w t c
variable {Roots : Type u} {Data : Type v} {Inner : Type w} {U : Type t} {Kinds : Type c}
  [Fintype Roots] [DecidableEq Roots] [Fintype Data] [DecidableEq Data]
  [Fintype Inner] [DecidableEq Inner] [Fintype U] [DecidableEq U]

omit [DecidableEq Roots] [Fintype Data] [Fintype Inner] [DecidableEq Inner]
  [DecidableEq U] in
theorem place_weight (o b c : Data) (hb : b ≠ o) (hc : c ≠ o)
    (i : Inner) (g : U → Inner) (z : Roots → ℝ) (x : Data → ℝ) (a : Inner → ℝ) :
    productWeight (PayloadSubstitution.weights o z x a) (place b c i g) =
      ((∏ r, z r) * x b * (x o) ^ (Fintype.card U + 1)) * x c * a i * productWeight a g := by
  simp only [productWeight,Fintype.prod_sum_type,place,Sum.elim_inl,Sum.elim_inr,
    Fin.prod_univ_three]
  simp only [Fin.isValue,Fin.reduceEq,↓reduceIte,
    PayloadSubstitution.weights,PayloadSubstitution.embedInner,Sum.elim_inl,Sum.elim_inr,
    hb,hc,Function.comp_apply,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,pow_succ]
  ring

omit [Fintype Roots] [DecidableEq Roots] [Fintype Inner] [DecidableEq Inner]
  [Fintype U] [DecidableEq U] in
theorem neutral_mass [Fintype Kinds] [DecidableEq Kinds]
    (kind : Data → Kinds) (neutral : Kinds) (x : Data → ℝ) :
    (∑ c : {c : Data // kind c = neutral}, x c.val) =
      (typePartition kind).mass x neutral := by
  symm
  exact Finset.sum_subtype _ (by intro c; simp [typePartition]) x

/-- The shared-anchor test reads the actual inner weighted density with an
explicit coefficient.  The equality holds for arbitrary real outer weights. -/
theorem weighted_density [Fintype Kinds] [DecidableEq Kinds]
    (T : RGraph (Roots ⊕ Fin 3) 3) (K : RGraph U 3)
    (G : RGraph (Roots ⊕ Data) 3) (o b : Data) (kind : Data → Kinds) (neutral : Kinds)
    (hb : b ≠ o) (ho : kind o ≠ neutral) (J : RGraph Inner 3)
    (hG : RootShadow.IsOuter G)
    (hT : ∀ f, T.IsHom (PayloadSubstitution.graph G o J) f ↔
      ∀ j, Slot o b kind neutral j (projection o (f j)))
    (z : Roots → ℝ) (x : Data → ℝ) (a : Inner → ℝ) (ha : ∑ i, a i = 1) :
    (SharedPayloadTest.graph T K).weightedHomDensity (PayloadSubstitution.graph G o J)
      (PayloadSubstitution.weights o z x a) =
        ((∏ r, z r) * x o * x b * (typePartition kind).mass x neutral) *
          (x o) ^ Fintype.card U * K.weightedHomDensity J a := by
  let Params := {c : Data // kind c = neutral} × Inner × {g : U → Inner // K.IsHom J g}
  let Homs := {f : SharedPayloadTest.Vertex Roots U → Host Roots Data Inner //
    (SharedPayloadTest.graph T K).IsHom (PayloadSubstitution.graph G o J) f}
  let into : Params → Homs := fun d =>
    ⟨place b d.1.val d.2.1 d.2.2.val,
      place_hom T K G o b kind neutral J hG hT d.1.val d.1.property d.2.1
        d.2.2.val d.2.2.property⟩
  have hinj : Function.Injective into := by
    intro d e he
    exact place_injective b kind neutral K J (congrArg Subtype.val he)
  have hsum : (∑ d : Params,
      productWeight (PayloadSubstitution.weights o z x a) (place b d.1.val d.2.1 d.2.2.val)) =
      ∑ f : Homs, productWeight (PayloadSubstitution.weights o z x a) f.val := by
    apply Fintype.sum_of_injective into hinj
    · intro f hf
      by_contra hw
      obtain ⟨c,i,g,hc,hg,he⟩ := hom_normal_form_of_weight_ne_zero
        T K G o b kind neutral hb ho J hG hT z x a f.val f.property hw
      exact hf ⟨⟨⟨c,hc⟩,i,⟨g,hg⟩⟩,Subtype.ext he.symm⟩
    · intro d
      rfl
  rw [RGraph.weightedHomDensity_eq_sum_homs,← hsum]
  change (∑ d : {c : Data // kind c = neutral} × Inner × {g : U → Inner // K.IsHom J g},
    productWeight (PayloadSubstitution.weights o z x a) (place b d.1.val d.2.1 d.2.2.val)) = _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  have hw (c : {c : Data // kind c = neutral}) (i : Inner)
      (g : {g : U → Inner // K.IsHom J g}) :
      productWeight (PayloadSubstitution.weights o z x a) (place b c.val i g.val) =
        ((∏ r, z r) * x b * (x o) ^ (Fintype.card U+1)) * x c.val * a i * productWeight a g.val :=
    place_weight o b c.val hb (by intro he; exact ho (he ▸ c.property)) i g.val z x a
  simp only [hw,← Finset.mul_sum,← Finset.sum_mul]
  rw [ha,mul_one,neutral_mass kind neutral x,← RGraph.weightedHomDensity_eq_sum_homs]
  rw [pow_succ]
  ring

end TuranUniversality.StructuralThree.PayloadReadback
