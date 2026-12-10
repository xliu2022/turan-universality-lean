module

public import TuranUniversality.StructuralThree.SharedPayloadTest
public import TuranUniversality.StructuralThree.PayloadSubstitutionScore
public import TuranUniversality.StructuralThree.ThreeSlotDensity

@[expose] public section

/-! # Actual homomorphisms of the shared-anchor readback test

Only the retained old payload vertex has to be discarded in the weighted
normal form: its substitution weight is exactly zero.  Inner vertices of
the test need not lie in any edge, because each has its own anchored copy.
-/

namespace TuranUniversality.StructuralThree.PayloadReadback

open Density ThreeSlotDensity
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

universe u v w t c
variable {Roots : Type u} {Data : Type v} {Inner : Type w} {U : Type t} {Kinds : Type c}

abbrev Host (Roots : Type u) (Data : Type v) (Inner : Type w) := Roots ⊕ (Data ⊕ Inner)

def projection (o : Data) : Host Roots Data Inner → Roots ⊕ Data :=
  Sum.map id (PayloadSubstitution.collapse o)

@[simp] theorem projection_root (o : Data) (r : Roots) :
    projection (Inner := Inner) o (.inl r) = .inl r := rfl

@[simp] theorem projection_old (o d : Data) :
    projection (Roots := Roots) (Inner := Inner) o (.inr (.inl d)) = .inr d := rfl

@[simp] theorem projection_inner (o : Data) (i : Inner) :
    projection (Roots := Roots) o (PayloadSubstitution.embedInner i) = .inr o := rfl

theorem projection_eq_root (o : Data) (v : Host Roots Data Inner) (r : Roots) :
    projection o v = .inl r ↔ v = .inl r := by
  cases v with
  | inl s => simp
  | inr d => cases d <;> simp [projection,PayloadSubstitution.collapse]

theorem projection_eq_other (o d : Data) (hd : d ≠ o) (v : Host Roots Data Inner) :
    projection o v = .inr d ↔ v = .inr (.inl d) := by
  cases v with
  | inl r => simp
  | inr a =>
    cases a with
    | inl a => simp
    | inr i => simp [projection,PayloadSubstitution.collapse,Ne.symm hd]

variable [DecidableEq Data]

theorem payload_image_of_weight_ne_zero (o : Data) (z : Roots → ℝ) (x : Data → ℝ)
    (a : Inner → ℝ) (v : Host Roots Data Inner) (hv : projection o v = .inr o)
    (hw : PayloadSubstitution.weights o z x a v ≠ 0) :
    ∃ i : Inner, v = PayloadSubstitution.embedInner i := by
  cases v with
  | inl r => cases hv
  | inr d =>
    cases d with
    | inl d =>
      have hd : d = o := Sum.inr.inj hv
      subst d
      simp [PayloadSubstitution.weights] at hw
    | inr i => exact ⟨i,rfl⟩

variable [Fintype Roots] [DecidableEq Roots] [Fintype Data]
  [Fintype Inner] [DecidableEq Inner] [Fintype U] [DecidableEq U]

theorem inner_image_edge_iff (G : RGraph (Roots ⊕ Data) 3) (o : Data)
    (J : RGraph Inner 3) (hG : RootShadow.IsOuter G) (e : Finset Inner) :
    e.image PayloadSubstitution.embedInner ∈ (PayloadSubstitution.graph G o J).edges ↔
      e ∈ J.edges := by
  constructor
  · intro he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨r,hr⟩ := PayloadSubstitution.outer_isOuter G o hG _ he
      simp [PayloadSubstitution.embedInner] at hr
    · obtain ⟨d,hd,heq⟩ := Finset.mem_image.mp he
      have hde : d = e := Finset.image_injective PayloadSubstitution.embedInner_injective heq
      simpa only [hde] using hd
  · intro he
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)

omit [Fintype U] in
theorem inner_hom_iff (G : RGraph (Roots ⊕ Data) 3) (o : Data)
    (J : RGraph Inner 3) (hG : RootShadow.IsOuter G) (K : RGraph U 3) (g : U → Inner) :
    K.IsHom (PayloadSubstitution.graph G o J) (PayloadSubstitution.embedInner ∘ g) ↔
      K.IsHom J g := by
  constructor <;> intro h e he
  · exact (inner_image_edge_iff G o J hG (e.image g)).mp (by
      simpa only [Finset.image_image] using h e he)
  · simpa only [Finset.image_image] using
      (inner_image_edge_iff G o J hG (e.image g)).mpr (h e he)

def place (b c : Data) (i : Inner) (g : U → Inner) :
    SharedPayloadTest.Vertex Roots U → Host Roots Data Inner :=
  Sum.elim (Sum.elim Sum.inl (fun j => if j = 0 then PayloadSubstitution.embedInner i
    else if j = 1 then .inr (.inl b) else .inr (.inl c)))
    (PayloadSubstitution.embedInner ∘ g)

omit [Fintype Roots] [DecidableEq Roots] [Fintype Data] [DecidableEq Data]
  [Fintype Inner] [DecidableEq Inner] [Fintype U] [DecidableEq U] in
theorem place_base_slots (o b c : Data) (kind : Data → Kinds) (neutral : Kinds)
    (hc : kind c = neutral) (i : Inner) (g : U → Inner) :
    ∀ j, Slot o b kind neutral j
      (projection o ((place (Roots := Roots) b c i g ∘ Sum.inl) j)) := by
  intro j
  cases j with
  | inl r => rfl
  | inr j =>
    fin_cases j <;> simp [Slot,place,PayloadSubstitution.embedInner,projection,
      PayloadSubstitution.collapse,hc]

omit [Fintype Roots] [DecidableEq Roots] [Fintype Data] [DecidableEq Data]
  [Fintype Inner] [DecidableEq Inner] [Fintype U] [DecidableEq U] in
theorem place_copy_slots (o b c : Data) (kind : Data → Kinds) (neutral : Kinds)
    (hc : kind c = neutral) (i : Inner) (g : U → Inner) (a : U) :
    ∀ j, Slot o b kind neutral j
      (projection o ((place (Roots := Roots) b c i g ∘ SharedPayloadTest.copy a) j)) := by
  intro j
  cases j with
  | inl r => rfl
  | inr j =>
    fin_cases j <;> simp [Slot,place,SharedPayloadTest.copy,PayloadSubstitution.embedInner,
      projection,PayloadSubstitution.collapse,hc]

theorem place_hom (T : RGraph (Roots ⊕ Fin 3) 3) (K : RGraph U 3)
    (G : RGraph (Roots ⊕ Data) 3) (o b : Data) (kind : Data → Kinds) (neutral : Kinds)
    (J : RGraph Inner 3) (hG : RootShadow.IsOuter G)
    (hT : ∀ f, T.IsHom (PayloadSubstitution.graph G o J) f ↔
      ∀ j, Slot o b kind neutral j (projection o (f j)))
    (c : Data) (hc : kind c = neutral) (i : Inner) (g : U → Inner)
    (hg : K.IsHom J g) :
    (SharedPayloadTest.graph T K).IsHom (PayloadSubstitution.graph G o J) (place b c i g) := by
  apply (SharedPayloadTest.isHom_iff T K _ _).mpr
  refine ⟨(hT _).mpr (place_base_slots o b c kind neutral hc i g),
    fun a => (hT _).mpr (place_copy_slots o b c kind neutral hc i g a),?_⟩
  exact (inner_hom_iff G o J hG K g).mpr hg

omit [Fintype Roots] [DecidableEq Roots] [Fintype Data] [DecidableEq Data]
  [Fintype Inner] [Fintype U] in
theorem place_injective (b : Data) (kind : Data → Kinds) (neutral : Kinds)
    (K : RGraph U 3) (J : RGraph Inner 3) :
    Function.Injective (fun p : {c : Data // kind c = neutral} × Inner ×
      {g : U → Inner // K.IsHom J g} => place (Roots := Roots) b p.1.val p.2.1 p.2.2.val) := by
  rintro ⟨c,i,g⟩ ⟨d,j,h⟩ he
  have hc : c = d := Subtype.ext (by
    have hh := congrFun he (.inl (.inr 2))
    simpa [place] using hh)
  have hi : i = j := by
    have hh := congrFun he (.inl (.inr 0))
    simpa [place,PayloadSubstitution.embedInner] using hh
  have hg : g = h := Subtype.ext (by
    funext a
    have hh := congrFun he (.inr a)
    simpa [place,PayloadSubstitution.embedInner,Function.comp_def] using hh)
  subst d
  subst j
  subst h
  rfl

/-- Every homomorphism with nonzero weight has this literal normal form,
including when the inner test has isolated vertices. -/
theorem hom_normal_form_of_weight_ne_zero
    (T : RGraph (Roots ⊕ Fin 3) 3) (K : RGraph U 3)
    (G : RGraph (Roots ⊕ Data) 3) (o b : Data) (kind : Data → Kinds) (neutral : Kinds)
    (hb : b ≠ o) (ho : kind o ≠ neutral) (J : RGraph Inner 3)
    (hG : RootShadow.IsOuter G)
    (hT : ∀ f, T.IsHom (PayloadSubstitution.graph G o J) f ↔
      ∀ j, Slot o b kind neutral j (projection o (f j)))
    (z : Roots → ℝ) (x : Data → ℝ) (a : Inner → ℝ)
    (f : SharedPayloadTest.Vertex Roots U → Host Roots Data Inner)
    (hf : (SharedPayloadTest.graph T K).IsHom (PayloadSubstitution.graph G o J) f)
    (hw : productWeight (PayloadSubstitution.weights o z x a) f ≠ 0) :
    ∃ (c : Data) (i : Inner) (g : U → Inner), kind c = neutral ∧
      K.IsHom J g ∧ f = place b c i g := by
  have hn (v) : PayloadSubstitution.weights o z x a (f v) ≠ 0 := by
    intro hz
    exact hw (Finset.prod_eq_zero (Finset.mem_univ v) hz)
  obtain ⟨hbase,hcopy,hinner⟩ := (SharedPayloadTest.isHom_iff T K _ f).mp hf
  obtain ⟨hr,h0,h1,c,h2,hcn⟩ := (slot_iff o b kind neutral _).mp ((hT _).mp hbase)
  have hroot (r : Roots) : f (.inl (.inl r)) = .inl r :=
    (projection_eq_root o _ r).mp (hr r)
  obtain ⟨i,hi⟩ := payload_image_of_weight_ne_zero o z x a _ h0 (hn (.inl (.inr 0)))
  have hport : f (.inl (.inr 1)) = .inr (.inl b) :=
    (projection_eq_other o b hb _).mp h1
  have hc : c ≠ o := by intro he; exact ho (he ▸ hcn)
  have hneutral : f (.inl (.inr 2)) = .inr (.inl c) :=
    (projection_eq_other o c hc _).mp h2
  have hdata (v : U) : ∃ j : Inner, f (.inr v) = PayloadSubstitution.embedInner j := by
    have hs := (hT _).mp (hcopy v) (.inr 0)
    have hp : projection o (f (.inr v)) = .inr o := by
      simpa [Slot,SharedPayloadTest.copy] using hs
    exact payload_image_of_weight_ne_zero o z x a _ hp (hn (.inr v))
  choose g hg using hdata
  have heq : f = place b c i g := by
    funext v
    cases v with
    | inl v =>
      cases v with
      | inl r => exact hroot r
      | inr j =>
        fin_cases j
        · exact hi
        · exact hport
        · exact hneutral
    | inr v => exact hg v
  refine ⟨c,i,g,hcn,?_,heq⟩
  apply (inner_hom_iff G o J hG K g).mp
  simpa only [heq,place,Function.comp_def,Sum.elim_inr] using hinner

end TuranUniversality.StructuralThree.PayloadReadback
