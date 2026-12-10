module

public import TuranUniversality.Effective.RootedPatternPrimrec

/-! # Direct numeric checking with every distinguished root present

Data assignments use their own zero-based interval. Roots retain their
literal positions. This version exposes the exact rooted host decoded from
one numeric graph and requires no auxiliary partial-root presentation.
-/

@[expose] public section

namespace TuranUniversality.Effective.RootedDirectChecker

open StructuralThree RootedPatternCodes

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000

theorem edge_iff (q : ℕ) (c : Code) (e : Finset (Fin q ⊕ Fin c.1))
    (w : List ℕ) (hw : w.length = 3)
    (he : e.image (fun x => ((vertexEquiv q c.1) x).val) = w.toFinset) :
    Uniform.Edge 3 (ordinary q c) w ↔ e ∈ (decode q c).edges := by
  have hv : (e.map (vertexEquiv q c.1).toEmbedding).image Fin.val = w.toFinset := by
    simpa only [Finset.map_eq_image, Finset.image_image, Function.comp_def,
      Equiv.toEmbedding_apply] using he
  have hh := Uniform.edge_iff_of_image 3 (ordinary q c)
    (e.map (vertexEquiv q c.1).toEmbedding) w hw hv
  rw [decode, RGraph.mem_pullback]
  constructor
  · intro h
    have hm := hh.mp h
    refine ⟨?_, hm⟩
    simpa only [Finset.card_map] using (Uniform.decode 3 (ordinary q c)).uniform _ hm
  · exact fun h => hh.mpr h.2

def mapVertex (q : ℕ) (xs : List ℕ) (i : ℕ) : ℕ :=
  if i < q then i else q + xs.getD (i-q) 0

def imageRow (q : ℕ) (xs w : List ℕ) : List ℕ := w.map (mapVertex q xs)

def EdgeAssignment (q : ℕ) (c g : Code) (xs : List ℕ) : Prop :=
  ∀ w ∈ Uniform.allRows 3 (q+c.1), Uniform.Edge 3 (ordinary q c) w →
    Uniform.Edge 3 (ordinary q g) (imageRow q xs w)

instance (q : ℕ) (c g : Code) (xs : List ℕ) : Decidable (EdgeAssignment q c g xs) := by
  unfold EdgeAssignment
  infer_instance

def Realizes (q : ℕ) (c g : Code) : Prop :=
  ∃ xs ∈ Uniform.assignments c g, EdgeAssignment q c g xs

instance (q : ℕ) (c g : Code) : Decidable (Realizes q c g) := by
  unfold Realizes
  infer_instance

def Free (q : ℕ) (cs : List Code) (g : Code) : Prop :=
  ∀ c ∈ cs, ¬Realizes q c g

instance (q : ℕ) (cs : List Code) (g : Code) : Decidable (Free q cs g) := by
  unfold Free
  infer_instance

variable {A : Type*} [Primcodable A]

theorem mapVertex_primrec {q i : A → ℕ} {xs : A → List ℕ}
    (hq : Primrec q) (hxs : Primrec xs) (hi : Primrec i) :
    Primrec (fun a => mapVertex (q a) (xs a) (i a)) :=
  Primrec.ite (Primrec.nat_lt.comp hi hq) hi
    (Primrec.nat_add.comp hq ((Primrec.list_getD (0 : ℕ)).comp hxs
      (Primrec.nat_sub.comp hi hq)))

theorem imageRow_primrec {q : A → ℕ} {xs w : A → List ℕ}
    (hq : Primrec q) (hxs : Primrec xs) (hw : Primrec w) :
    Primrec (fun a => imageRow (q a) (xs a) (w a)) :=
  Primrec.list_map hw (mapVertex_primrec (hq.comp Primrec.fst)
    (hxs.comp Primrec.fst) Primrec.snd).to₂

theorem edgeAssignment_primrec {q : A → ℕ} {c g : A → Code} {xs : A → List ℕ}
    (hq : Primrec q) (hc : Primrec c) (hg : Primrec g) (hxs : Primrec xs) :
    PrimrecPred (fun a => EdgeAssignment (q a) (c a) (g a) (xs a)) :=
  Uniform.forall_mem_primrec
    (Uniform.allRows_primrec.comp (Primrec.const 3)
      (Primrec.nat_add.comp hq (Primrec.fst.comp hc)))
    (implication_primrec
      (Uniform.edge_primrec.comp (Primrec.pair (Primrec.const 3)
        (ordinary_primrec (hq.comp Primrec.fst) (hc.comp Primrec.fst))) Primrec.snd)
      (Uniform.edge_primrec.comp (Primrec.pair (Primrec.const 3)
        (ordinary_primrec (hq.comp Primrec.fst) (hg.comp Primrec.fst)))
        (imageRow_primrec (hq.comp Primrec.fst) (hxs.comp Primrec.fst) Primrec.snd)))

theorem realizes_primrec {q : A → ℕ} {c g : A → Code}
    (hq : Primrec q) (hc : Primrec c) (hg : Primrec g) :
    PrimrecPred (fun a => Realizes (q a) (c a) (g a)) :=
  Uniform.exists_mem_primrec (Uniform.assignments_primrec.comp hc hg)
    (edgeAssignment_primrec (hq.comp Primrec.fst) (hc.comp Primrec.fst)
      (hg.comp Primrec.fst) Primrec.snd)

theorem free_primrec {q : A → ℕ} {cs : A → List Code} {g : A → Code}
    (hq : Primrec q) (hcs : Primrec cs) (hg : Primrec g) :
    PrimrecPred (fun a => Free (q a) (cs a) (g a)) :=
  Uniform.forall_mem_primrec hcs
    ((realizes_primrec (hq.comp Primrec.fst) Primrec.snd (hg.comp Primrec.fst)).not)

theorem edgeAssignment_iff (q : ℕ) (c g : Code) (xs : List ℕ)
    (hx : xs ∈ Uniform.assignments c g) :
    EdgeAssignment q c g xs ↔ (decode q c).IsHom (decode q g)
      (Sum.map id (Uniform.assignmentMap c g xs hx)) := by
  let f : Fin q ⊕ Fin c.1 → Fin q ⊕ Fin g.1 :=
    Sum.map id (Uniform.assignmentMap c g xs hx)
  let e := vertexEquiv q c.1
  have hf (i : Fin (q+c.1)) :
      ((vertexEquiv q g.1) (f (e.symm i))).val = mapVertex q xs i.val := by
    obtain ⟨j, rfl⟩ := e.surjective i
    cases j with
    | inl r => simp [e, f, vertexEquiv, mapVertex, r.isLt]
    | inr d => simp [e, f, vertexEquiv, mapVertex, Uniform.assignmentMap]
  have hh := RootedPatternCodes.valued_hom_iff (ordinary q c) (ordinary q g)
    (decode q g) (fun x => ((vertexEquiv q g.1) x).val) (edge_iff q g)
    (f ∘ e.symm) (mapVertex q xs) hf
  change EdgeAssignment q c g xs ↔ (Uniform.decode 3 (ordinary q c)).IsHom
    (decode q g) (f ∘ e.symm) at hh
  constructor
  · intro h
    have hm := (hh.mp h).comp
      ((Uniform.decode 3 (ordinary q c)).pullback_isHom e.toEmbedding)
    change (decode q c).IsHom (decode q g) (fun x => f (e.symm (e x))) at hm
    simpa only [Equiv.symm_apply_apply] using hm
  · intro h
    exact hh.mpr (h.comp ((Uniform.decode 3 (ordinary q c)).pullback_equiv_inverse e).isHom)

theorem realizes_iff (q : ℕ) (c g : Code) :
    Realizes q c g ↔ RootedGraphPatterns.Realizes (packed q c) (decode q g) := by
  constructor
  · rintro ⟨xs, hx, he⟩
    exact ⟨Uniform.assignmentMap c g xs hx, (edgeAssignment_iff q c g xs hx).mp he⟩
  · rintro ⟨f, hf⟩
    obtain ⟨xs, hx, hxs⟩ := Uniform.map_assignment c g f
    refine ⟨xs, hx, (edgeAssignment_iff q c g xs hx).mpr ?_⟩
    rwa [hxs]

theorem free_iff (q : ℕ) (cs : List Code) (g : Code) :
    Free q cs g ↔ RootedGraphPatterns.Free (family q cs) (decode q g) := by
  constructor
  · intro h A hA
    obtain ⟨c, hc, rfl⟩ := (mem_family q cs A).mp hA
    exact fun hh => h c hc ((realizes_iff q c g).mpr hh)
  · intro h c hc hh
    exact h (packed q c) ((mem_family q cs _).mpr ⟨c, hc, rfl⟩)
      ((realizes_iff q c g).mp hh)

end TuranUniversality.Effective.RootedDirectChecker
