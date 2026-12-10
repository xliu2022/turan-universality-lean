module

public import TuranUniversality.Effective.RootedDirectChecker
public import TuranUniversality.StructuralThree.CausalWindowSemantics

/-! # Primitive-recursive actual rooted incidence and declaration checks

Every search is bounded by a fixed finite root or kind alphabet. The
semantics uses the literal root-root-data and root-data-data edges. In
particular, a declaration tests the entire candidate set for equality to a
singleton; it does not accept an externally supplied type label.
-/

@[expose] public section

namespace TuranUniversality.Effective.RootedFiniteChecks

open StructuralThree RootedPatternCodes

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000

section FiniteQuantifiers
variable {A B : Type*} [Primcodable A] [Primcodable B] [Fintype B]

theorem forall_finite_primrec {P : A → B → Prop} (hP : PrimrecRel P) :
    PrimrecPred (fun a => ∀ b, P a b) := by
  classical
  exact (Uniform.forall_mem_primrec (Primrec.const (Finset.univ : Finset B).toList) hP).of_eq
    (fun _ => by simp)

theorem exists_finite_primrec {P : A → B → Prop} (hP : PrimrecRel P) :
    PrimrecPred (fun a => ∃ b, P a b) := by
  classical
  exact (Uniform.exists_mem_primrec (Primrec.const (Finset.univ : Finset B).toList) hP).of_eq
    (fun _ => by simp)
end FiniteQuantifiers

section Elementary
variable {A : Type*} [Primcodable A]

theorem iff_primrec {P Q : A → Prop} (hP : PrimrecPred P) (hQ : PrimrecPred Q) :
    PrimrecPred (fun a => P a ↔ Q a) :=
  ((implication_primrec hP hQ).and (implication_primrec hQ hP)).of_eq
    (fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩)

theorem triple_primrec {i j k : A → ℕ} (hi : Primrec i) (hj : Primrec j) (hk : Primrec k) :
    Primrec (fun a => [i a, j a, k a]) :=
  Primrec.list_cons.comp hi (Primrec.list_cons.comp hj
    (Primrec.list_cons.comp hk (Primrec.const [])))

theorem edge3_primrec {g : A → Code} {i j k : A → ℕ}
    (hg : Primrec g) (hi : Primrec i) (hj : Primrec j) (hk : Primrec k) :
    PrimrecPred (fun a => Uniform.Edge 3 (g a) [i a, j a, k a]) :=
  Uniform.edge_primrec.comp (Primrec.pair (Primrec.const 3) hg) (triple_primrec hi hj hk)
end Elementary

variable {Roots Kind Block : Type} [Fintype Roots] [DecidableEq Roots]
  [Fintype Kind] [DecidableEq Kind] [DecidableEq Block]

def Compatible (q : ℕ) (root : Roots → ℕ) (E : Kind → Finset (Finset Roots))
    (c : Code) (a : ℕ) (k : Kind) : Prop :=
  ∀ r s : Roots, r ≠ s →
    Uniform.Edge 3 (ordinary q c) [root r, root s, q+a] → {r,s} ∈ E k

def Declared (q : ℕ) (root : Roots → ℕ) (E : Kind → Finset (Finset Roots))
    (c : Code) (a : ℕ) (k : Kind) : Prop :=
  ∀ k', Compatible q root E c a k' ↔ k' = k

def Relation (q : ℕ) (root : Roots → ℕ) (block : Roots → Block)
    (c : Code) (b : Block) (a d : ℕ) : Prop :=
  ∃ r : Roots, block r = b ∧ Uniform.Edge 3 (ordinary q c) [root r, q+a, q+d]

def Shadow (q : ℕ) (root : Roots → ℕ) (c : Code) (a d : ℕ) : Prop :=
  ∃ r : Roots, Uniform.Edge 3 (ordinary q c) [root r, q+a, q+d]

noncomputable instance (q : ℕ) (root : Roots → ℕ) (E : Kind → Finset (Finset Roots))
    (c : Code) (a : ℕ) (k : Kind) : Decidable (Compatible q root E c a k) :=
  Classical.propDecidable _
noncomputable instance (q : ℕ) (root : Roots → ℕ) (E : Kind → Finset (Finset Roots))
    (c : Code) (a : ℕ) (k : Kind) : Decidable (Declared q root E c a k) :=
  Classical.propDecidable _
noncomputable instance (q : ℕ) (root : Roots → ℕ) (block : Roots → Block)
    (c : Code) (b : Block) (a d : ℕ) : Decidable (Relation q root block c b a d) :=
  Classical.propDecidable _
noncomputable instance (q : ℕ) (root : Roots → ℕ) (c : Code) (a d : ℕ) :
    Decidable (Shadow q root c a d) := Classical.propDecidable _

section PrimitiveRecursion
variable [Primcodable Roots] [Primcodable Kind] [Primcodable Block]
  {A : Type} [Primcodable A]

omit [DecidableEq Kind] in
theorem compatible_primrec (q : ℕ) (root : Roots → ℕ) (E : Kind → Finset (Finset Roots))
    {c : A → Code} {a : A → ℕ} {k : A → Kind}
    (hc : Primrec c) (ha : Primrec a) (hk : Primrec k) :
    PrimrecPred (fun t => Compatible q root E (c t) (a t) (k t)) := by
  have hr : Primrec root := Primrec.dom_finite _
  have hm : PrimrecPred (fun p : Kind × Roots × Roots => {p.2.1,p.2.2} ∈ E p.1) := by
    classical
    exact (Primrec.dom_finite _).primrecPred
  apply forall_finite_primrec
  apply forall_finite_primrec
  apply implication_primrec ((Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).not)
  apply implication_primrec
    (edge3_primrec (ordinary_primrec (Primrec.const q) (hc.comp (Primrec.fst.comp Primrec.fst)))
      (hr.comp (Primrec.snd.comp Primrec.fst)) (hr.comp Primrec.snd)
      (Primrec.nat_add.comp (Primrec.const q) (ha.comp (Primrec.fst.comp Primrec.fst))))
  exact hm.comp (Primrec.pair (hk.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))

omit [DecidableEq Kind] in
theorem declared_primrec (q : ℕ) (root : Roots → ℕ) (E : Kind → Finset (Finset Roots))
    {c : A → Code} {a : A → ℕ} {k : A → Kind}
    (hc : Primrec c) (ha : Primrec a) (hk : Primrec k) :
    PrimrecPred (fun t => Declared q root E (c t) (a t) (k t)) := by
  apply forall_finite_primrec
  exact iff_primrec (compatible_primrec q root E (hc.comp Primrec.fst)
    (ha.comp Primrec.fst) Primrec.snd) (Primrec.eq.comp Primrec.snd (hk.comp Primrec.fst))

omit [DecidableEq Roots] [DecidableEq Block] in
theorem relation_primrec (q : ℕ) (root : Roots → ℕ) (block : Roots → Block)
    {c : A → Code} {b : A → Block} {a d : A → ℕ}
    (hc : Primrec c) (hb : Primrec b) (ha : Primrec a) (hd : Primrec d) :
    PrimrecPred (fun t => Relation q root block (c t) (b t) (a t) (d t)) := by
  apply exists_finite_primrec
  exact (Primrec.eq.comp ((Primrec.dom_finite block).comp Primrec.snd)
    (hb.comp Primrec.fst)).and
    (edge3_primrec (ordinary_primrec (Primrec.const q) (hc.comp Primrec.fst))
      ((Primrec.dom_finite root).comp Primrec.snd)
      (Primrec.nat_add.comp (Primrec.const q) (ha.comp Primrec.fst))
      (Primrec.nat_add.comp (Primrec.const q) (hd.comp Primrec.fst)))

omit [DecidableEq Roots] in
theorem shadow_primrec (q : ℕ) (root : Roots → ℕ)
    {c : A → Code} {a d : A → ℕ}
    (hc : Primrec c) (ha : Primrec a) (hd : Primrec d) :
    PrimrecPred (fun t => Shadow q root (c t) (a t) (d t)) := by
  apply exists_finite_primrec
  exact edge3_primrec (ordinary_primrec (Primrec.const q) (hc.comp Primrec.fst))
    ((Primrec.dom_finite root).comp Primrec.snd)
    (Primrec.nat_add.comp (Primrec.const q) (ha.comp Primrec.fst))
    (Primrec.nat_add.comp (Primrec.const q) (hd.comp Primrec.fst))
end PrimitiveRecursion

section Semantics
variable (q : ℕ) (root : Roots → ℕ) (E : Kind → Finset (Finset Roots))
  (block : Roots → Block) (c : Code) (G : RGraph (Roots ⊕ Fin c.1) 3)
  (htwo : ∀ r s a, Uniform.Edge 3 (ordinary q c) [root r,root s,q+a.val] ↔
    ({Sum.inl r,Sum.inl s,Sum.inr a} : Finset (Roots ⊕ Fin c.1)) ∈ G.edges)
  (hone : ∀ r a d, Uniform.Edge 3 (ordinary q c) [root r,q+a.val,q+d.val] ↔
    ({Sum.inl r,Sum.inr a,Sum.inr d} : Finset (Roots ⊕ Fin c.1)) ∈ G.edges)

include htwo in
omit [Fintype Roots] [Fintype Kind] [DecidableEq Kind] in
theorem compatible_iff (a : Fin c.1) (k : Kind) :
    Compatible q root E c a.val k ↔ GuardedRootCode.CodeCompatible E G a k := by
  constructor
  · intro h r s hrs he
    exact h r s hrs ((htwo r s a).mpr he)
  · intro h r s hrs he
    exact h r s hrs ((htwo r s a).mp he)

include htwo in
omit [Fintype Roots] in
theorem declared_iff (a : Fin c.1) (k : Kind) :
    Declared q root E c a.val k ↔ GuardedRootCode.candidates E G a = {k} := by
  classical
  simp only [Declared, compatible_iff q root E c G htwo]
  constructor
  · intro h
    ext k'
    simpa [GuardedRootCode.candidates] using h k'
  · intro h k'
    simpa [GuardedRootCode.candidates] using Finset.ext_iff.mp h k'

include hone in
omit [Fintype Roots] [DecidableEq Block] in
theorem relation_iff (b : Block) (a d : Fin c.1) :
    Relation q root block c b a.val d.val ↔ DecodedGuardedPatterns.Relation block G b a d := by
  simp only [Relation, DecodedGuardedPatterns.Relation, hone]

include hone in
omit [Fintype Roots] in
theorem shadow_iff (a d : Fin c.1) :
    Shadow q root c a.val d.val ↔ RootShadow.Adjacent G a d := by
  simp only [Shadow, RootShadow.Adjacent, hone]
end Semantics

end TuranUniversality.Effective.RootedFiniteChecks
