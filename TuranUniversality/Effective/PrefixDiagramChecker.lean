module

public import TuranUniversality.Effective.RootedFiniteChecks
public import TuranUniversality.Effective.ClockedPrefixCodes

/-! # A bounded numeric checker for actual horizontal prefix diagrams

The input length, allowed master words, and host graph all vary. Logical
positions may coincide; the guard is the actual weak root-shadow guard.
Every role is read from the entire actual singleton candidate set.
-/

@[expose] public section

namespace TuranUniversality.Effective.PrefixDiagramChecker

open StructuralThree RootedPatternCodes RootedFiniteChecks ComputationalGrammar

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000

def slots (k : ℕ) : ℕ := (k+1)+k

variable {Roots Kind Block : Type} [Fintype Roots] [DecidableEq Roots]
  [Fintype Kind] [DecidableEq Kind] [DecidableEq Block]

def Fits (S : Schema Kind Block) (defaultKind : Kind) (k : ℕ) (ks : List Kind) : Prop :=
  (∀ i < k+1, ks.getD i defaultKind ∈ S.masters) ∧
  (∀ j < k, ks.getD (k+1+j) defaultKind ∈ S.horizontals)

def Declarations (q : ℕ) (root : Roots → ℕ) (E : Kind → Finset (Finset Roots))
    (defaultKind : Kind) (k : ℕ) (c : Code) (ks : List Kind) (xs : List ℕ) : Prop :=
  ∀ i < slots k, Declared q root E c (xs.getD i 0) (ks.getD i defaultKind)

def Guard (q : ℕ) (root : Roots → ℕ) (k : ℕ) (c : Code) (xs : List ℕ) : Prop :=
  ∀ i < slots k, ∀ j < slots k, xs.getD i 0 ≠ xs.getD j 0 →
    Shadow q root c (xs.getD i 0) (xs.getD j 0)

def Edges (q : ℕ) (root : Roots → ℕ) (block : Roots → Block) (S : Schema Kind Block)
    (k : ℕ) (c : Code) (xs : List ℕ) : Prop :=
  ∀ j < k,
    Relation q root block c S.jc (xs.getD j 0) (xs.getD (k+1+j) 0) ∧
    Relation q root block c S.rc (xs.getD (k+1+j) 0) (xs.getD (j+1) 0)

noncomputable def Law (q : ℕ) (root : Roots → ℕ) (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (S : Schema Kind Block) (defaultKind : Kind)
    (k : ℕ) (allowed : List (List Kind)) (c : Code) : Prop :=
  ∀ ks ∈ allWords (Finset.univ : Finset Kind).toList (slots k),
  ∀ xs ∈ Uniform.assignments (slots k, []) c,
    Fits S defaultKind k ks → Declarations q root E defaultKind k c ks xs →
    Guard q root k c xs → Edges q root block S k c xs → ks.take (k+1) ∈ allowed

noncomputable instance (q : ℕ) (root : Roots → ℕ) (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (S : Schema Kind Block) (defaultKind : Kind)
    (k : ℕ) (allowed : List (List Kind)) (c : Code) :
    Decidable (Law q root E block S defaultKind k allowed c) := Classical.propDecidable _

section PrimitiveRecursion
variable [Primcodable Roots] [Primcodable Kind] [Primcodable Block]
  {A : Type} [Primcodable A]

theorem slots_primrec : Primrec slots := Primrec.nat_add.comp Primrec.succ Primrec.id

omit [DecidableEq Block] [Primcodable Block] in
theorem fits_primrec (S : Schema Kind Block) (defaultKind : Kind)
    {k : A → ℕ} {ks : A → List Kind} (hk : Primrec k) (hks : Primrec ks) :
    PrimrecPred (fun t => Fits S defaultKind (k t) (ks t)) := by
  have hm : PrimrecPred (fun k => k ∈ S.masters) := (Primrec.dom_finite _).primrecPred
  have hh : PrimrecPred (fun k => k ∈ S.horizontals) := (Primrec.dom_finite _).primrecPred
  unfold Fits
  apply PrimrecPred.and
  · apply bounded_forall_primrec (Primrec.succ.comp hk)
    exact hm.comp ((Primrec.list_getD defaultKind).comp (hks.comp Primrec.fst) Primrec.snd)
  · apply bounded_forall_primrec hk
    exact hh.comp ((Primrec.list_getD defaultKind).comp (hks.comp Primrec.fst)
      (Primrec.nat_add.comp (Primrec.succ.comp (hk.comp Primrec.fst)) Primrec.snd))

omit [DecidableEq Kind] in
theorem declarations_primrec (q : ℕ) (root : Roots → ℕ)
    (E : Kind → Finset (Finset Roots)) (defaultKind : Kind)
    {k : A → ℕ} {c : A → Code} {ks : A → List Kind} {xs : A → List ℕ}
    (hk : Primrec k) (hc : Primrec c) (hks : Primrec ks) (hxs : Primrec xs) :
    PrimrecPred (fun t => Declarations q root E defaultKind (k t) (c t) (ks t) (xs t)) :=
  bounded_forall_primrec (slots_primrec.comp hk)
    (declared_primrec q root E (hc.comp Primrec.fst)
      ((Primrec.list_getD (0 : ℕ)).comp (hxs.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD defaultKind).comp (hks.comp Primrec.fst) Primrec.snd))

omit [DecidableEq Roots] in
theorem guard_primrec (q : ℕ) (root : Roots → ℕ)
    {k : A → ℕ} {c : A → Code} {xs : A → List ℕ}
    (hk : Primrec k) (hc : Primrec c) (hxs : Primrec xs) :
    PrimrecPred (fun t => Guard q root (k t) (c t) (xs t)) := by
  apply bounded_forall_primrec (slots_primrec.comp hk)
  apply bounded_forall_primrec (slots_primrec.comp (hk.comp Primrec.fst))
  have hi : Primrec (fun p : (A × ℕ) × ℕ => (xs p.1.1).getD p.1.2 0) :=
    (Primrec.list_getD (0 : ℕ)).comp (hxs.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst)
  have hj : Primrec (fun p : (A × ℕ) × ℕ => (xs p.1.1).getD p.2 0) :=
    (Primrec.list_getD (0 : ℕ)).comp (hxs.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  exact implication_primrec ((Primrec.eq.comp hi hj).not)
    (shadow_primrec q root (hc.comp (Primrec.fst.comp Primrec.fst)) hi hj)

omit [DecidableEq Roots] [Fintype Kind] [DecidableEq Kind] [DecidableEq Block]
  [Primcodable Kind] in
theorem edges_primrec (q : ℕ) (root : Roots → ℕ) (block : Roots → Block)
    (S : Schema Kind Block) {k : A → ℕ} {c : A → Code} {xs : A → List ℕ}
    (hk : Primrec k) (hc : Primrec c) (hxs : Primrec xs) :
    PrimrecPred (fun t => Edges q root block S (k t) (c t) (xs t)) := by
  apply bounded_forall_primrec hk
  have hcell : Primrec (fun p : A × ℕ => (xs p.1).getD p.2 0) :=
    (Primrec.list_getD (0 : ℕ)).comp (hxs.comp Primrec.fst) Primrec.snd
  have hnext : Primrec (fun p : A × ℕ => (xs p.1).getD (p.2+1) 0) :=
    (Primrec.list_getD (0 : ℕ)).comp (hxs.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)
  have hport : Primrec (fun p : A × ℕ => (xs p.1).getD (k p.1+1+p.2) 0) :=
    (Primrec.list_getD (0 : ℕ)).comp (hxs.comp Primrec.fst)
      (Primrec.nat_add.comp (Primrec.succ.comp (hk.comp Primrec.fst)) Primrec.snd)
  exact (relation_primrec q root block (hc.comp Primrec.fst) (Primrec.const S.jc) hcell hport).and
    (relation_primrec q root block (hc.comp Primrec.fst) (Primrec.const S.rc) hport hnext)

omit [DecidableEq Block] in
theorem law_primrec (q : ℕ) (root : Roots → ℕ) (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (S : Schema Kind Block) (defaultKind : Kind)
    {k : A → ℕ} {allowed : A → List (List Kind)} {c : A → Code}
    (hk : Primrec k) (ha : Primrec allowed) (hc : Primrec c) :
    PrimrecPred (fun t => Law q root E block S defaultKind (k t) (allowed t) (c t)) := by
  unfold Law
  apply Uniform.forall_mem_primrec (P := fun p : A × List Kind =>
    ∀ xs ∈ Uniform.assignments (slots (k p.1), []) (c p.1),
      Fits S defaultKind (k p.1) p.2 →
      Declarations q root E defaultKind (k p.1) (c p.1) p.2 xs →
      Guard q root (k p.1) (c p.1) xs → Edges q root block S (k p.1) (c p.1) xs →
      p.2.take (k p.1+1) ∈ allowed p.1)
    (allWords_primrec.comp (Primrec.const (Finset.univ : Finset Kind).toList)
      (slots_primrec.comp hk))
  apply Uniform.forall_mem_primrec (P := fun p : (A × List Kind) × List ℕ =>
    Fits S defaultKind (k p.1.1) p.1.2 →
    Declarations q root E defaultKind (k p.1.1) (c p.1.1) p.1.2 p.2 →
    Guard q root (k p.1.1) (c p.1.1) p.2 →
    Edges q root block S (k p.1.1) (c p.1.1) p.2 →
    p.1.2.take (k p.1.1+1) ∈ allowed p.1.1)
    (Uniform.assignments_primrec.comp
      (Primrec.pair (slots_primrec.comp (hk.comp Primrec.fst)) (Primrec.const []))
      (hc.comp Primrec.fst))
  apply implication_primrec (fits_primrec S defaultKind
    (hk.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst))
  apply implication_primrec (declarations_primrec q root E defaultKind
    (hk.comp (Primrec.fst.comp Primrec.fst)) (hc.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.snd.comp Primrec.fst) Primrec.snd)
  apply implication_primrec (guard_primrec q root
    (hk.comp (Primrec.fst.comp Primrec.fst)) (hc.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
  apply implication_primrec (edges_primrec q root block S
    (hk.comp (Primrec.fst.comp Primrec.fst)) (hc.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
  exact list_mem_primrec.comp
    (Primrec.list_take.comp (Primrec.succ.comp (hk.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.snd.comp Primrec.fst)) (ha.comp (Primrec.fst.comp Primrec.fst))
end PrimitiveRecursion

end TuranUniversality.Effective.PrefixDiagramChecker
