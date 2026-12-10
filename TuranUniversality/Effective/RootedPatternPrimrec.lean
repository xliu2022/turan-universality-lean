module

public import TuranUniversality.Effective.RootedPatternChecker

@[expose] public section

/-! # Joint primitive recursion of the actual rooted-pattern checker

The root count, all pattern codes, and the tested ordinary graph are inputs.
The proof follows the explicit bounded searches; no semantic decidability
oracle and no assumption of compiler primitive recursion are used.
-/

namespace TuranUniversality.Effective.RootedPatternCodes

set_option maxRecDepth 5000
set_option maxHeartbeats 400000

variable {A : Type*} [Primcodable A]

theorem ordinary_primrec {q : A → ℕ} {c : A → Code}
    (hq : Primrec q) (hc : Primrec c) : Primrec (fun a => ordinary (q a) (c a)) :=
  Primrec.pair (Primrec.nat_add.comp hq (Primrec.fst.comp hc)) (Primrec.snd.comp hc)

theorem rootWords_primrec {q n : A → ℕ} (hq : Primrec q) (hn : Primrec n) :
    Primrec (fun a => rootWords (q a) (n a)) :=
  allWords_primrec.comp (Primrec.list_range.comp (Primrec.succ.comp hn)) hq

theorem valid_primrec {q n : A → ℕ} {rs : A → List ℕ}
    (hq : Primrec q) (hn : Primrec n) (hrs : Primrec rs) :
    PrimrecPred (fun a => Valid (q a) (n a) (rs a)) := by
  apply bounded_forall_primrec hq
  apply bounded_forall_primrec (hq.comp Primrec.fst)
  have hri : Primrec (fun p : (A × ℕ) × ℕ => (rs p.1.1).getD p.1.2 0) :=
    (Primrec.list_getD (0 : ℕ)).comp
    (hrs.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst)
  have hrj : Primrec (fun p : (A × ℕ) × ℕ => (rs p.1.1).getD p.2 0) :=
    (Primrec.list_getD (0 : ℕ)).comp
    (hrs.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  exact implication_primrec (Primrec.nat_lt.comp hri
    (hn.comp (Primrec.fst.comp Primrec.fst)))
    (implication_primrec (Primrec.eq.comp hri hrj)
      (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))

theorem unassigned_primrec {q i : A → ℕ} {rs : A → List ℕ}
    (hq : Primrec q) (hrs : Primrec rs) (hi : Primrec i) :
    PrimrecPred (fun a => Unassigned (q a) (rs a) (i a)) :=
  bounded_forall_primrec hq
    ((Primrec.eq.comp ((Primrec.list_getD (0 : ℕ)).comp (hrs.comp Primrec.fst) Primrec.snd)
      (hi.comp Primrec.fst)).not)

theorem dataAssignment_primrec {q : A → ℕ} {c : A → Code} {rs xs : A → List ℕ}
    (hq : Primrec q) (hc : Primrec c) (hrs : Primrec rs) (hxs : Primrec xs) :
    PrimrecPred (fun a => DataAssignment (q a) (c a) (rs a) (xs a)) :=
  bounded_forall_primrec (Primrec.fst.comp hc)
    (unassigned_primrec (hq.comp Primrec.fst) (hrs.comp Primrec.fst)
      ((Primrec.list_getD (0 : ℕ)).comp (hxs.comp Primrec.fst) Primrec.snd))

theorem mapVertex_primrec {q i : A → ℕ} {rs xs : A → List ℕ}
    (hq : Primrec q) (hrs : Primrec rs) (hxs : Primrec xs) (hi : Primrec i) :
    Primrec (fun a => mapVertex (q a) (rs a) (xs a) (i a)) :=
  Primrec.ite (Primrec.nat_lt.comp hi hq)
    ((Primrec.list_getD (0 : ℕ)).comp hrs hi)
    ((Primrec.list_getD (0 : ℕ)).comp hxs (Primrec.nat_sub.comp hi hq))

theorem imageRow_primrec {q : A → ℕ} {rs xs w : A → List ℕ}
    (hq : Primrec q) (hrs : Primrec rs) (hxs : Primrec xs) (hw : Primrec w) :
    Primrec (fun a => imageRow (q a) (rs a) (xs a) (w a)) :=
  Primrec.list_map hw (mapVertex_primrec (hq.comp Primrec.fst)
    (hrs.comp Primrec.fst) (hxs.comp Primrec.fst) Primrec.snd).to₂

theorem edgeAssignment_primrec {q : A → ℕ} {c g : A → Code} {rs xs : A → List ℕ}
    (hq : Primrec q) (hc : Primrec c) (hg : Primrec g)
    (hrs : Primrec rs) (hxs : Primrec xs) :
    PrimrecPred (fun a => EdgeAssignment (q a) (c a) (g a) (rs a) (xs a)) :=
  Uniform.forall_mem_primrec
    (Uniform.allRows_primrec.comp (Primrec.const 3)
      (Primrec.nat_add.comp hq (Primrec.fst.comp hc)))
    (implication_primrec
      (Uniform.edge_primrec.comp
        (Primrec.pair (Primrec.const 3)
          (ordinary_primrec (hq.comp Primrec.fst) (hc.comp Primrec.fst))) Primrec.snd)
      (Uniform.edge_primrec.comp (Primrec.pair (Primrec.const 3) (hg.comp Primrec.fst))
        (imageRow_primrec (hq.comp Primrec.fst) (hrs.comp Primrec.fst)
          (hxs.comp Primrec.fst) Primrec.snd)))

theorem realizes_primrec {q : A → ℕ} {c g : A → Code} {rs : A → List ℕ}
    (hq : Primrec q) (hc : Primrec c) (hg : Primrec g) (hrs : Primrec rs) :
    PrimrecPred (fun a => Realizes (q a) (c a) (g a) (rs a)) :=
  Uniform.exists_mem_primrec (Uniform.assignments_primrec.comp hc hg)
    ((dataAssignment_primrec (hq.comp Primrec.fst) (hc.comp Primrec.fst)
      (hrs.comp Primrec.fst) Primrec.snd).and
      (edgeAssignment_primrec (hq.comp Primrec.fst) (hc.comp Primrec.fst)
        (hg.comp Primrec.fst) (hrs.comp Primrec.fst) Primrec.snd))

theorem free_primrec {q : A → ℕ} {cs : A → List Code} {g : A → Code} {rs : A → List ℕ}
    (hq : Primrec q) (hcs : Primrec cs) (hg : Primrec g) (hrs : Primrec rs) :
    PrimrecPred (fun a => Free (q a) (cs a) (g a) (rs a)) :=
  Uniform.forall_mem_primrec hcs
    ((realizes_primrec (hq.comp Primrec.fst) Primrec.snd
      (hg.comp Primrec.fst) (hrs.comp Primrec.fst)).not)

theorem admits_primrec {q : A → ℕ} {cs : A → List Code} {g : A → Code}
    (hq : Primrec q) (hcs : Primrec cs) (hg : Primrec g) :
    PrimrecPred (fun a => Admits (q a) (cs a) (g a)) :=
  Uniform.exists_mem_primrec (rootWords_primrec hq (Primrec.fst.comp hg))
    ((valid_primrec (hq.comp Primrec.fst) (Primrec.fst.comp (hg.comp Primrec.fst))
      Primrec.snd).and
      (free_primrec (hq.comp Primrec.fst) (hcs.comp Primrec.fst)
        (hg.comp Primrec.fst) Primrec.snd))

end TuranUniversality.Effective.RootedPatternCodes
