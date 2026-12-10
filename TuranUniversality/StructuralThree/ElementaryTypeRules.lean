module

public import TuranUniversality.StructuralThree.DecodedPositiveIdentifications

@[expose] public section

/-! # Finite elementary one-root type permissions

For a decidable finite permission table, every disallowed declared type
pair gives a concrete two-position positive witness. Its relation incidence
itself supplies the pair guard. This compiler is exact for the actual
one-root edges decoded by root-block union.
-/

namespace TuranUniversality.StructuralThree.ElementaryTypeRules

open DecodedGuardedPatterns DecodedPatternFamilies DecodedPositiveCertificates

universe u v w t
variable {Kind : Type w} {Block : Type t} [DecidableEq Kind] [DecidableEq Block]

def atoms (s t : Kind) (b : Block) : Finset (Atom Kind Block 2) :=
  {.declared 0 s, .declared 1 t, .relation b 0 1}

abbrev pattern (s t : Kind) (b : Block) : Pattern Kind Block where
  count := 2
  atoms := atoms s t b

theorem pattern_positive (s t : Kind) (b : Block) : Positive (pattern s t b) := by
  intro a ha
  change a ∈ atoms s t b at ha
  simp only [atoms, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl <;> trivial

section Finite

variable [Fintype Kind] [Fintype Block]
variable (allowed : Block → Kind → Kind → Prop) [DecidablePred (fun q : Block × Kind × Kind =>
  allowed q.1 q.2.1 q.2.2)]

def forbidden : Finset (Block × Kind × Kind) :=
  Finset.univ.filter fun q => ¬ allowed q.1 q.2.1 q.2.2

def family : Finset (Pattern Kind Block) :=
  generated (forbidden allowed) (fun q => pattern q.2.1 q.2.2 q.1)

omit [DecidableEq Kind] [DecidableEq Block] in
@[simp] theorem mem_forbidden (b : Block) (s t : Kind) :
    (b,s,t) ∈ forbidden allowed ↔ ¬ allowed b s t := by
  simp [forbidden]

theorem pattern_mem_family (b : Block) (s t : Kind) (h : ¬ allowed b s t) :
    pattern s t b ∈ family allowed :=
  (mem_generated _ _ _).mpr ⟨(b,s,t),(mem_forbidden allowed b s t).mpr h,rfl⟩

theorem family_positive (Q : Pattern Kind Block) (hQ : Q ∈ family allowed) : Positive Q := by
  obtain ⟨q,_,rfl⟩ := (mem_generated _ _ Q).mp hQ
  exact pattern_positive q.2.1 q.2.2 q.1

theorem family_count (Q : Pattern Kind Block) (hQ : Q ∈ family allowed) : Q.count = 2 := by
  obtain ⟨q,_,rfl⟩ := (mem_generated _ _ Q).mp hQ
  rfl

theorem family_atoms_le (Q : Pattern Kind Block) (hQ : Q ∈ family allowed) :
    Q.atoms.card ≤ 3 := by
  obtain ⟨q,_,rfl⟩ := (mem_generated _ _ Q).mp hQ
  simpa only [pattern, atoms, List.toFinset_cons, List.toFinset_nil, List.length_cons, List.length_nil,
    Finset.insert_empty] using
    (List.toFinset_card_le (l := [Atom.declared (0 : Fin 2) q.2.1,
      .declared 1 q.2.2, .relation q.1 0 1]))

theorem family_card_le : (family allowed).card ≤
    Fintype.card Block * Fintype.card Kind ^ 2 := by
  calc
    _ ≤ (forbidden allowed).card := generated_card_le _ _
    _ ≤ Fintype.card (Block × Kind × Kind) := Finset.card_le_univ _
    _ = _ := by simp [pow_two]

variable {Roots : Type u} {Data : Type v} [DecidableEq Roots] [DecidableEq Data]

omit [Fintype Block] in
theorem atoms_iff (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G I : RGraph (Roots ⊕ Data) 3) (s t : Kind) (b : Block) (v : Fin 2 → Data) :
    (∀ A ∈ (pattern s t b).atoms, Holds E block G I v A) ↔
      GuardedRootCode.candidates E G (v 0) = {s} ∧
      GuardedRootCode.candidates E G (v 1) = {t} ∧ Relation block G b (v 0) (v 1) := by
  change (∀ A ∈ atoms s t b, Holds E block G I v A) ↔ _
  simp only [atoms, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, Holds]

/-- The finite positive list imposes exactly the prescribed permission table. -/
theorem free_iff (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G I : RGraph (Roots ⊕ Data) 3) :
    Free E block (family allowed) G I ↔
      ∀ b s t a c, GuardedRootCode.candidates E G a = {s} →
        GuardedRootCode.candidates E G c = {t} → Relation block G b a c → allowed b s t := by
  constructor
  · intro h b s t a c ha hc hr
    by_contra hbad
    apply h _ (pattern_mem_family allowed b s t hbad)
    refine ⟨![a,c], ?_, (atoms_iff E block G I s t b _).mpr ⟨ha,hc,hr⟩⟩
    have hac := DecodedMatchingRules.relation_shadow block G b hr
    have hca := RootShadow.adjacent_symm G hac
    intro k l hkl
    fin_cases k <;> fin_cases l <;> simp_all
  · intro h Q hQ hocc
    obtain ⟨⟨b,s,t⟩,hbad,rfl⟩ := (mem_generated _ _ Q).mp hQ
    obtain ⟨v,_,hv⟩ := hocc
    obtain ⟨hs,ht,hr⟩ := (atoms_iff E block G I s t b v).mp hv
    exact (mem_forbidden allowed b s t).mp hbad (h b s t (v 0) (v 1) hs ht hr)

end Finite

end TuranUniversality.StructuralThree.ElementaryTypeRules
