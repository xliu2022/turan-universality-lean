module

public import TuranUniversality.StructuralThree.DecodedPositiveIdentifications
public import TuranUniversality.StructuralThree.ReducedDecodedMatching

@[expose] public section

/-! # The actual finite phase grammar

The phase grammar consists of the three matching capacity catalogues, the
opposite-type rule on a `J`--`F` path, and the single payload anchor rule.
All compatible identifications of the three logical path positions are
included. In particular a common `J,F` edge is a forbidden two-position
witness; its exclusion is not an extra semantic assumption.
-/

namespace TuranUniversality.StructuralThree.StructuralPhaseRules

open DecodedGuardedPatterns DecodedPatternFamilies DecodedIdentifications
  DecodedIdentificationFamilies DecodedPositiveCertificates

universe u v w t
variable {Kind : Type w} {Block : Type t} [DecidableEq Kind] [DecidableEq Block]

/-- The two sides of each phase matching are the payload/seeds and phase ports. -/
def leftTypes (payload : Kind) (seeds : Finset Kind) : Finset Kind := insert payload seeds

/-- The `J` neighbour and the `F` neighbour of one phase port. Logical
endpoints may coincide until compatible identifications are expanded. -/
def pathAtoms (source target phase : Kind) (j f : Block) : Finset (Atom Kind Block 3) :=
  {.declared 0 source, .declared 1 phase, .declared 2 target,
    .relation j 0 1, .relation f 2 1}

abbrev path (source target phase : Kind) (j f : Block) : Pattern Kind Block where
  count := 3
  atoms := pathAtoms source target phase j f

/-- Exactly the disallowed same-category endpoint types. -/
def badPairs (payload : Kind) (seeds : Finset Kind) : Finset (Kind × Kind) :=
  {(payload, payload)} ∪ seeds ×ˢ seeds

def oppositionLogical (payload : Kind) (seeds : Finset Kind) (phase : Kind)
    (j f : Block) : Finset (Pattern Kind Block) :=
  generated (badPairs payload seeds) (fun p => path p.1 p.2 phase j f)

def opposition (payload : Kind) (seeds : Finset Kind) (phase : Kind)
    (j f : Block) : Finset (Pattern Kind Block) :=
  expand (oppositionLogical payload seeds phase j f)

def matching (payload : Kind) (seeds : Finset Kind) (phase : Kind)
    (b : Block) : Finset (Pattern Kind Block) :=
  DecodedMatchingCatalogue.catalogue (leftTypes payload seeds) {phase} b ∪
    DecodedMatchingCatalogue.catalogue {phase} (leftTypes payload seeds) b

/-- The concrete finite logical phase list, with fully guarded finite sources. -/
def family (payload : Kind) (seeds : Finset Kind) (phase : Kind) (j f g : Block) :
    Finset (Pattern Kind Block) :=
  matching payload seeds phase j ∪ matching payload seeds phase f ∪
    matching payload seeds phase g ∪ opposition payload seeds phase j f ∪
    {DecodedMatchingRules.singleAnchor payload phase j}

@[simp] theorem mem_leftTypes (payload : Kind) (seeds : Finset Kind) (k : Kind) :
    k ∈ leftTypes payload seeds ↔ k = payload ∨ k ∈ seeds := by
  simp [leftTypes]

@[simp] theorem mem_badPairs (payload : Kind) (seeds : Finset Kind) (s t : Kind) :
    (s, t) ∈ badPairs payload seeds ↔
      (s = payload ∧ t = payload) ∨ (s ∈ seeds ∧ t ∈ seeds) := by
  simp [badPairs]

theorem positive_path (s t phase : Kind) (j f : Block) : Positive (path s t phase j f) := by
  intro a ha
  change a ∈ pathAtoms s t phase j f at ha
  simp only [pathAtoms, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> trivial

theorem positive_opposition (payload : Kind) (seeds : Finset Kind) (phase : Kind)
    (j f : Block) (Q : Pattern Kind Block) (hQ : Q ∈ opposition payload seeds phase j f) :
    Positive Q := by
  apply DecodedPositiveIdentifications.positive_expand _ _ Q hQ
  intro P hP
  obtain ⟨p, _, rfl⟩ := (mem_generated _ _ P).mp hP
  exact positive_path p.1 p.2 phase j f

theorem positive_matching (payload : Kind) (seeds : Finset Kind) (phase : Kind)
    (b : Block) (Q : Pattern Kind Block) (hQ : Q ∈ matching payload seeds phase b) :
    Positive Q := by
  rcases Finset.mem_union.mp hQ with hQ | hQ
  · exact DecodedPositiveIdentifications.positive_catalogue _ _ _ Q hQ
  · exact DecodedPositiveIdentifications.positive_catalogue _ _ _ Q hQ

theorem positive_family (payload : Kind) (seeds : Finset Kind) (phase : Kind)
    (j f g : Block) (Q : Pattern Kind Block) (hQ : Q ∈ family payload seeds phase j f g) :
    Positive Q := by
  simp only [family, Finset.mem_union, Finset.mem_singleton] at hQ
  rcases hQ with (((h | h) | h) | h) | rfl
  · exact positive_matching payload seeds phase j Q h
  · exact positive_matching payload seeds phase f Q h
  · exact positive_matching payload seeds phase g Q h
  · exact positive_opposition payload seeds phase j f Q h
  · exact DecodedPositiveIdentifications.positive_singleAnchor payload phase j

theorem opposition_count_le (payload : Kind) (seeds : Finset Kind) (phase : Kind)
    (j f : Block) (Q : Pattern Kind Block) (hQ : Q ∈ opposition payload seeds phase j f) :
    Q.count ≤ 3 := by
  apply expanded_count_le _ 3 _ Q hQ
  intro P hP
  obtain ⟨p, _, rfl⟩ := (mem_generated _ _ P).mp hP
  exact le_rfl

theorem matching_count (payload : Kind) (seeds : Finset Kind) (phase : Kind)
    (b : Block) (Q : Pattern Kind Block) (hQ : Q ∈ matching payload seeds phase b) :
    Q.count = 3 := by
  rcases Finset.mem_union.mp hQ with hQ | hQ
  · exact DecodedMatchingCatalogue.catalogue_count _ _ _ hQ
  · exact DecodedMatchingCatalogue.catalogue_count _ _ _ hQ

theorem family_count_le (payload : Kind) (seeds : Finset Kind) (phase : Kind)
    (j f g : Block) (Q : Pattern Kind Block) (hQ : Q ∈ family payload seeds phase j f g) :
    Q.count ≤ 4 := by
  simp only [family, Finset.mem_union, Finset.mem_singleton] at hQ
  rcases hQ with (((h | h) | h) | h) | rfl
  · rw [matching_count payload seeds phase j Q h]; omega
  · rw [matching_count payload seeds phase f Q h]; omega
  · rw [matching_count payload seeds phase g Q h]; omega
  · exact (opposition_count_le payload seeds phase j f Q h).trans (by omega)
  · exact le_rfl

private theorem path_atoms_card_le (s t phase : Kind) (j f : Block) :
    (path s t phase j f).atoms.card ≤ 5 := by
  simpa only [path, pathAtoms, List.toFinset_cons, List.toFinset_nil, List.length_cons, List.length_nil,
    Finset.insert_empty] using
    (List.toFinset_card_le (l := [Atom.declared (0 : Fin 3) s, .declared 1 phase,
      .declared 2 t, .relation j 0 1, .relation f 2 1]))

private theorem fork_atoms_card_le (s t u : Kind) (b : Block) :
    (DecodedMatchingCatalogue.fork s t u b).atoms.card ≤ 5 := by
  simpa only [DecodedMatchingCatalogue.fork, DecodedMatchingCatalogue.forkAtoms,
    List.toFinset_cons, List.toFinset_nil, List.length_cons, List.length_nil,
    Finset.insert_empty] using
    (List.toFinset_card_le (l := [Atom.declared (0 : Fin 3) s, .declared 1 t,
      .declared 2 u, .relation b 0 1, .relation b 0 2]))

theorem family_atoms_le (payload : Kind) (seeds : Finset Kind) (phase : Kind)
    (j f g : Block) (Q : Pattern Kind Block) (hQ : Q ∈ family payload seeds phase j f g) :
    Q.atoms.card ≤ 6 := by
  have hm (b : Block) (h : Q ∈ matching payload seeds phase b) : Q.atoms.card ≤ 6 := by
    rcases Finset.mem_union.mp h with h | h
    all_goals
      obtain ⟨s,_,t,_,u,_,rfl⟩ := (DecodedMatchingCatalogue.mem_catalogue _ _ b Q).mp h
      exact (fork_atoms_card_le s t u b).trans (by omega)
  simp only [family, Finset.mem_union, Finset.mem_singleton] at hQ
  rcases hQ with (((h | h) | h) | h) | rfl
  · exact hm j h
  · exact hm f h
  · exact hm g h
  · obtain ⟨P,hP,hPQ⟩ := (mem_expand _ Q).mp h
    obtain ⟨p,_,rfl⟩ := (mem_generated _ _ P).mp hP
    exact (quotient_atoms_card_le _ Q hPQ).trans
      ((path_atoms_card_le p.1 p.2 phase j f).trans (by omega))
  · simpa only [DecodedMatchingRules.singleAnchor, DecodedMatchingRules.singleAnchorAtoms,
      List.toFinset_cons, List.toFinset_nil, List.length_cons, List.length_nil,
      Finset.insert_empty] using
      (List.toFinset_card_le (l := [Atom.declared (0 : Fin 4) payload, .declared 1 phase,
        .declared 2 payload, .declared 3 phase, .relation j 0 1, .relation j 2 3]))

theorem matching_subset_family (payload : Kind) (seeds : Finset Kind) (phase : Kind)
    (j f g b : Block) (hb : b = j ∨ b = f ∨ b = g) :
    matching payload seeds phase b ⊆ family payload seeds phase j f g := by
  intro Q hQ
  rcases hb with rfl | rfl | rfl <;> simp [family, hQ]

theorem opposition_subset_family (payload : Kind) (seeds : Finset Kind) (phase : Kind)
    (j f g : Block) :
    opposition payload seeds phase j f ⊆ family payload seeds phase j f g := by
  intro Q hQ
  simp [family, hQ]

theorem anchor_mem_family (payload : Kind) (seeds : Finset Kind) (phase : Kind)
    (j f g : Block) :
    DecodedMatchingRules.singleAnchor payload phase j ∈ family payload seeds phase j f g := by
  simp [family]

section Semantics

variable {Roots : Type u} {Data : Type v}
  [DecidableEq Roots] [DecidableEq Data] [Fintype Kind]

theorem path_atoms_iff (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G I : RGraph (Roots ⊕ Data) 3) (s t phase : Kind) (j f : Block)
    (v : Fin 3 → Data) :
    (∀ A ∈ (path s t phase j f).atoms, Holds E block G I v A) ↔
      GuardedRootCode.candidates E G (v 0) = {s} ∧
      GuardedRootCode.candidates E G (v 1) = {phase} ∧
      GuardedRootCode.candidates E G (v 2) = {t} ∧
      Relation block G j (v 0) (v 1) ∧ Relation block G f (v 2) (v 1) := by
  change (∀ A ∈ pathAtoms s t phase j f, Holds E block G I v A) ↔ _
  simp only [pathAtoms, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, Holds]

/-- Exact meaning of the concrete finite opposition list, including all
compatible coincidences of its logical positions. -/
theorem free_opposition_iff (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G I : RGraph (Roots ⊕ Data) 3) (payload : Kind) (seeds : Finset Kind)
    (phase : Kind) (j f : Block) :
    Free E block (opposition payload seeds phase j f) G I ↔
      ∀ s t, (s = payload ∧ t = payload) ∨ (s ∈ seeds ∧ t ∈ seeds) →
      ∀ a b c : Data, WeakCoreGuarded G (![a, b, c] : Fin 3 → Data) →
        GuardedRootCode.candidates E G a = {s} →
        GuardedRootCode.candidates E G b = {phase} →
        GuardedRootCode.candidates E G c = {t} →
        ¬ (Relation block G j a b ∧ Relation block G f c b) := by
  rw [opposition, ← weakFree_iff_expand]
  constructor
  · intro h s t hst a b c hg ha hb hc hr
    apply h (path s t phase j f)
      ((mem_generated _ _ _).mpr ⟨(s,t), (mem_badPairs payload seeds s t).mpr hst, rfl⟩)
    exact ⟨![a,b,c], hg, (path_atoms_iff E block G I s t phase j f _).mpr
      ⟨ha,hb,hc,hr⟩⟩
  · intro h Q hQ hocc
    obtain ⟨⟨s,t⟩, hst, rfl⟩ := (mem_generated _ _ Q).mp hQ
    obtain ⟨v, hg, hv⟩ := hocc
    have hv' := (path_atoms_iff E block G I s t phase j f v).mp hv
    have heq : (![v 0,v 1,v 2] : Fin 3 → Data) = v := by
      funext k; fin_cases k <;> rfl
    exact h s t ((mem_badPairs payload seeds s t).mp hst) (v 0) (v 1) (v 2)
      (heq.symm ▸ hg) hv'.1 hv'.2.1 hv'.2.2.1 hv'.2.2.2

/-- The opposite-type assertion is a consequence of the finite list. -/
theorem opposite_of_free (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G I : RGraph (Roots ⊕ Data) 3) (payload : Kind) (seeds : Finset Kind)
    (phase : Kind) (j f g : Block)
    (hfree : Free E block (family payload seeds phase j f g) G I)
    (s t : Kind) (hs : s ∈ leftTypes payload seeds) (ht : t ∈ leftTypes payload seeds)
    (a b c : Data) (hg : WeakCoreGuarded G (![a,b,c] : Fin 3 → Data))
    (ha : GuardedRootCode.candidates E G a = {s})
    (hb : GuardedRootCode.candidates E G b = {phase})
    (hc : GuardedRootCode.candidates E G c = {t})
    (hJ : Relation block G j a b) (hF : Relation block G f c b) :
    (s = payload ∧ t ∈ seeds) ∨ (s ∈ seeds ∧ t = payload) := by
  have hf : Free E block (opposition payload seeds phase j f) G I :=
    fun Q hQ => hfree Q (opposition_subset_family payload seeds phase j f g hQ)
  have hbad := (free_opposition_iff E block G I payload seeds phase j f).mp hf
  rcases (mem_leftTypes payload seeds s).mp hs with hs | hs <;>
    rcases (mem_leftTypes payload seeds t).mp ht with ht | ht
  · exact False.elim (hbad s t (Or.inl ⟨hs,ht⟩) a b c hg ha hb hc ⟨hJ,hF⟩)
  · exact Or.inl ⟨hs,ht⟩
  · exact Or.inr ⟨hs,ht⟩
  · exact False.elim (hbad s t (Or.inr ⟨hs,ht⟩) a b c hg ha hb hc ⟨hJ,hF⟩)

end Semantics

end TuranUniversality.StructuralThree.StructuralPhaseRules
