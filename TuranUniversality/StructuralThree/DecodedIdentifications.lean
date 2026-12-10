module

public import TuranUniversality.StructuralThree.DecodedGuardedPatterns

@[expose] public section

/-! # Finite compatible identifications of logical core positions

Before identifications, logical roles may map to the same data vertex.
Only pairs with different target vertices need a root-shadow guard.
Every such witness factors through a surjective map onto at most as many
positions, followed by an injective data assignment. The quotient pattern
then has the existing fully guarded interpretation.

The finite enumeration preserves explicit inequalities, relation endpoints,
and distinct declared types. It does not generate machine-specific rules,
nor does it remove named roots or assert a primitive-recursive encoding.
-/

namespace TuranUniversality.StructuralThree.DecodedIdentifications

open DecodedGuardedPatterns

universe u v w t
variable {Roots : Type u} {Data : Type v} {Kind : Type w} {Block : Type t}

/-- Rename every logical position, retaining all atom information. -/
def reindexAtom {n k : ℕ} (pi : Fin n → Fin k) : Atom Kind Block n → Atom Kind Block k
  | .candidate a s => .candidate (pi a) s
  | .declared a s => .declared (pi a) s
  | .relation b a c => .relation b (pi a) (pi c)
  | .endpoint a => .endpoint (pi a)
  | .distinct a c => .distinct (pi a) (pi c)

section Syntax

variable [DecidableEq Kind] [DecidableEq Block]

/-- The pattern on quotient positions, including all reindexed atoms. -/
def reindex (P : Pattern Kind Block) {k : ℕ} (pi : Fin P.count → Fin k) :
    Pattern Kind Block where
  count := k
  atoms := P.atoms.image (reindexAtom pi)

@[simp] theorem reindex_count (P : Pattern Kind Block) {k : ℕ}
    (pi : Fin P.count → Fin k) : (reindex P pi).count = k := rfl

theorem reindex_atoms_card_le (P : Pattern Kind Block) {k : ℕ}
    (pi : Fin P.count → Fin k) : (reindex P pi).atoms.card ≤ P.atoms.card :=
  Finset.card_image_le

/-- Relations and explicit inequalities may not identify their endpoints. -/
def Separated {n k : ℕ} (pi : Fin n → Fin k) : Atom Kind Block n → Prop
  | .relation _ a c => pi a ≠ pi c
  | .distinct a c => pi a ≠ pi c
  | _ => True

/-- Positions with different singleton declarations may not be identified.
Candidate alternatives are not singleton declarations. -/
def TypeConsistent {n k : ℕ} (pi : Fin n → Fin k) :
    Atom Kind Block n → Atom Kind Block n → Prop
  | .declared a s, .declared c t => pi a = pi c → s = t
  | _, _ => True

def Compatible (P : Pattern Kind Block) {k : ℕ} (pi : Fin P.count → Fin k) : Prop :=
  (∀ a ∈ P.atoms, Separated pi a) ∧
    ∀ a ∈ P.atoms, ∀ c ∈ P.atoms, TypeConsistent pi a c

@[instance_reducible] def instDecidableSeparated {n k : ℕ}
    (pi : Fin n → Fin k) (a : Atom Kind Block n) :
    Decidable (Separated pi a) := by
  cases a <;> unfold Separated <;> infer_instance

attribute [instance] instDecidableSeparated

@[instance_reducible] def instDecidableTypeConsistent {n k : ℕ} (pi : Fin n → Fin k)
    (a c : Atom Kind Block n) : Decidable (TypeConsistent pi a c) := by
  cases a <;> cases c <;> unfold TypeConsistent <;> infer_instance

attribute [instance] instDecidableTypeConsistent

@[instance_reducible] def instDecidableCompatible (P : Pattern Kind Block) {k : ℕ}
    (pi : Fin P.count → Fin k) : Decidable (Compatible P pi) :=
  inferInstanceAs (Decidable ((∀ a ∈ P.atoms, Separated pi a) ∧
    ∀ a ∈ P.atoms, ∀ c ∈ P.atoms, TypeConsistent pi a c))

attribute [instance] instDecidableCompatible

/-- A bounded target size and a map of all original positions. -/
abbrev Identification (n : ℕ) := Σ k : Fin (n + 1), Fin n → Fin k.val

/-- All compatible surjective identifications, without unused positions. -/
def identifications (P : Pattern Kind Block) : Finset (Identification P.count) :=
  Finset.univ.filter fun q => Function.Surjective q.2 ∧ Compatible P q.2

omit [DecidableEq Block] in
@[simp] theorem mem_identifications (P : Pattern Kind Block) (q : Identification P.count) :
    q ∈ identifications P ↔ Function.Surjective q.2 ∧ Compatible P q.2 := by
  simp [identifications]

theorem identification_count_le (P : Pattern Kind Block) (q : Identification P.count) :
    (reindex P q.2).count ≤ P.count := Nat.le_of_lt_succ q.1.isLt

omit [DecidableEq Block] in
/-- An explicit uniform bound for the finite position-identification list.
It includes the empty core, where the bound is `1 * 0 ^ 0 = 1`. -/
theorem identifications_card_le (P : Pattern Kind Block) :
    (identifications P).card ≤ (P.count + 1) * P.count ^ P.count := by
  calc
    (identifications P).card ≤ Fintype.card (Identification P.count) :=
      Finset.card_le_univ _
    _ = ∑ k : Fin (P.count + 1), k.val ^ P.count := by
      simp [Identification, Fintype.card_sigma]
    _ ≤ ∑ _ : Fin (P.count + 1), P.count ^ P.count := by
      apply Finset.sum_le_sum
      intro k _
      exact pow_le_pow_left' (Nat.le_of_lt_succ k.isLt) P.count
    _ = (P.count + 1) * P.count ^ P.count := by simp

/-- Every off-diagonal positional inequality, in a fixed position type. -/
def separationAtoms (n : ℕ) : Finset (Atom Kind Block n) :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p => p.1 ≠ p.2)).image (fun p => Atom.distinct p.1 p.2)

/-- Make the distinctness already implicit in a fully guarded pattern
explicit before using the logical-role interpretation. -/
abbrev separateAll (P : Pattern Kind Block) : Pattern Kind Block where
  count := P.count
  atoms := P.atoms ∪ separationAtoms P.count

@[simp] theorem separateAll_count (P : Pattern Kind Block) :
    (separateAll P).count = P.count := rfl

theorem mem_separateAll_atoms (P : Pattern Kind Block) (a : Atom Kind Block P.count) :
    a ∈ (separateAll P).atoms ↔
      a ∈ P.atoms ∨ ∃ i j : Fin P.count, i ≠ j ∧ Atom.distinct i j = a := by
  change a ∈ P.atoms ∪ separationAtoms P.count ↔ _
  simp only [Finset.mem_union, separationAtoms, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.exists]

theorem separateAll_atoms_card_le (P : Pattern Kind Block) :
    (separateAll P).atoms.card ≤ P.atoms.card + P.count ^ 2 := by
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add_left
  unfold separationAtoms
  apply Finset.card_image_le.trans
  have h := Finset.card_filter_le Finset.univ
    (fun p : Fin P.count × Fin P.count => p.1 ≠ p.2)
  simpa [pow_two] using h

end Syntax

section Semantics

variable [DecidableEq Roots] [DecidableEq Data] [Fintype Kind]
  [DecidableEq Kind] [DecidableEq Block]

omit [DecidableEq Block] in
@[simp] theorem holds_reindex {n k : ℕ}
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (pi : Fin n → Fin k) (f : Fin k → Data)
    (a : Atom Kind Block n) :
    Holds E block G J f (reindexAtom pi a) ↔ Holds E block G J (f ∘ pi) a := by
  cases a <;> rfl

theorem reindex_holds_all_iff
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (P : Pattern Kind Block)
    {k : ℕ} (pi : Fin P.count → Fin k) (f : Fin k → Data) :
    (∀ a ∈ (reindex P pi).atoms, Holds E block G J f a) ↔
      ∀ a ∈ P.atoms, Holds E block G J (f ∘ pi) a := by
  change (∀ a ∈ P.atoms.image (reindexAtom pi), Holds E block G J f a) ↔ _
  constructor
  · intro h a ha
    exact (holds_reindex E block G J pi f a).mp
      (h _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
  · intro h a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact (holds_reindex E block G J pi f b).mpr (h b hb)

/-- Logical positions may coincide; every pair of distinct target vertices
must still have the manuscript's actual root-shadow guard. -/
def WeakCoreGuarded {n : ℕ} (G : RGraph (Roots ⊕ Data) 3) (f : Fin n → Data) : Prop :=
  ∀ a c : Fin n, f a ≠ f c → RootShadow.Adjacent G (f a) (f c)

def WeakOccurs (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (P : Pattern Kind Block) : Prop :=
  ∃ f : Fin P.count → Data, WeakCoreGuarded G f ∧
    ∀ a ∈ P.atoms, Holds E block G J f a

omit [Fintype Kind] [DecidableEq Kind] [DecidableEq Block] in
/-- Factor through the actual finite image. No default target vertex is
chosen, so the empty core and an empty data type are both covered. -/
theorem exists_finite_factorization {n : ℕ} (f : Fin n → Data) :
    ∃ k ≤ n, ∃ pi : Fin n → Fin k, ∃ g : Fin k → Data,
      Function.Surjective pi ∧ Function.Injective g ∧ f = g ∘ pi := by
  classical
  let S : Finset Data := Finset.univ.image f
  let e : S ≃ Fin S.card := S.equivFin
  let pi : Fin n → Fin S.card := fun a => e ⟨f a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
  let g : Fin S.card → Data := fun b => (e.symm b).val
  have hcard : S.card ≤ n := by
    simpa [S] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := f))
  refine ⟨S.card, hcard, pi, g, ?_, ?_, ?_⟩
  · intro b
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (e.symm b).property
    refine ⟨a, ?_⟩
    have heq : (⟨f a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩ : S) = e.symm b :=
      Subtype.ext ha
    change e _ = b
    rw [heq, e.apply_symm_apply]
  · intro a b hab
    exact e.symm.injective (Subtype.ext hab)
  · funext a
    exact congrArg Subtype.val (e.symm_apply_apply
      (⟨f a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩ : S)) |>.symm

omit [DecidableEq Block] in
theorem separated_of_holds {n k : ℕ}
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (pi : Fin n → Fin k) (f : Fin k → Data)
    (a : Atom Kind Block n) (h : Holds E block G J (f ∘ pi) a) : Separated pi a := by
  cases a with
  | candidate a s => trivial
  | declared a s => trivial
  | endpoint a => trivial
  | distinct a c => exact fun hac => h (congrArg f hac)
  | relation b a c =>
      intro hac
      obtain ⟨i, _, he⟩ := h
      have hadj : RootShadow.Adjacent G (f (pi a)) (f (pi c)) := ⟨i, he⟩
      rw [hac] at hadj
      exact RootShadow.adjacent_irrefl G (f (pi c)) hadj

omit [DecidableEq Block] in
theorem typeConsistent_of_holds {n k : ℕ}
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (pi : Fin n → Fin k) (f : Fin k → Data)
    (a c : Atom Kind Block n)
    (ha : Holds E block G J (f ∘ pi) a) (hc : Holds E block G J (f ∘ pi) c) :
    TypeConsistent pi a c := by
  cases a <;> cases c <;> try exact True.intro
  rename_i a s c t
  intro hac
  change GuardedRootCode.candidates E G (f (pi a)) = {s} at ha
  change GuardedRootCode.candidates E G (f (pi c)) = {t} at hc
  rw [hac] at ha
  exact Finset.singleton_inj.mp (ha.symm.trans hc)

omit [DecidableEq Block] in
theorem compatible_of_holds
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (P : Pattern Kind Block)
    {k : ℕ} (pi : Fin P.count → Fin k) (f : Fin k → Data)
    (h : ∀ a ∈ P.atoms, Holds E block G J (f ∘ pi) a) : Compatible P pi := by
  constructor
  · intro a ha
    exact separated_of_holds E block G J pi f a (h a ha)
  · intro a ha c hc
    exact typeConsistent_of_holds E block G J pi f a c (h a ha) (h c hc)

/-- Completeness of the finite compatible-identification enumeration.
Each output uses the existing fully guarded, hence injective, interpretation. -/
theorem weakOccurs_iff_identification
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (P : Pattern Kind Block) :
    WeakOccurs E block G J P ↔
      ∃ q ∈ identifications P, Occurs E block G J (reindex P q.2) := by
  constructor
  · rintro ⟨f, hguard, hatoms⟩
    obtain ⟨k, hk, pi, g, hsurj, hinj, hfg⟩ := exists_finite_factorization f
    have hatoms' : ∀ a ∈ P.atoms, Holds E block G J (g ∘ pi) a := by
      rw [← hfg]
      exact hatoms
    let q : Identification P.count := ⟨⟨k, Nat.lt_succ_of_le hk⟩, pi⟩
    refine ⟨q, (mem_identifications P q).mpr
      ⟨hsurj, compatible_of_holds E block G J P pi g hatoms'⟩, ?_⟩
    refine ⟨g, ?_, (reindex_holds_all_iff E block G J P pi g).mpr hatoms'⟩
    intro a c hac
    obtain ⟨a', rfl⟩ := hsurj a
    obtain ⟨c', rfl⟩ := hsurj c
    rw [hfg] at hguard
    exact hguard a' c' (hinj.ne hac)
  · rintro ⟨q, _, f, hguard, hatoms⟩
    refine ⟨f ∘ q.2, ?_, (reindex_holds_all_iff E block G J P q.2 f).mp hatoms⟩
    intro a c hac
    exact hguard (q.2 a) (q.2 c) (fun heq => hac (congrArg f heq))

/-- The explicit separation atoms require precisely injectivity of the
data assignment, in addition to the original atoms. -/
theorem separateAll_holds_iff
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (P : Pattern Kind Block) (f : Fin P.count → Data) :
    (∀ a ∈ (separateAll P).atoms, Holds E block G J f a) ↔
      (∀ a ∈ P.atoms, Holds E block G J f a) ∧ Function.Injective f := by
  constructor
  · intro h
    constructor
    · intro a ha
      exact h a ((mem_separateAll_atoms P a).mpr (Or.inl ha))
    · intro i j hij
      by_contra hne
      have h' := h (.distinct i j)
        ((mem_separateAll_atoms P _).mpr (Or.inr ⟨i, j, hne, rfl⟩))
      exact h' hij
  · rintro ⟨h, hinj⟩ a ha
    rcases (mem_separateAll_atoms P a).mp ha with ha | ⟨i, j, hij, rfl⟩
    · exact h a ha
    · exact hinj.ne hij

/-- Reinterpreting an existing fully guarded rule keeps its original
distinctness after making all inequalities explicit. -/
theorem weakOccurs_separateAll_iff
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (P : Pattern Kind Block) :
    WeakOccurs E block G J (separateAll P) ↔ Occurs E block G J P := by
  constructor
  · rintro ⟨f, hguard, hatoms⟩
    obtain ⟨ha, hinj⟩ := (separateAll_holds_iff E block G J P f).mp hatoms
    exact ⟨f, fun a c hac => hguard a c (hinj.ne hac), ha⟩
  · rintro ⟨f, hguard, hatoms⟩
    refine ⟨f, ?_, (separateAll_holds_iff E block G J P f).mpr
      ⟨hatoms, hguard.injective G f⟩⟩
    intro a c hac
    exact hguard a c (fun heq => hac (congrArg f heq))

end Semantics

end TuranUniversality.StructuralThree.DecodedIdentifications
