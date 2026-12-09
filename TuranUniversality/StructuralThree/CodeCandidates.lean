module

public import TuranUniversality.Weighted.Codes
public import TuranUniversality.Weighted.LinkModel

@[expose] public section

/-!
# Positive code declarations and their finite certificates

An observed link keeps every compatible code. Completing the link takes the
intersection of those codes; it never chooses a type for an ambiguous vertex.
Every candidate set has a certificate consisting only of observed incidences,
with one incidence for each excluded code. The certificates are explicitly
enumerated by a filter of the powerset of the observed link.

The final section applies these operations to the existing perfect-matching
codes and constructs an actual completed rooted three-graph. Empty catalogues,
empty links, and illegal links are included in the statements.
-/

namespace TuranUniversality.StructuralThree.CodeCandidates

universe u v w

section Catalogue

variable {Pair : Type u} {Kind : Type v}
  [DecidableEq Pair] [Fintype Kind]

/-- All types whose allowed incidences contain the observed link. -/
def candidates (E : Kind → Finset Pair) (I : Finset Pair) : Finset Kind :=
  Finset.univ.filter fun a => I ⊆ E a

@[simp] theorem mem_candidates (E : Kind → Finset Pair) (I : Finset Pair) (a : Kind) :
    a ∈ candidates E I ↔ I ⊆ E a := by
  simp [candidates]

@[simp] theorem candidates_empty (E : Kind → Finset Pair) :
    candidates E ∅ = Finset.univ := by
  ext a
  simp

/-- Deleting present incidences can only enlarge the candidate set. -/
theorem candidates_antitone (E : Kind → Finset Pair) {I J : Finset Pair} (h : I ⊆ J) :
    candidates E J ⊆ candidates E I := by
  intro a ha
  exact (mem_candidates E I a).mpr (h.trans ((mem_candidates E J a).mp ha))

theorem not_mem_candidates_iff (E : Kind → Finset Pair) (I : Finset Pair) (a : Kind) :
    a ∉ candidates E I ↔ ∃ p ∈ I, p ∉ E a := by
  rw [mem_candidates]
  constructor
  · intro h
    by_contra hn
    apply h
    intro p hp
    by_contra he
    exact hn ⟨p, hp, he⟩
  · rintro ⟨p, hp, he⟩ h
    exact he (h hp)

variable [DecidableEq Kind]

/-- Complete an observed link inside its finite incidence universe. For an
illegal link the intersection of the empty code family is the whole universe. -/
def completion (U : Finset Pair) (E : Kind → Finset Pair) (I : Finset Pair) :
    Finset Pair :=
  U.filter fun p => ∀ a ∈ candidates E I, p ∈ E a

@[simp] theorem mem_completion (U : Finset Pair) (E : Kind → Finset Pair)
    (I : Finset Pair) (p : Pair) :
    p ∈ completion U E I ↔ p ∈ U ∧ ∀ a ∈ candidates E I, p ∈ E a := by
  simp [completion]

theorem completion_subset (U : Finset Pair) (E : Kind → Finset Pair) (I : Finset Pair) :
    completion U E I ⊆ U :=
  Finset.filter_subset _ _

theorem subset_completion (U : Finset Pair) (E : Kind → Finset Pair)
    {I : Finset Pair} (hI : I ⊆ U) : I ⊆ completion U E I := by
  intro p hp
  exact (mem_completion U E I p).mpr
    ⟨hI hp, fun a ha => (mem_candidates E I a).mp ha hp⟩

/-- Completing does not declare an ambiguous type or repair an illegal link. -/
theorem candidates_completion (U : Finset Pair) (E : Kind → Finset Pair)
    {I : Finset Pair} (hI : I ⊆ U) :
    candidates E (completion U E I) = candidates E I := by
  apply Finset.Subset.antisymm
  · exact candidates_antitone E (subset_completion U E hI)
  · intro a ha
    apply (mem_candidates E _ a).mpr
    intro p hp
    exact ((mem_completion U E I p).mp hp).2 a ha

theorem completion_idempotent (U : Finset Pair) (E : Kind → Finset Pair)
    {I : Finset Pair} (hI : I ⊆ U) :
    completion U E (completion U E I) = completion U E I := by
  ext p
  simp only [mem_completion, candidates_completion U E hI]

theorem completion_of_singleton (U : Finset Pair) (E : Kind → Finset Pair)
    (I : Finset Pair) (a : Kind) (ha : candidates E I = {a}) (hE : E a ⊆ U) :
    completion U E I = E a := by
  ext p
  simp only [mem_completion, ha, Finset.mem_singleton, forall_eq]
  exact and_iff_right_of_imp (fun hp => hE hp)

theorem completion_of_no_candidates (U : Finset Pair) (E : Kind → Finset Pair)
    (I : Finset Pair) (h : candidates E I = ∅) : completion U E I = U := by
  simp [completion, h]

/-- One present incidence per excluded type preserves the entire candidate set. -/
theorem exists_certificate (E : Kind → Finset Pair) (I : Finset Pair) :
    ∃ J ⊆ I, J.card ≤ Fintype.card Kind - (candidates E I).card ∧
      candidates E J = candidates E I := by
  classical
  let bad : Finset Kind := Finset.univ \ candidates E I
  have hbad (a : bad) : ∃ p ∈ I, p ∉ E a.val :=
    (not_mem_candidates_iff E I a.val).mp (Finset.mem_sdiff.mp a.property).2
  choose p hpI hpE using hbad
  let J : Finset Pair := Finset.univ.image p
  have hJI : J ⊆ I := by
    intro b hb
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
    exact hpI a
  refine ⟨J, hJI, ?_, ?_⟩
  · calc
      J.card ≤ (Finset.univ : Finset bad).card := Finset.card_image_le
      _ = bad.card := by simp
      _ = Fintype.card Kind - (candidates E I).card := by
        simp [bad, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  · apply Finset.Subset.antisymm
    · intro a ha
      by_contra hb
      let a' : bad := ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩⟩
      exact hpE a' ((mem_candidates E J a).mp ha
        (Finset.mem_image.mpr ⟨a', Finset.mem_univ _, rfl⟩))
    · exact candidates_antitone E hJI

theorem exists_declaration_certificate (E : Kind → Finset Pair) (I : Finset Pair)
    (a : Kind) (ha : candidates E I = {a}) :
    ∃ J ⊆ I, J.card ≤ Fintype.card Kind - 1 ∧ candidates E J = {a} := by
  obtain ⟨J, hJI, hcard, hJ⟩ := exists_certificate E I
  exact ⟨J, hJI, by simpa only [ha, Finset.card_singleton] using hcard, hJ.trans ha⟩

theorem exists_illegal_certificate (E : Kind → Finset Pair) (I : Finset Pair)
    (h : candidates E I = ∅) :
    ∃ J ⊆ I, J.card ≤ Fintype.card Kind ∧ candidates E J = ∅ := by
  obtain ⟨J, hJI, hcard, hJ⟩ := exists_certificate E I
  exact ⟨J, hJI, by simpa only [h, Finset.card_empty, Nat.sub_zero] using hcard, hJ.trans h⟩

/-- The complete finite list of bounded positive certificates for a link. -/
def certificates (E : Kind → Finset Pair) (I : Finset Pair) : Finset (Finset Pair) :=
  I.powerset.filter fun J =>
    J.card ≤ Fintype.card Kind - (candidates E I).card ∧ candidates E J = candidates E I

@[simp] theorem mem_certificates (E : Kind → Finset Pair) (I J : Finset Pair) :
    J ∈ certificates E I ↔ J ⊆ I ∧
      J.card ≤ Fintype.card Kind - (candidates E I).card ∧
        candidates E J = candidates E I := by
  simp [certificates]

theorem certificates_nonempty (E : Kind → Finset Pair) (I : Finset Pair) :
    (certificates E I).Nonempty := by
  obtain ⟨J, hJI, hcard, hJ⟩ := exists_certificate E I
  exact ⟨J, (mem_certificates E I J).mpr ⟨hJI, hcard, hJ⟩⟩

/-- Keeping a certificate keeps every exclusion, even when more edges appear. -/
theorem candidates_subset_of_certificate (E : Kind → Finset Pair) {I J K : Finset Pair}
    (hJ : J ∈ certificates E I) (hJK : J ⊆ K) :
    candidates E K ⊆ candidates E I := by
  have h := candidates_antitone E hJK
  rwa [(mem_certificates E I J).mp hJ |>.2.2] at h

omit [DecidableEq Kind] in
/-- Positive declaration certificates force the type among legal extensions.
The nonempty-candidate hypothesis is necessary: adding edges can make a code illegal. -/
theorem declaration_persists (E : Kind → Finset Pair) {I J : Finset Pair}
    (a : Kind) (ha : candidates E I = {a}) (hIJ : I ⊆ J)
    (hJ : (candidates E J).Nonempty) : candidates E J = {a} := by
  have hsub := candidates_antitone E hIJ
  rw [ha] at hsub
  apply Finset.Subset.antisymm hsub
  obtain ⟨b, hb⟩ := hJ
  have hba : b = a := Finset.mem_singleton.mp (hsub hb)
  simpa only [hba] using Finset.singleton_subset_iff.mpr hb

omit [DecidableEq Kind] in
theorem illegality_persists (E : Kind → Finset Pair) {I J : Finset Pair}
    (hI : candidates E I = ∅) (hIJ : I ⊆ J) : candidates E J = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have h := candidates_antitone E hIJ ha
  rw [hI] at h
  exact Finset.notMem_empty a h

end Catalogue

section MatchingCodes

variable {Roots : Type u} {Kind : Type v} {Data : Type w}
  [DecidableEq Roots] [Fintype Roots] [Fintype Kind] [DecidableEq Kind]
  [DecidableEq Data]

/-- The allowed code is the complement of its missing perfect matching. -/
def matchingCode (C : Weighted.CodeSystem Roots Kind) (a : Kind) : Finset (Finset Roots) :=
  Finset.univ.powersetCard 2 \ (C.missing a).pairs

omit [Fintype Kind] [DecidableEq Kind] in
theorem matchingCode_subset (C : Weighted.CodeSystem Roots Kind) (a : Kind) :
    matchingCode C a ⊆ Finset.univ.powersetCard 2 :=
  Finset.sdiff_subset

theorem rootLink_subset_pairs (M : Weighted.RootedModel Roots Data) (d : Data) :
    M.rootLink d ⊆ Finset.univ.powersetCard 2 := by
  intro p hp
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, M.rootLink_uniform d p hp⟩

omit [DecidableEq Kind] in
/-- The generic subset decoder is exactly the existing actual root-link decoder. -/
theorem matching_candidates_eq (C : Weighted.CodeSystem Roots Kind)
    (M : Weighted.RootedModel Roots Data) (d : Data) :
    candidates (matchingCode C) (M.rootLink d) = C.candidates M d := by
  ext a
  rw [mem_candidates, C.mem_candidates]
  constructor
  · intro h
    exact Finset.disjoint_left.mpr fun p hp hpM => (Finset.mem_sdiff.mp (h hp)).2 hpM
  · intro h p hp
    exact Finset.mem_sdiff.mpr ⟨rootLink_subset_pairs M d hp,
      fun hpM => Finset.disjoint_left.mp h hp hpM⟩

omit [DecidableEq Kind] in
theorem present_exclusion_iff (C : Weighted.CodeSystem Roots Kind)
    (M : Weighted.RootedModel Roots Data) (d : Data) (a : Kind) :
    a ∉ C.candidates M d ↔ ∃ p ∈ M.rootLink d, p ∈ (C.missing a).pairs := by
  rw [← matching_candidates_eq C M d, not_mem_candidates_iff]
  constructor
  · rintro ⟨p, hp, hn⟩
    refine ⟨p, hp, ?_⟩
    by_contra hM
    exact hn (Finset.mem_sdiff.mpr ⟨rootLink_subset_pairs M d hp, hM⟩)
  · rintro ⟨p, hp, hM⟩
    exact ⟨p, hp, fun he => (Finset.mem_sdiff.mp he).2 hM⟩

theorem matching_declaration_certificate (C : Weighted.CodeSystem Roots Kind)
    (M : Weighted.RootedModel Roots Data) (d : Data) (a : Kind) (ha : C.Declared M d a) :
    ∃ J ⊆ M.rootLink d, J.card ≤ Fintype.card Kind - 1 ∧
      candidates (matchingCode C) J = {a} := by
  apply exists_declaration_certificate
  rw [matching_candidates_eq]
  exact ha

theorem matching_illegal_certificate (C : Weighted.CodeSystem Roots Kind)
    (M : Weighted.RootedModel Roots Data) (d : Data) (h : C.candidates M d = ∅) :
    ∃ J ⊆ M.rootLink d, J.card ≤ Fintype.card Kind ∧
      candidates (matchingCode C) J = ∅ := by
  apply exists_illegal_certificate
  rwa [matching_candidates_eq]

/-- Code completion changes only the actual two-root links. -/
def completedModel [Fintype Data] (C : Weighted.CodeSystem Roots Kind)
    (M : Weighted.RootedModel Roots Data) : Weighted.RootedModel Roots Data :=
  Weighted.LinkData.model
    { rootTriples := M.rootTriples
      rootLink := fun d => completion (Finset.univ.powersetCard 2) (matchingCode C) (M.rootLink d)
      dataLink := M.dataLink
      dataTriples := M.dataTriples
      rootTriples_uniform := M.rootTriples_uniform
      rootLink_uniform := fun _ _ hp =>
        (Finset.mem_powersetCard.mp (completion_subset _ _ _ hp)).2
      dataLink_uniform := M.dataLink_uniform
      dataTriples_uniform := M.dataTriples_uniform }

@[simp] theorem completedModel_rootLink [Fintype Data] (C : Weighted.CodeSystem Roots Kind)
    (M : Weighted.RootedModel Roots Data) (d : Data) :
    (completedModel C M).rootLink d =
      completion (Finset.univ.powersetCard 2) (matchingCode C) (M.rootLink d) := by
  apply Weighted.LinkData.model_rootLink

@[simp] theorem completedModel_candidates [Fintype Data] (C : Weighted.CodeSystem Roots Kind)
    (M : Weighted.RootedModel Roots Data) (d : Data) :
    C.candidates (completedModel C M) d = C.candidates M d := by
  rw [← matching_candidates_eq, completedModel_rootLink,
    candidates_completion _ _ (rootLink_subset_pairs M d), matching_candidates_eq]

@[simp] theorem completedModel_rootTriples [Fintype Data] (C : Weighted.CodeSystem Roots Kind)
    (M : Weighted.RootedModel Roots Data) : (completedModel C M).rootTriples = M.rootTriples := by
  apply Weighted.LinkData.model_rootTriples

@[simp] theorem completedModel_dataLink [Fintype Data] (C : Weighted.CodeSystem Roots Kind)
    (M : Weighted.RootedModel Roots Data) (r : Roots) :
    (completedModel C M).dataLink r = M.dataLink r := by
  apply Weighted.LinkData.model_dataLink

@[simp] theorem completedModel_dataTriples [Fintype Data] (C : Weighted.CodeSystem Roots Kind)
    (M : Weighted.RootedModel Roots Data) : (completedModel C M).dataTriples = M.dataTriples := by
  apply Weighted.LinkData.model_dataTriples

/-- Completion adds edges to the same actual rooted graph. -/
theorem edges_subset_completedModel [Fintype Data] (C : Weighted.CodeSystem Roots Kind)
    (M : Weighted.RootedModel Roots Data) : M.edges ⊆ (completedModel C M).edges := by
  rintro ⟨p, d⟩ he
  simp only [completedModel, Weighted.LinkData.mem_model_edges]
  have hu := M.uniform (p, d) he
  by_cases hd : d = ∅
  · exact Or.inl ⟨hd, (M.mem_rootTriples p).mpr (by simpa only [hd] using he)⟩
  by_cases hp : p = ∅
  · exact Or.inr (Or.inr (Or.inr
      ⟨hp, (M.mem_dataTriples d).mpr (by simpa only [hp] using he)⟩))
  have hc : d.card = 1 ∨ p.card = 1 := by
    have hdpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hd)
    have hppos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hp)
    dsimp only at hu
    omega
  rcases hc with hc | hc
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
    exact Or.inr (Or.inl ⟨a, rfl,
      subset_completion _ _ (rootLink_subset_pairs M a) ((M.mem_rootLink a p).mpr he)⟩)
  · obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp hc
    exact Or.inr (Or.inr (Or.inl ⟨r, rfl, (M.mem_dataLink r d).mpr he⟩))

end MatchingCodes

end TuranUniversality.StructuralThree.CodeCandidates
