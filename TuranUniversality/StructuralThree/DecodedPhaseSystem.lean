module

public import TuranUniversality.StructuralThree.StructuralPhaseRules
public import TuranUniversality.StructuralThree.DecodedMatchingExtraction
public import TuranUniversality.StructuralThree.PhaseRelations

@[expose] public section

/-! # Extracting the actual phase system from its finite grammar

The phase matchings and their opposite-type and single-anchor properties
are derived from the concrete finite forbidden list. Extraction applies to
any root-shadow pair-covered set, in particular to a reduced positive support.
-/

namespace TuranUniversality.StructuralThree.DecodedPhaseSystem

open DecodedGuardedPatterns DecodedMatchingCatalogue StructuralPhaseRules
  DecodedMatchingExtraction

universe u v w t
variable {Roots : Type u} {Data : Type v} {Kind : Type w} {Block : Type t}
  [DecidableEq Roots] [DecidableEq Data] [Fintype Kind] [DecidableEq Kind]
  [DecidableEq Block]

noncomputable def matchingAt (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G I : RGraph (Roots ⊕ Data) 3) (payload : Kind) (seeds : Finset Kind)
    (phase : Kind) (j f g b : Block) (hb : b = j ∨ b = f ∨ b = g)
    (S : Finset Data)
    (hfree : Free E block (family payload seeds phase j f g) G I)
    (hcover : Covered G S) :
    Weighted.PartialMatching (vertices E G (leftTypes payload seeds) S)
      (vertices E G {phase} S) :=
  DecodedMatchingExtraction.matching E block (family payload seeds phase j f g) G I
    (leftTypes payload seeds) {phase} b S
    ((Finset.subset_union_left).trans (matching_subset_family payload seeds phase j f g b hb))
    ((Finset.subset_union_right).trans (matching_subset_family payload seeds phase j f g b hb))
    hfree hcover

@[simp] theorem matchingAt_pairs (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G I : RGraph (Roots ⊕ Data) 3) (payload : Kind) (seeds : Finset Kind)
    (phase : Kind) (j f g b : Block) (hb : b = j ∨ b = f ∨ b = g)
    (S : Finset Data)
    (hfree : Free E block (family payload seeds phase j f g) G I)
    (hcover : Covered G S) :
    (matchingAt E block G I payload seeds phase j f g b hb S hfree hcover).pairs =
      pairs E block G (leftTypes payload seeds) {phase} b S := rfl

private theorem weakGuard_three (G : RGraph (Roots ⊕ Data) 3)
    (S : Finset Data) (hcover : Covered G S) (a b c : Data)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    DecodedIdentifications.WeakCoreGuarded G (![a,b,c] : Fin 3 → Data) := by
  have hv : ∀ k : Fin 3, (![a,b,c] : Fin 3 → Data) k ∈ S := by
    intro k; fin_cases k <;> simp_all
  intro k l hne
  exact hcover _ (hv k) _ (hv l) hne

private theorem payload_membership (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (payload s : Kind) (S : Finset Data)
    (a : Data) (ha : a ∈ S) (hs : GuardedRootCode.candidates E G a = {s}) :
    a ∈ vertices E G {payload} S ↔ s = payload := by
  rw [mem_vertices_singleton]
  simp only [ha, true_and, hs, Finset.singleton_inj]

/-- Every field is established from the literal finite phase pattern family. -/
noncomputable def system (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G I : RGraph (Roots ⊕ Data) 3) (payload : Kind) (seeds : Finset Kind)
    (phase : Kind) (j f g : Block) (S : Finset Data)
    (hpayload : payload ∉ seeds) (hphase : phase ∉ leftTypes payload seeds)
    (hfree : Free E block (family payload seeds phase j f g) G I)
    (hcover : Covered G S) : PhaseRelations.System Data where
  X := vertices E G (leftTypes payload seeds) S
  Y := vertices E G {phase} S
  disjoint := vertices_disjoint E G _ _ S (by
    apply Finset.disjoint_right.mpr
    intro k hk hleft
    have heq := Finset.mem_singleton.mp hk
    exact hphase (heq ▸ hleft))
  payload := vertices E G {payload} S
  payload_subset := vertices_mono E G _ _ S (by
    intro k hk
    have heq := Finset.mem_singleton.mp hk
    simp [heq])
  J := matchingAt E block G I payload seeds phase j f g j (Or.inl rfl) S hfree hcover
  F := matchingAt E block G I payload seeds phase j f g f (Or.inr (Or.inl rfl)) S hfree hcover
  G := matchingAt E block G I payload seeds phase j f g g (Or.inr (Or.inr rfl)) S hfree hcover
  opposite := by
    intro a c b hJ hF
    obtain ⟨ha,hb,hJ⟩ := (mem_pairs E block G _ _ j S (a,b)).mp hJ
    obtain ⟨hc,_,hF⟩ := (mem_pairs E block G _ _ f S (c,b)).mp hF
    obtain ⟨haS,s,hs,hsa⟩ := (mem_vertices E G _ S a).mp ha
    obtain ⟨hcS,t,ht,htc⟩ := (mem_vertices E G _ S c).mp hc
    obtain ⟨hbS,hpb⟩ := (mem_vertices_singleton E G phase S b).mp hb
    have hop := opposite_of_free E block G I payload seeds phase j f g hfree s t hs ht
      a b c (weakGuard_three G S hcover a b c haS hbS hcS) hsa hpb htc hJ hF
    rw [payload_membership E G payload s S a haS hsa,
      payload_membership E G payload t S c hcS htc]
    rcases hop with ⟨rfl,htSeed⟩ | ⟨hsSeed,rfl⟩
    · simp only [true_iff]
      intro heq
      exact hpayload (heq ▸ htSeed)
    · simp only [not_true_eq_false, iff_false]
      intro heq
      exact hpayload (heq ▸ hsSeed)
  anchor := by
    intro p q b c hp hq hJ hJ'
    obtain ⟨hpS,hp⟩ := (mem_vertices_singleton E G payload S p).mp hp
    obtain ⟨hqS,hq⟩ := (mem_vertices_singleton E G payload S q).mp hq
    obtain ⟨_,hb,hJ⟩ := (mem_pairs E block G _ _ j S (p,b)).mp hJ
    obtain ⟨_,hc,hJ'⟩ := (mem_pairs E block G _ _ j S (q,c)).mp hJ'
    obtain ⟨hbS,hb⟩ := (mem_vertices_singleton E G phase S b).mp hb
    obtain ⟨hcS,hc⟩ := (mem_vertices_singleton E G phase S c).mp hc
    have hforward : DecodedMatchingRules.matchingFork payload phase j ∈
        family payload seeds phase j f g := by
      apply matching_subset_family payload seeds phase j f g j (Or.inl rfl)
      apply Finset.mem_union_left
      exact fork_mem_catalogue _ _ _ (by simp) (by simp) (by simp)
    have hbackward : DecodedMatchingRules.matchingFork phase payload j ∈
        family payload seeds phase j f g := by
      apply matching_subset_family payload seeds phase j f g j (Or.inl rfl)
      apply Finset.mem_union_right
      exact fork_mem_catalogue _ _ _ (by simp) (by simp) (by simp)
    have hkind : payload ≠ phase := by
      intro heq
      apply hphase
      simp [← heq]
    have hguard : ∀ a ∈ ({p,b,q,c} : Finset Data),
        ∀ d ∈ ({p,b,q,c} : Finset Data), a ≠ d → RootShadow.Adjacent G a d := by
      intro a ha d hd hne
      apply hcover a _ d _ hne
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> assumption
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> assumption
    exact (DecodedMatchingRules.anchor_pair_unique E block (family payload seeds phase j f g)
      G I payload phase j hkind hforward hbackward
      (anchor_mem_family payload seeds phase j f g) hfree p b q c hp hb hq hc hJ hJ' hguard).1

end TuranUniversality.StructuralThree.DecodedPhaseSystem
