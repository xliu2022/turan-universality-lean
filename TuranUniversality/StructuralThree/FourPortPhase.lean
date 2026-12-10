module

public import TuranUniversality.StructuralThree.GuardedCloneExpectation

@[expose] public section

/-!
# The finite four-port phase dichotomy

The V5 phase anchor has two X ports (payload, seed) and two phase ports.
The J and F matchings provide the two opposite cross-pairings.  When the
third relation G is a complete matching on these four ports, there are
exactly two possible configurations: the J pairing or the F pairing.

This is the finite combinatorial core of phase completion.  It is not yet
the proof that zero deficit forces the original physical G relation to be
complete, nor the global no-mixed-phase theorem.
-/

namespace TuranUniversality.StructuralThree.FourPortPhase

/-- The J relation pairs corresponding ports. -/
def J (source target : Bool) : Prop := target = source

/-- The F relation pairs opposite ports. -/
def F (source target : Bool) : Prop := target = !source

/-- Every injective map on the two ports is either identity or swap. -/
theorem injective_two_ports (g : Bool → Bool) (hinj : Function.Injective g) :
    (∀ a, g a = a) ∨ (∀ a, g a = !a) := by
  cases h0 : g false <;> cases h1 : g true
  · have heq : false = true := hinj (h0.trans h1.symm)
    cases heq
  · left
    intro a
    cases a <;> simp [h0, h1]
  · right
    intro a
    cases a <;> simp [h0, h1]
  · have heq : false = true := hinj (h0.trans h1.symm)
    cases heq

/-- Exact matching requirements for a G relation on the four ports:
every source has a unique partner, and no target is used twice. -/
def CompleteMatching (R : Bool → Bool → Prop) : Prop :=
  (∀ a, ∃ b, R a b ∧ ∀ c, R a c → c = b) ∧
  (∀ a b c, R a c → R b c → a = b)

/-- A zero-defect complete phase-port matching has only the two allowed
phases, as an identity of the *whole* incidence relation. -/
theorem complete_matching_is_J_or_F (R : Bool → Bool → Prop)
    (h : CompleteMatching R) :
    (∀ a b, R a b ↔ J a b) ∨ (∀ a b, R a b ↔ F a b) := by
  classical
  let g : Bool → Bool := fun a => Classical.choose (h.1 a)
  have hg (a : Bool) : R a (g a) ∧ ∀ c, R a c → c = g a :=
    Classical.choose_spec (h.1 a)
  have hginj : Function.Injective g := by
    intro a b hab
    apply h.2 a b (g a) (hg a).1
    simpa [hab] using (hg b).1
  have hrel (a b : Bool) : R a b ↔ b = g a := by
    constructor
    · exact (hg a).2 b
    · intro hb
      rw [hb]
      exact (hg a).1
  rcases injective_two_ports g hginj with hJ | hF
  · left
    intro a b
    rw [hrel, hJ a]
    rfl
  · right
    intro a b
    rw [hrel, hF a]
    rfl

/-- Both listed phases really are complete matchings. -/
theorem J_complete : CompleteMatching J := by
  constructor
  · intro a
    exact ⟨a, rfl, fun c hc => hc⟩
  · intro a b c hac hbc
    exact (hbc.symm.trans hac).symm

theorem F_complete : CompleteMatching F := by
  constructor
  · intro a
    refine ⟨!a, rfl, ?_⟩
    intro c hc
    exact hc
  · intro a b c hac hbc
    cases a <;> cases b <;> simp_all [F]


/-- A complete two-by-two phase matching is determined by a single edge
through the distinguished payload port.  This is the finite overlap
rigidity needed when two phase certificates share their anchor data. -/
theorem same_phase_of_common_payload_edge (R S : Bool → Bool → Prop)
    (hR : CompleteMatching R) (hS : CompleteMatching S)
    (hcommon : ∃ b : Bool, R false b ∧ S false b) :
    ∀ a b, R a b ↔ S a b := by
  rcases complete_matching_is_J_or_F R hR with hRJ | hRF
  · rcases complete_matching_is_J_or_F S hS with hSJ | hSF
    · intro a b
      exact (hRJ a b).trans (hSJ a b).symm
    · obtain ⟨b, hr, hs⟩ := hcommon
      have h1 := (hRJ false b).mp hr
      have h2 := (hSF false b).mp hs
      cases b <;> simp_all [J, F]
  · rcases complete_matching_is_J_or_F S hS with hSJ | hSF
    · obtain ⟨b, hr, hs⟩ := hcommon
      have h1 := (hRF false b).mp hr
      have h2 := (hSJ false b).mp hs
      cases b <;> simp_all [J, F]
    · intro a b
      exact (hRF a b).trans (hSF a b).symm

end TuranUniversality.StructuralThree.FourPortPhase
