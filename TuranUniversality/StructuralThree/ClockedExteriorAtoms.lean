module

public import TuranUniversality.StructuralThree.StructuralClockedAnchorExtinction
public import TuranUniversality.StructuralThree.ClockedNonhaltingAtoms

/-!
# Uniform indexed-atom bounds outside the fixed construction's anchor

The modulus depends only on the fixed finite machine and the requested
accuracy.  It does not depend on the host carrier, the chosen cylinder,
or its dimensions.  The anchor condition concerns literal edges of the
actual decoded phase system, and is discharged by zeroing the payload of
one actual payload-J edge.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedExteriorAtoms

open scoped BigOperators
open TuranUniversality.Computation Effective ClockedFixedParameters
  StructuralPhysicalTypes RootedGraphSplit

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

noncomputable def threshold (p : Parameters) (ε : ℝ) : ℝ :=
  ClockedNonhaltingAtoms.threshold p ε (Nat.ceil (32 / ε))

theorem threshold_pos (p : Parameters) (ε : ℝ) (hε : 0 < ε) :
    0 < threshold p ε :=
  ClockedNonhaltingAtoms.threshold_pos p ε hε _

universe u
variable (p : Parameters) (β : BinaryWord)
  {Data : Type u} [Fintype Data] [DecidableEq Data]
  (G : RGraph (p.Roots ⊕ Data) 3)
  (hG : RootedGraphPatterns.Free (p.rootedFamily β) G)
  (hcover : DecodedMatchingExtraction.Covered (outer G) Finset.univ)

local notation "term" => StructuralClockedMachine.terminal p.padding
local notation "init" => StructuralClockedMachine.initial p.padding
local notation "seed" => StructuralClockedMachine.seed p.padding
local notation "P" => decodeGraph (forbiddenCompiler β)
local notation "E" => codePairs p.scalar.codes
local notation "rules" => StructuralClockedMachine.rules p.padding β
local notation "hC" => StructuralWindowCompiler.causal_avoidance term init seed P E p.scalar.rootBlock rules G hG
local notation "hL" => StructuralCausalRules.local_avoidance term init seed P E p.scalar.rootBlock G hC

noncomputable def phaseSystem :=
  StructuralLocalCompiler.phaseSystem term init seed P E p.scalar.rootBlock G hL Finset.univ hcover

def AnchorsZero (x : Data → ℝ) : Prop :=
  StructuralClockedAnchorPast.AnchorZero (StatePadding.universalMachine p.padding)
    (tapeInput (encodeWord β)) P E p.scalar.rootBlock G hG Finset.univ hcover x

/-- Single anchoring is an actual forbidden-pattern consequence.  A single
real payload-J edge therefore suffices for the exterior anchor condition. -/
theorem anchorsZero_of_chosen (x : Data → ℝ) {a b : Data}
    (ha : a ∈ (phaseSystem p β G hG hcover).payload)
    (hab : (a, b) ∈ (phaseSystem p β G hG hcover).J.pairs) (hzero : x a = 0) :
    AnchorsZero p β G hG hcover x :=
  StructuralClockedAnchorExtinction.anchorZero_of_chosen
    (StatePadding.universalMachine p.padding) (tapeInput (encodeWord β))
    P E p.scalar.rootBlock G hG Finset.univ hcover x ha hab hzero

variable (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) (hmass : ∑ a, x a ≤ 1)
  (hanchor : AnchorsZero p β G hG hcover x)

include hx hmass hanchor in
theorem indexed_lt (ε : ℝ) (hε : 0 < ε)
    (hD : ClockedNonhaltingDefect.defect p β G hG hcover x < threshold p ε)
    (a : Data) (k : p.PhysicalKinds)
    (hdecl : GuardedRootCode.candidates E (outer G) a = {k})
    (hk : k ≠ neutral term) : x a < ε :=
  StructuralClockedAnchorExtinction.indexed_lt
    (StatePadding.universalMachine p.padding) (tapeInput (encodeWord β))
    P E p.scalar.rootBlock G hG Finset.univ hcover x hx hmass (by simp) hanchor
    ε hε (Nat.ceil (32 / ε)) (Nat.le_ceil _) hD a (Finset.mem_univ a) k hdecl hk

include hx hmass hanchor in
theorem indexed_square_le (ε : ℝ) (hε : 0 < ε)
    (hD : ClockedNonhaltingDefect.defect p β G hG hcover x < threshold p ε)
    (I : Finset Data)
    (hI : ∀ a ∈ I, ∃ k : p.PhysicalKinds,
      GuardedRootCode.candidates E (outer G) a = {k} ∧ k ≠ neutral term) :
    ∑ a ∈ I, (x a)^2 ≤ ε :=
  StructuralClockedAnchorExtinction.indexed_square_le
    (StatePadding.universalMachine p.padding) (tapeInput (encodeWord β))
    P E p.scalar.rootBlock G hG Finset.univ hcover x hx hmass (by simp) hanchor
    ε hε (Nat.ceil (32 / ε)) (Nat.le_ceil _) hD I (Finset.subset_univ _) hI

include hx hmass hanchor in
/-- The exact core/exterior defect split can feed its actual score
remainder straight into the uniform finite-state cutoff. -/
theorem indexed_square_le_of_deficit (ε γ deficit : ℝ) (hε : 0 < ε) (hγ : 0 < γ)
    (hbudget : γ * ClockedNonhaltingDefect.defect p β G hG hcover x ≤ deficit)
    (hsmall : deficit < γ * threshold p ε) (I : Finset Data)
    (hI : ∀ a ∈ I, ∃ k : p.PhysicalKinds,
      GuardedRootCode.candidates E (outer G) a = {k} ∧ k ≠ neutral term) :
    ∑ a ∈ I, (x a)^2 ≤ ε := by
  apply indexed_square_le p β G hG hcover x hx hmass hanchor ε hε _ I hI
  exact (mul_lt_mul_iff_right₀ hγ).mp (lt_of_le_of_lt hbudget hsmall)

end TuranUniversality.StructuralThree.ClockedExteriorAtoms
