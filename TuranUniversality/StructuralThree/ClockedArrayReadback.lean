module

public import TuranUniversality.StructuralThree.SaturatedIncidenceReadback
public import TuranUniversality.StructuralThree.ClockedFiniteArray
public import TuranUniversality.StructuralThree.ClockedCandidateBaseline

@[expose] public section

/-! # The actual packet array reads the canonical named incidence bits

Every entry is computed from an original vertex's actual candidate set
and the actual root-block edges.  Code/block normalization preserves this
array.  An exact named palette in a good sample therefore reads exactly
the genuine canonical core-and-neutral array, with all roots fixed.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedArrayReadback

open Weighted TuranUniversality.Computation ClockedFixedParameters ClockedCompletedUpper
  RootedGraphSplit DecodedGuardedPatterns SaturatedIncidenceReadback

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

universe u v c
variable (p : Parameters) {Data : Type u} [Fintype Data] [DecidableEq Data]

def entry (G : RGraph (p.Roots ⊕ Data) 3) (e : Fin 7) (a b : Data) : ℝ :=
  readBit p.scalar G (ClockedCandidateBaseline.kind p G) e a b

/-- A local pair-packet array for the literal independent sampling law.
The auxiliary pair packet has the singleton type `Unit`. -/
def array {I : Type v} (G : RGraph (p.Roots ⊕ Data) 3) :
    Fin 7 → I → I → Data → Data → Unit → ℝ :=
  fun e _ _ a b _ => entry p G e a b

def packetType {I : Type v} (G : RGraph (p.Roots ⊕ Data) 3) : I → Data → p.PhysicalKinds :=
  fun _ a => ClockedCandidateBaseline.kind p G a

omit [Fintype Data] in
theorem entry_symm (G : RGraph (p.Roots ⊕ Data) 3) (e : Fin 7) (a b : Data) :
    entry p G e a b = entry p G e b a := readBit_symm _ _ _ _ _ _

omit [Fintype Data] in
theorem array_symm {I : Type v} (G : RGraph (p.Roots ⊕ Data) 3)
    (e : Fin 7) (i j : I) (a b : Data) (s : Unit) :
    array p G e i j a b s = array p G e j i b a s := entry_symm p G e a b

theorem module_root (e : Fin 7) : ∃ r : p.Roots, p.scalar.rootBlock r = some e := by
  have hu := ConcreteInnerGap.uniformUpper_bounds.1.le
  have hn : 0 ≤ 512 * ConcreteInnerGap.uniformUpper * (Fintype.card p.PhysicalKinds : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) hu) (Nat.cast_nonneg _)
  have hL : 0 < ((2*p.moduleHalf : ℕ) : ℝ) := hn.trans_lt p.thresholds.core_reserve
  have hL' : 0 < 2*p.moduleHalf := by exact_mod_cast hL
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (hL'.trans_le (p.thresholds.block_lower e))
  exact ⟨r,(Finset.mem_filter.mp hr).2⟩

variable {Components : Type c} [Fintype Components]

theorem kind_saturated (P : SaturatedPresentation p.scalar Data Components) (a : Data) :
    ClockedCandidateBaseline.kind p P.graph a = P.kind a :=
  ClockedCandidateBaseline.kind_of_declared p P.graph a (P.kind a)
    (P.graph_declared p.thresholds.ambiguity.roots_pos a)

theorem entry_saturated (P : SaturatedPresentation p.scalar Data Components)
    (e : Fin 7) (a b : Data) :
    entry p P.graph e a b = PhysicalIncidenceDegrees.bit (P.relation e).incidence a b := by
  have hk : ClockedCandidateBaseline.kind p P.graph = P.kind := funext (kind_saturated p P)
  rw [entry,hk]
  exact readBit_actual P e (module_root p e) a b

variable {Data' : Type v} [Fintype Data'] [DecidableEq Data']

omit [Fintype Data] in
theorem kind_embedding (G : RGraph (p.Roots ⊕ Data) 3) (f : Data' ↪ Data) (a : Data') :
    ClockedCandidateBaseline.kind p (RootedDataEmbedding.graph G f) a =
      ClockedCandidateBaseline.kind p G (f a) :=
  ClockedCandidateBaseline.kind_congr p _ _ _ _ (RootedDataEmbedding.candidates _ G f a)

omit [Fintype Data] in
theorem entry_embedding (G : RGraph (p.Roots ⊕ Data) 3) (f : Data' ↪ Data)
    (e : Fin 7) (a b : Data') :
    entry p (RootedDataEmbedding.graph G f) e a b = entry p G e (f a) (f b) := by
  have hk : ClockedCandidateBaseline.kind p (RootedDataEmbedding.graph G f) =
      ClockedCandidateBaseline.kind p G ∘ f := funext (kind_embedding p G f)
  rw [entry,hk]
  exact readBit_embedding G _ f e a b

omit [Fintype Data] in
theorem relation_outer (G : RGraph (p.Roots ⊕ Data) 3) (e : Fin 7) (a b : Data) :
    Relation p.scalar.rootBlock (outer G) (some e) a b ↔
      Relation p.scalar.rootBlock G (some e) a b := by
  unfold Relation
  simp only [mem_outer]
  have hroot (r : p.Roots) :
      ({Sum.inl r,Sum.inr a,Sum.inr b} : Finset (p.Roots ⊕ Data)).toLeft.Nonempty :=
    ⟨r,Finset.mem_toLeft.mpr (by simp)⟩
  simp only [hroot,and_true]

theorem entry_normalized (G : RGraph (p.Roots ⊕ Data) 3) (e : Fin 7) (a b : Data) :
    entry p (ClockedRawLaw.outerGraph p G) e a b = entry p G e a b := by
  classical
  have hr : Relation p.scalar.rootBlock (ClockedRawLaw.outerGraph p G) (some e) a b ↔
      Relation p.scalar.rootBlock G (some e) a b :=
    (DecodedPatternOperations.relation_normalize _ _ _ _ a b).trans (relation_outer p G e a b)
  unfold entry
  rw [ClockedCandidateBaseline.kind_normalized]
  have he : (Opposite (p.scalar.modules e) (ClockedCandidateBaseline.kind p G a)
      (ClockedCandidateBaseline.kind p G b) ∧
        Relation p.scalar.rootBlock (ClockedRawLaw.outerGraph p G) (some e) a b) ↔
      (Opposite (p.scalar.modules e) (ClockedCandidateBaseline.kind p G a)
        (ClockedCandidateBaseline.kind p G b) ∧
          Relation p.scalar.rootBlock G (some e) a b) := and_congr_right (fun _ => hr)
  by_cases h : Opposite (p.scalar.modules e) (ClockedCandidateBaseline.kind p G a)
      (ClockedCandidateBaseline.kind p G b) ∧ Relation p.scalar.rootBlock G (some e) a b
  · have hh := he.mpr h
    simp [readBit,h,hh]
  · have hh := (not_congr he).mpr h
    simp [readBit,h,hh]

variable {β : BinaryWord} (A : History p β) (phase : Bool)

omit [Fintype Data] in
/-- An exact root-fixed named palette determines the actual candidate
type of every named original vertex. -/
theorem kind_of_named_palette (G : RGraph (p.Roots ⊕ Data) 3)
    (f : ClockedFiniteArray.Slot p A ↪ Data)
    (hG : G.pullback (RootedDataEmbedding.embedding f) = (ClockedFiniteArray.presentation p A phase).graph)
    (a : ClockedFiniteArray.Slot p A) :
    ClockedCandidateBaseline.kind p G (f a) = ClockedFiniteArray.kind p A a := by
  have hk := kind_embedding p G f a
  rw [RootedDataEmbedding.graph_eq_pullback,hG,kind_saturated] at hk
  exact hk.symm

omit [Fintype Data] in
/-- This is the array identity used in good independent samples; no new
declaration or interpretation premise is required beyond their exact
actual named palette. -/
theorem entry_of_named_palette (G : RGraph (p.Roots ⊕ Data) 3)
    (f : ClockedFiniteArray.Slot p A ↪ Data)
    (hG : G.pullback (RootedDataEmbedding.embedding f) = (ClockedFiniteArray.presentation p A phase).graph)
    (e : Fin 7) (a b : ClockedFiniteArray.Slot p A) :
    entry p G e (f a) (f b) = ClockedFiniteArray.entry p A phase e a b := by
  have he := entry_embedding p G f e a b
  rw [RootedDataEmbedding.graph_eq_pullback,hG,entry_saturated] at he
  exact he.symm

end TuranUniversality.StructuralThree.ClockedArrayReadback
