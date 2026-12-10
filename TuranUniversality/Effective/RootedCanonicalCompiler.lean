module

public import TuranUniversality.Effective.RootedPatternPrimrec
public import TuranUniversality.Effective.FiniteApproximation
public import TuranUniversality.Effective.UniformChecksPrimrec
public import TuranUniversality.Effective.NaturalArithmetic
public import TuranUniversality.StructuralThree.RootedCanonicalFamily

@[expose] public section

/-! # A primitive-recursive compiler for actual rooted graph lists

The output decodes to the existing `RootedCanonicalFamily.family` at its
actual failed-rooting and private-pair-extension cutoff. The checker is the
exact partial-rooted checker, followed by a bounded ordinary homomorphism
search. Root count and the entire rooted pattern list vary jointly.
-/

namespace TuranUniversality.Effective.RootedPatternCodes

open StructuralThree
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 400000

def Canonical (q : ℕ) (cs : List Code) (g : Code) : Prop :=
  ∃ d ∈ Uniform.boundedCodes 3 g.1, Admits q cs d ∧ Uniform.HasHom 3 g d

instance (q : ℕ) (cs : List Code) (g : Code) : Decidable (Canonical q cs g) := by
  unfold Canonical
  infer_instance

theorem canonical_iff (q : ℕ) (cs : List Code) (g : Code) :
    Canonical q cs g ↔ RootedCanonicalClass.Canonical (family q cs) (Uniform.decode 3 g) := by
  rw [RootedCanonicalClass.canonical_iff_bounded_target]
  constructor
  · rintro ⟨d, hd, ha, hh⟩
    refine ⟨Uniform.decodeFinite 3 d, ?_, (admits_iff q cs d).mp ha,
      (Uniform.hasHom_iff 3 g d).mp hh⟩
    apply (FiniteGraph.mem_bounded _).mpr
    simpa only [Fintype.card_fin, Uniform.decodeFinite] using Uniform.mem_boundedCodes_size hd
  · rintro ⟨D, hD, ha, f, hf⟩
    refine ⟨Uniform.encodeFinite D, Uniform.encode_mem_boundedCodes D ?_,
      (admits_iff q cs _).mpr ?_, (Uniform.hasHom_iff 3 g _).mpr ?_⟩
    · simpa only [Fintype.card_fin] using (FiniteGraph.mem_bounded D).mp hD
    · simpa only [Uniform.encodeFinite, Uniform.decode_encode] using ha
    · exact ⟨f, by simpa only [Uniform.encodeFinite, Uniform.decode_encode] using hf⟩

theorem canonical_primrec {A : Type*} [Primcodable A]
    {q : A → ℕ} {cs : A → List Code} {g : A → Code}
    (hq : Primrec q) (hcs : Primrec cs) (hg : Primrec g) :
    PrimrecPred (fun a => Canonical (q a) (cs a) (g a)) :=
  Uniform.exists_mem_primrec
    (Uniform.boundedCodes_primrec.comp (Primrec.const 3) (Primrec.fst.comp hg))
    ((admits_primrec (hq.comp Primrec.fst) (hcs.comp Primrec.fst) Primrec.snd).and
      (Uniform.hasHom_primrec.comp (Primrec.pair (Primrec.const 3)
        (Primrec.pair (hg.comp Primrec.fst) Primrec.snd))))

def compilerAt (q : ℕ) (cs : List Code) (M : ℕ) : List Code :=
  (Uniform.boundedCodes 3 M).filter fun g => ¬ Canonical q cs g

theorem compilerAt_primrec :
    Primrec (fun p : ℕ × List Code × ℕ => compilerAt p.1 p.2.1 p.2.2) := by
  have hbad : PrimrecRel (fun p : ℕ × List Code => fun g => ¬ Canonical p.1 p.2 g) :=
    (canonical_primrec (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst) Primrec.snd).not
  exact (filter_primrec hbad).comp
    (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd))
    (Uniform.boundedCodes_primrec.comp (Primrec.const 3) (Primrec.snd.comp Primrec.snd))

theorem compilerAt_decode (q : ℕ) (cs : List Code) (M : ℕ) :
    Uniform.decodeFamily 3 (compilerAt q cs M) = RootedCanonicalFamily.family (family q cs) M := by
  ext D
  rw [Uniform.mem_decodeFamily, RootedCanonicalFamily.mem_family]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨hbound, hbad⟩ := List.mem_filter.mp hg
    exact ⟨Uniform.mem_boundedCodes_size hbound,
      fun hh => of_decide_eq_true hbad ((canonical_iff q cs g).mpr hh)⟩
  · rintro ⟨hbound, hbad⟩
    refine ⟨Uniform.encodeFinite D, List.mem_filter.mpr
      ⟨Uniform.encode_mem_boundedCodes D hbound, ?_⟩, Uniform.decode_encodeFinite D⟩
    apply decide_eq_true
    intro hh
    apply hbad
    have hc := (canonical_iff q cs (Uniform.encodeFinite D)).mp hh
    simpa only [Uniform.encodeFinite, Uniform.decode_encode] using hc

def sourceBound (q : ℕ) (cs : List Code) : ℕ :=
  FiniteApproximation.listMax (cs.map fun c => q + c.1)

theorem sourceBound_correct (q : ℕ) (cs : List Code) :
    sourceBound q cs = OrdinaryRootElimination.sourceBound (family q cs) := by
  apply Nat.le_antisymm
  · apply (FiniteApproximation.listMax_le_iff _ _).mpr
    intro n hn
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
    have h := Finset.le_sup (f := RootedGraphPatterns.order)
      ((mem_family q cs _).mpr ⟨c, hc, rfl⟩)
    simpa only [RootedGraphPatterns.order, packed, Fintype.card_fin,
      OrdinaryRootElimination.sourceBound] using h
  · apply Finset.sup_le
    intro A hA
    obtain ⟨c, hc, rfl⟩ := (mem_family q cs A).mp hA
    exact FiniteApproximation.le_listMax (List.mem_map.mpr ⟨c, hc, by
      simp [RootedGraphPatterns.order, packed]⟩)

theorem sourceBound_primrec : Primrec₂ sourceBound :=
  FiniteApproximation.listMax_primrec.comp
    (Primrec.list_map Primrec.snd
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).to₂)

def geometricSum (a n : ℕ) : ℕ := ((List.range n).map fun j => a ^ j).sum

theorem geometricSum_eq (a n : ℕ) :
    geometricSum a n = ∑ j ∈ Finset.range n, a ^ j := by
  induction n with
  | zero => simp [geometricSum]
  | succ n ih =>
      simpa [geometricSum, List.range_succ, Finset.sum_range_succ] using congrArg (· + a ^ n) ih

theorem geometricSum_primrec : Primrec₂ geometricSum := by
  have hsum : Primrec (List.sum (α := ℕ)) :=
    (Primrec.list_foldr Primrec.id (Primrec.const 0)
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
        (fun xs => by induction xs <;> simp_all)
  exact hsum.comp (Primrec.list_map (Primrec.list_range.comp Primrec.snd)
    (FiniteApproximation.power_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)

def obstructionBound (q : ℕ) (cs : List Code) : ℕ :=
  sourceBound q cs * geometricSum (q * sourceBound q cs) (q + 1)

theorem obstructionBound_correct (q : ℕ) (cs : List Code) :
    obstructionBound q cs = OrdinaryRootElimination.witnessBound q
      (OrdinaryRootElimination.sourceBound (family q cs)) := by
  rw [obstructionBound, sourceBound_correct, geometricSum_eq, OrdinaryRootElimination.witnessBound]

theorem obstructionBound_primrec : Primrec₂ obstructionBound :=
  Primrec.nat_mul.comp sourceBound_primrec
    (geometricSum_primrec.comp (Primrec.nat_mul.comp Primrec.fst sourceBound_primrec)
      (Primrec.succ.comp Primrec.fst))

def cutoff (q : ℕ) (cs : List Code) : ℕ :=
  obstructionBound q cs + (obstructionBound q cs).choose 2

theorem cutoff_correct (q : ℕ) (cs : List Code) :
    cutoff q cs = RootedCanonicalFamily.cutoff (family q cs) := by
  simp only [cutoff, obstructionBound_correct, RootedCanonicalFamily.cutoff,
    RootedCanonicalFamily.extensionOrder, Fintype.card_fin]

theorem cutoff_primrec : Primrec₂ cutoff :=
  Primrec.nat_add.comp obstructionBound_primrec
    ((Uniform.choose_fixed_primrec 2).comp obstructionBound_primrec)

def compiler (q : ℕ) (cs : List Code) : List Code := compilerAt q cs (cutoff q cs)

/-- A genuine primitive-recursive algorithm, jointly in the root count and
the entire finite rooted forbidden graph list. -/
theorem compiler_primrec : Primrec₂ compiler :=
  compilerAt_primrec.comp (Primrec.pair Primrec.fst (Primrec.pair Primrec.snd cutoff_primrec))

/-- Exact identity with the existing V5 ordinary root-elimination backend. -/
theorem compiler_decode (q : ℕ) (cs : List Code) :
    Uniform.decodeFamily 3 (compiler q cs) =
      RootedCanonicalFamily.family (family q cs) (RootedCanonicalFamily.cutoff (family q cs)) := by
  rw [compiler, compilerAt_decode, cutoff_correct]

end TuranUniversality.Effective.RootedPatternCodes
