module

public import TuranUniversality.Effective.FiniteApproximation
public import TuranUniversality.Effective.UniformSuspension
public import TuranUniversality.Effective.UniformChecksPrimrec
public import TuranUniversality.StructuralSuspension.Parameters
public import TuranUniversality.StructuralSuspension.AdmissibleCanonical

@[expose] public section

/-! # A joint primitive-recursive compiler for the structural suspension

Both the number of suspension roots and the entire finite three-graph
input list vary.  The bounded search asks for an actual homomorphism to
the suspension of an input-free three-graph on the original vertex count.
Its equivalence with the literal canonical presentation follows from the
actual projected graph, retaining all vertices, including isolates.

The output is exactly `StructuralSuspension.outputFamily`, with its exact
order cutoff.  No density, correctness, or effectivity premise is used.
-/

namespace TuranUniversality.Effective.SuspensionFamilyCompiler

open TuranUniversality.Effective.Uniform FiniteApproximation

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8000
set_option maxHeartbeats 600000

def Canonical (s : ℕ) (fs : List Code) (g : Code) : Prop :=
  ∃ h ∈ Uniform.graphCodes 3 g.1,
    FamilyHomFreeCode 3 fs h ∧ HasHom (s+3) g (suspendCode s h)

instance (s : ℕ) (fs : List Code) (g : Code) : Decidable (Canonical s fs g) := by
  unfold Canonical
  infer_instance

theorem canonical_iff (s : ℕ) (fs : List Code)
    (hedges : ∀ A ∈ decodeFamily 3 fs, A.2.edges.Nonempty) (g : Code) :
    Canonical s fs g ↔ StructuralSuspension.Canonical (decodeFamily 3 fs) (decode (s+3) g) := by
  constructor
  · rintro ⟨h,_,hh,hmap⟩
    have hf := (familyHomFreeCode_correct 3 fs h).mp hh
    have hc := StructuralSuspension.Canonical.suspension (decodeFamily 3 fs) hedges
      (decode 3 h) hf s
    have ht := hc.pullback (finSumFinEquiv.symm : Fin (s+h.1) ≃ Fin s ⊕ Fin h.1).toEmbedding
    rw [← decode_suspendCode] at ht
    obtain ⟨f,hf⟩ := (hasHom_iff (s+3) g (suspendCode s h)).mp hmap
    exact ht.of_hom hf
  · rintro ⟨θ,hθ⟩
    let J := StructuralSuspension.Partition.projected (decode (s+3) g) θ
    refine ⟨encode J,Uniform.encode_mem_graphCodes (⟨g.1,J⟩ : FiniteGraph 3),?_,?_⟩
    · apply (familyHomFreeCode_correct 3 fs (encode J)).mpr
      simpa only [decode_encode] using hθ.free
    · apply (hasHom_iff (s+3) g (suspendCode s (encode J))).mpr
      have ht : (J.suspension s).IsHom (decode (s+3) (suspendCode s (encode J)))
          (finSumFinEquiv : Fin s ⊕ Fin g.1 ≃ Fin (s+g.1)) := by
        rw [decode_suspendCode,decode_encode]
        exact ((J.suspension s).pullback_equiv_inverse finSumFinEquiv.symm).2
      exact ⟨finSumFinEquiv ∘ StructuralSuspension.Partition.collapse θ,ht.comp hθ.hom⟩

theorem canonical_primrec {A : Type*} [Primcodable A]
    {s : A → ℕ} {fs : A → List Code} {g : A → Code}
    (hs : Primrec s) (hfs : Primrec fs) (hg : Primrec g) :
    PrimrecPred (fun a => Canonical (s a) (fs a) (g a)) :=
  exists_mem_primrec
    (Uniform.graphCodes_primrec.comp (Primrec.const 3) (Primrec.fst.comp hg))
    ((familyHomFreeCode_primrec.comp
      (Primrec.pair (Primrec.const 3) (hfs.comp Primrec.fst)) Primrec.snd).and
      (hasHom_primrec.comp
        (Primrec.pair (Primrec.nat_add.comp (hs.comp Primrec.fst) (Primrec.const 3))
          (Primrec.pair (hg.comp Primrec.fst)
            (suspendCode_primrec.comp (hs.comp Primrec.fst) Primrec.snd)))))

def compilerAt (s : ℕ) (fs : List Code) (M : ℕ) : List Code :=
  (boundedCodes (s+3) M).filter (fun g => ¬ Canonical s fs g)

theorem compilerAt_primrec :
    Primrec (fun p : ℕ × List Code × ℕ => compilerAt p.1 p.2.1 p.2.2) := by
  have hbad : PrimrecRel (fun p : ℕ × List Code => fun g => ¬ Canonical p.1 p.2 g) :=
    (canonical_primrec (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst) Primrec.snd).not
  exact (filter_primrec hbad).comp
    (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd))
    (boundedCodes_primrec.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 3))
      (Primrec.snd.comp Primrec.snd))

theorem compilerAt_decode (s : ℕ) (fs : List Code)
    (hedges : ∀ A ∈ decodeFamily 3 fs, A.2.edges.Nonempty) (M : ℕ) :
    decodeFamily (s+3) (compilerAt s fs M) =
      StructuralSuspension.canonicalFamily (decodeFamily 3 fs) s M := by
  ext D
  rw [mem_decodeFamily,StructuralSuspension.mem_canonicalFamily]
  constructor
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨hbound,hbad⟩ := List.mem_filter.mp hg
    exact ⟨mem_boundedCodes_size hbound,
      fun hh => of_decide_eq_true hbad ((canonical_iff s fs hedges g).mpr hh)⟩
  · rintro ⟨hbound,hbad⟩
    refine ⟨encodeFinite D,List.mem_filter.mpr ⟨encode_mem_boundedCodes D hbound,?_⟩,
      decode_encodeFinite D⟩
    apply decide_eq_true
    intro hh
    apply hbad
    have hc := (canonical_iff s fs hedges (encodeFinite D)).mp hh
    simpa only [encodeFinite,decode_encode] using hc

def maxOrder (fs : List Code) : ℕ := listMax (fs.map Prod.fst)

def maxEdges (fs : List Code) : ℕ := listMax (fs.map (edgeCount 3))

theorem maxOrder_correct (fs : List Code) :
    maxOrder fs = (decodeFamily 3 fs).sup (fun F => F.1) := by
  apply Nat.le_antisymm
  · apply (listMax_le_iff _ _).mpr
    intro n hn
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hn
    exact Finset.le_sup (f := fun F : FiniteGraph 3 => F.1)
      ((mem_decodeFamily 3 fs _).mpr ⟨g,hg,rfl⟩)
  · apply Finset.sup_le
    intro F hF
    obtain ⟨g,hg,rfl⟩ := (mem_decodeFamily 3 fs F).mp hF
    exact le_listMax (List.mem_map.mpr ⟨g,hg,rfl⟩)

theorem maxEdges_correct (fs : List Code) :
    maxEdges fs = (decodeFamily 3 fs).sup (fun F => F.2.edges.card) := by
  apply Nat.le_antisymm
  · apply (listMax_le_iff _ _).mpr
    intro n hn
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hn
    rw [edgeCount_eq_card]
    exact Finset.le_sup (f := fun F : FiniteGraph 3 => F.2.edges.card)
      ((mem_decodeFamily 3 fs _).mpr ⟨g,hg,rfl⟩)
  · apply Finset.sup_le
    intro F hF
    obtain ⟨g,hg,rfl⟩ := (mem_decodeFamily 3 fs F).mp hF
    change (decode 3 g).edges.card ≤ _
    rw [← edgeCount_eq_card]
    exact le_listMax (List.mem_map.mpr ⟨g,hg,rfl⟩)

theorem maxOrder_primrec : Primrec maxOrder :=
  listMax_primrec.comp (Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd).to₂)

theorem maxEdges_primrec : Primrec maxEdges :=
  listMax_primrec.comp (Primrec.list_map Primrec.id
    (edgeCount_primrec.comp (Primrec.const 3) Primrec.snd).to₂)

def cutoff (s : ℕ) (fs : List Code) : ℕ :=
  max (StructuralSuspension.extensionCutoff s (max 1 (maxEdges fs)))
    (Uniformity.extensionBound (s+3)
      ((s+3) + (s+3).choose 3 * max (s+3) (maxOrder fs)))

theorem cutoff_correct (s : ℕ) (fs : List Code) :
    cutoff s fs = StructuralSuspension.outputCutoff (decodeFamily 3 fs) s := by
  simp only [cutoff,StructuralSuspension.outputCutoff,
    StructuralSuspension.Partition.failureEdgeBound,StructuralSuspension.familyObstructionBound,
    maxOrder_correct,maxEdges_correct]

theorem extensionCutoff_primrec : Primrec₂ StructuralSuspension.extensionCutoff :=
  Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 3))
        (Primrec.nat_mul.comp
          (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst)
            (Primrec.nat_add.comp Primrec.fst (Primrec.const 3))) Primrec.snd)) Primrec.fst)
    (Primrec.const 5)

theorem cutoff_primrec : Primrec₂ cutoff :=
  Primrec.nat_max.comp
    (extensionCutoff_primrec.comp Primrec.fst
      (Primrec.nat_max.comp (Primrec.const 1) (maxEdges_primrec.comp Primrec.snd)))
    (extensionBound_primrec.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 3))
      (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 3))
        (Primrec.nat_mul.comp
          ((choose_fixed_primrec 3).comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 3)))
          (Primrec.nat_max.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 3))
            (maxOrder_primrec.comp Primrec.snd)))))

def compiler (s : ℕ) (fs : List Code) : List Code := compilerAt s fs (cutoff s fs)

/-- The rank and the entire finite forbidden table vary jointly. -/
theorem compiler_primrec : Primrec₂ compiler :=
  compilerAt_primrec.comp (Primrec.pair Primrec.fst (Primrec.pair Primrec.snd cutoff_primrec))

theorem compiler_computable : Computable₂ compiler := compiler_primrec.to_comp

/-- Exact decoding of the literal semantic suspension family. -/
theorem compiler_decode (s : ℕ) (fs : List Code)
    (hedges : ∀ A ∈ decodeFamily 3 fs, A.2.edges.Nonempty) :
    decodeFamily (s+3) (compiler s fs) =
      StructuralSuspension.outputFamily (decodeFamily 3 fs) s := by
  rw [compiler,compilerAt_decode s fs hedges,cutoff_correct]
  rfl

end TuranUniversality.Effective.SuspensionFamilyCompiler
