module

public import TuranUniversality.StructuralThree.ClockedNearExtremal
public import TuranUniversality.Structural.ExtremalProfileSequences

@[expose] public section

/-! # Ordinary extremal profiles of the actual clocked compiler

Every ordinary extremal limit in the halting branch is approximated by
actual canonical graphs, with all finite test coordinates retained. Thus
its extremal space is exactly the closure of genuine weighted canonical
graphs at the same edge density. This uses the proved finite extension
and edit theorem, with no ordinary-to-canonical transfer premise.
-/

noncomputable section

open Filter Topology

namespace TuranUniversality.StructuralThree.ClockedOrdinaryTransfer

open Density TuranUniversality.Computation ClockedFixedParameters RootedCanonicalClass
  RootedCanonicalPresentation Effective ClockedNearExtremal

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

def graphClass (p : Parameters) (β : BinaryWord) (G : FiniteGraph 3) : Prop :=
  Canonical (p.rootedFamily β) G.2

def extremal (p : Parameters) (β : BinaryWord) : Set (SetFamily.Profile 3) :=
  SetFamily.weightedExtremalProfiles (graphClass p β)
    (familyTuranDensity (ClockedOrdinaryCompiler.family p β)/6)

theorem weightedProfile_mem {V : Type*} [DecidableEq V] [Fintype V]
    (p : Parameters) (β : BinaryWord) (G : RGraph V 3)
    (hG : Canonical (p.rootedFamily β) G) (x : V → ℝ) (hx : ProbabilityWeights x) :
    SetFamily.weightedProfile G x ∈ SetFamily.weightedClassProfiles (graphClass p β) := by
  let e := (Fintype.equivFin V).symm
  refine ⟨FiniteGraph.ofRGraph G,x ∘ e,
    hG.of_hom (FiniteGraph.ofRGraph_embedding G).2,probabilityWeights_equiv e x hx,?_⟩
  funext A
  exact (A.2.weightedHomDensity_pullback_equiv G e x).symm

theorem canonical_subset_ordinary (p : Parameters) (β : BinaryWord) :
    extremal p β ⊆ SetFamily.extremalProfiles (ClockedOrdinaryCompiler.family p β) := by
  rintro W ⟨hW,he⟩
  refine ⟨?_,?_⟩
  · rw [← SetFamily.closure_homFreeProfiles]
    apply closure_mono (fun U hU => ?_) hW
    obtain ⟨G,x,hG,hx,rfl⟩ := hU
    exact ⟨G,x,ClockedOrdinaryCompiler.canonical_homFree p β G.2 hG,hx,rfl⟩
  · change W (SetFamily.edgeTest 3) = (Nat.factorial 3 : ℝ) *
      (familyTuranDensity (ClockedOrdinaryCompiler.family p β)/6) at he
    change W (SetFamily.edgeTest 3) = familyTuranDensity (ClockedOrdinaryCompiler.family p β)
    norm_num [Nat.factorial] at he
    linarith

theorem ordinary_subset_canonical_of_halts
    (p : Parameters) (β : BinaryWord) (hβ : WordHalts β) :
    SetFamily.extremalProfiles (ClockedOrdinaryCompiler.family p β) ⊆ extremal p β := by
  classical
  intro W hW
  obtain ⟨G,hpos,hfree,hsize,hprof,hedge⟩ :=
    SetFamily.exists_extremal_homFree_sequence (ClockedOrdinaryCompiler.family p β) W hW
  have hval : Tendsto (fun n => ((G n).2.edges.card : ℝ)/
      (Fintype.card (Fin (G n).1) : ℝ)^3) atTop
      (𝓝 (familyTuranDensity (ClockedOrdinaryCompiler.family p β)/6)) := by
    have h := hedge.div_const 6
    convert h using 1
    funext n
    rw [RGraph.oneEdge_homDensity]
    norm_num [Nat.factorial]
    ring
  obtain ⟨H,_,_,_,hcoords,hcan⟩ := compiled_edit_approximation_of_halts p β hβ
    (fun n => (G n).2) (fun n => familyHomFree_free _ _ (hfree n))
    (by simpa only [Fintype.card_fin] using hpos) atTop
    (by simpa only [Fintype.card_fin] using hsize) hval
  have hHprof : Tendsto (fun n => SetFamily.weightedProfile (H n)
      (fun _ => (Fintype.card (Fin (G n).1) : ℝ)⁻¹)) atTop (𝓝 W) := by
    apply tendsto_pi_nhds.mpr
    intro A
    have h := ((tendsto_pi_nhds.mp hprof) A).sub (hcoords A)
    simpa only [SetFamily.profile,SetFamily.weightedProfile,
      RGraph.weightedHomDensity_uniform,sub_sub_cancel,sub_zero] using h
  refine ⟨?_,?_⟩
  · apply isClosed_closure.mem_of_tendsto hHprof
    filter_upwards [hcan] with n hn
    apply subset_closure
    let : Nonempty (Fin (G n).1) := ⟨⟨0,hpos n⟩⟩
    exact weightedProfile_mem p β (H n) hn _ probabilityWeights_uniform
  · change W (SetFamily.edgeTest 3) = (Nat.factorial 3 : ℝ) *
      (familyTuranDensity (ClockedOrdinaryCompiler.family p β)/6)
    rw [show W (SetFamily.edgeTest 3) =
      familyTuranDensity (ClockedOrdinaryCompiler.family p β) from hW.2]
    norm_num [Nat.factorial]
    ring

/-- The actual primitive-recursive output has precisely the canonical
weighted extremal space. The only branch hypothesis is literal halting. -/
theorem extremal_eq_canonical_of_halts (p : Parameters) (β : BinaryWord)
    (hβ : WordHalts β) :
    SetFamily.extremalProfiles (ClockedOrdinaryCompiler.family p β) = extremal p β :=
  Set.Subset.antisymm (ordinary_subset_canonical_of_halts p β hβ)
    (canonical_subset_ordinary p β)

/-- An ordinary extremal point has a sequence of actual finite canonical
hosts with probability weights, converging in every finite coordinate and
in its true edge polynomial. -/
theorem exists_canonical_sequence_of_halts (p : Parameters) (β : BinaryWord)
    (hβ : WordHalts β) (W : SetFamily.Profile 3)
    (hW : W ∈ SetFamily.extremalProfiles (ClockedOrdinaryCompiler.family p β)) :
    ∃ (G : ℕ → FiniteGraph 3) (x : ∀ n, Fin (G n).1 → ℝ),
      (∀ n, Canonical (p.rootedFamily β) (G n).2) ∧
      (∀ n, ProbabilityWeights (x n)) ∧
      Tendsto (fun n => (G n).2.edgePolynomial (x n)) atTop
        (𝓝 (familyTuranDensity (ClockedOrdinaryCompiler.family p β)/6)) ∧
      Tendsto (fun n => SetFamily.weightedProfile (G n).2 (x n)) atTop (𝓝 W) := by
  have hw := ordinary_subset_canonical_of_halts p β hβ hW
  obtain ⟨G,x,hG,hx,hprof⟩ := SetFamily.exists_weighted_sequence _ W hw.1
  refine ⟨G,x,hG,hx,?_,hprof⟩
  have he := ((tendsto_pi_nhds.mp hprof) (SetFamily.edgeTest 3)).div_const 6
  rw [hW.2] at he
  simpa only [SetFamily.weightedProfile,SetFamily.edgeTest,RGraph.weightedHomDensity_oneEdge,
    show (Nat.factorial 3 : ℝ) = 6 by norm_num,
    mul_div_cancel_left₀ _ (by norm_num : (6:ℝ) ≠ 0)] using he

end TuranUniversality.StructuralThree.ClockedOrdinaryTransfer
