module

public import TuranUniversality.StructuralThree.ClockedCanonicalFrames
public import TuranUniversality.StructuralThree.ClockedInducedRoleFrames
public import TuranUniversality.Stability.OneVertexDegree
public import TuranUniversality.Stability.MinimumDegreeConvergence
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! # Genuine one-vertex extension for the clocked ordinary family

Failure of every finite sampling threshold would give a sequence of
actual counterexamples, contradicted by the proved common-frame theorem.
Deleting one vertex loses only a controlled number of link edges. The
finite role obstruction then extends the old canonical presentation.
-/

noncomputable section

open Filter Topology

namespace TuranUniversality.StructuralThree.ClockedVertexExtension

open Density Stability TuranUniversality.Computation ClockedFixedParameters ClockedCompletedUpper
  RootedCanonicalClass RootedCanonicalPresentation

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

universe u

def freeClass (p : Parameters) (β : BinaryWord) : GraphClass.{u} 3 :=
  fun G => familyFree (ClockedWordHalting.family p.padding p.scalar β) G

def canonicalClass (p : Parameters) (β : BinaryWord) : GraphClass.{u} 3 :=
  fun G => Canonical (p.rootedFamily β) G

def UniformRoleFrames (p : Parameters) (β : BinaryWord) (K : ℕ) (d : ℝ) (N : ℕ) : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V]
    (G : RGraph V 3) (θ : V → Option p.Roots),
    Presents (p.rootedFamily β) G θ → N ≤ Fintype.card V → MinimumDegree G d →
      ∀ S : Finset V, S.card ≤ K → p.HasRoleFrame G θ S

variable (p : Parameters) (β : BinaryWord) (F : ℝ) (hF : p.scalar.macroMaximum < F)
  (hbound : DecoratedUpperBound.{u} p β F)

include hF hbound in
theorem uniform_roleFrames (K : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, UniformRoleFrames.{u} p β K (3*F-ε) N := by
  classical
  by_contra h
  simp only [UniformRoleFrames] at h
  push Not at h
  have hcounter (n : ℕ) := h (((n:ℝ)+1)⁻¹) (by positivity) (n+1)
  choose X decX finX G θ hθ hsize hmin S hS hbad using hcounter
  let : ∀ n, DecidableEq (X n) := decX
  let : ∀ n, Fintype (X n) := finX
  have hn n : 0 < Fintype.card (X n) := by have hh := hsize n; omega
  let x n (_ : X n) : ℝ := (Fintype.card (X n):ℝ)⁻¹
  have hx n : ProbabilityWeights (x n) := by
    have hn' : (0:ℝ) < Fintype.card (X n) := by exact_mod_cast hn n
    exact ⟨fun _ => inv_nonneg.mpr hn'.le,by simp [x,ne_of_gt hn']⟩
  have hupper n : (G n).edgePolynomial (x n) ≤ F :=
    ClockedCanonicalFrames.score_le p β F hF hbound (G n) (θ n) (hθ n) (x n) (hx n)
  have heps : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hpoly := polynomial_tendsto_of_minimumDegree G (by decide : 1 ≤ 3) hn hupper atTop
    (fun n => ((n:ℝ)+1)⁻¹) heps hmin
  have hlower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ v,
      3*F-ε ≤ (G n).linkPolynomial (x n) v := by
    intro ε hε
    have he := (tendsto_order.mp heps).2 ε hε
    filter_upwards [he] with n hnε v
    exact (sub_le_sub_left hnε.le _).trans ((hmin n).uniform_link_lower (hn n) v)
  have hframes := ClockedCanonicalFrames.eventually_roleFrames p β F hF hbound
    G θ hθ x hx hpoly hlower K
  obtain ⟨n,hnf⟩ := hframes.exists
  exact hbad n (hnf (S n) (hS n))

include hF hbound in
/-- The conclusion concerns every sufficiently large ordinary free graph
of high minimum degree, and its actual one-vertex deletion. -/
theorem vertex_extendable :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ N : ℕ,
      VertexExtendable (freeClass.{u} p β) (canonicalClass p β) (3*F-ζ) N := by
  classical
  obtain ⟨ε,hε,Nf,hframes⟩ := uniform_roleFrames p β F hF hbound (p.roleWitnessSize β)
  have hd : 0 < 3*F := by
    have h := p.theta_gt_three_quarters
    unfold Parameters.theta at h
    linarith
  let δ : ℝ := min ε (3*F/2)
  have hδ : 0 < δ := lt_min hε (half_pos hd)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδd : δ ≤ 3*F/2 := min_le_right _ _
  obtain ⟨k,hk⟩ := exists_nat_gt (2/δ)
  let N := max (Nf+1) (k+2)
  refine ⟨δ/2,half_pos hδ,N,?_⟩
  intro V _ _ G hG hN hmin v hcan
  have hNf : Nf ≤ Fintype.card ↥(Finset.univ.erase v : Finset V) := by
    have h := (le_max_left _ _).trans hN
    simp only [Fintype.card_coe,Finset.card_erase_of_mem (Finset.mem_univ v),Finset.card_univ]
    omega
  have hscale : 1 ≤ (δ/2)*Fintype.card V := by
    have hkN : k ≤ Fintype.card V := by
      have h := (le_max_right _ _).trans hN
      omega
    have hkNR : (k:ℝ) ≤ Fintype.card V := by exact_mod_cast hkN
    have hkδ := (div_lt_iff₀ hδ).mp hk
    have hmul := mul_le_mul_of_nonneg_right hkNR hδ.le
    nlinarith
  have hminOld : MinimumDegree (G.induced (Finset.univ.erase v)) (3*F-δ) := by
    have h := hmin.induced_erase (by decide : 2 ≤ 3)
      (by linarith : 0 ≤ 3*F-δ/2-δ/2) hscale v
    convert h using 1
    ring
  obtain ⟨σ,hσ⟩ := (canonical_iff_presents (p.rootedFamily β) _).mp hcan
  apply p.canonical_of_induced_roleFrames β G v σ hG
  exact hframes _ σ hσ hNf (hminOld.mono (by linarith))

end TuranUniversality.StructuralThree.ClockedVertexExtension
