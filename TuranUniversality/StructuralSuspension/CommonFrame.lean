module

public import TuranUniversality.StructuralSuspension.Partition
public import TuranUniversality.StructuralSuspension.FrameRigidity
public import TuranUniversality.StructuralSuspension.AsymptoticSampling

@[expose] public section

/-! # One common frame with all prescribed root replacements

The sampler returns one map for all prescribed vertices. Root rigidity
identifies the root position that each prescribed vertex may replace.
Replacing that coordinate leaves the actual partition collapse unchanged,
so every new edge belongs to the completion. Avoidance of missing edges
then places all replacement frames in the original graph.
-/

open scoped BigOperators
open Filter Topology

namespace TuranUniversality.StructuralSuspension

abbrev FrameVertex (s : ℕ) := Fin s ⊕ Fin 4

def frame (s : ℕ) : RGraph (FrameVertex s) (s + 3) :=
  (RGraph.clique (Fin 4) 3).suspension s

namespace Partition

variable {V : Type*} [DecidableEq V] [Fintype V] {s : ℕ}

/-- The same embedded frame works for every prescribed root vertex.
The avoided set is independent of the set of replacement vertices. -/
def IsCommonFrame (G : RGraph V (s + 3)) (θ : V → Role s)
    (S Y : Finset V) (f : FrameVertex s → V) : Prop :=
  (frame s).IsEmbedding G f ∧ (∀ a, f a ∉ Y) ∧
    ∃ σ : Equiv.Perm (Fin s),
      (∀ i, θ (f (.inl i)) = .inl (σ i)) ∧
      (∀ v, θ (f (.inr v)) = .inr ()) ∧
      ∀ y ∈ S, ∀ i : Fin s, θ y = .inl i →
        (frame s).IsEmbedding G (Function.update f (.inl (σ.symm i)) y)

theorem commonFrame_of_avoiding_pinned_difference
    (G : RGraph V (s + 3)) (θ : V → Role s)
    (hG : G.IsHom ((projected G θ).suspension s) (collapse θ))
    (S Y : Finset V) (f : FrameVertex s → V)
    (hf : (frame s).IsHom G f) (hav : ∀ a, f a ∉ Y)
    (hpin : ∀ y ∈ S, ∀ a : FrameVertex s, ∀ e ∈ (frame s).edges, a ∈ e →
      e.image (Function.update f a y) ∉ ((completion G θ).edgeDifference G).edges) :
    IsCommonFrame G θ S Y f := by
  have hcollapse := hG.comp hf
  obtain ⟨σ, g, hroot, hdata, _⟩ :=
    RGraph.clique_four_suspension_hom_rigid hcollapse
  refine ⟨⟨RGraph.clique_four_suspension_hom_injective hf, hf⟩, hav, σ, ?_, ?_, ?_⟩
  · intro i
    exact (collapse_eq_inl θ (f (.inl i)) (σ i)).mp (hroot i)
  · intro v
    exact ((collapse_eq_inr θ (f (.inr v)) (g v)).mp (hdata v)).1
  · intro y hy i hθ
    have hc : collapse θ y = collapse θ (f (.inl (σ.symm i))) := by
      have hry := hroot (σ.symm i)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at hry
      exact ((collapse_eq_inl θ y i).mpr hθ).trans hry.symm
    have heq : collapse θ ∘ Function.update f (.inl (σ.symm i)) y =
        collapse θ ∘ f := by
      funext a
      by_cases ha : a = .inl (σ.symm i)
      · subst a
        simpa only [Function.comp_apply, Function.update_self] using hc
      · simp only [Function.comp_apply, Function.update_of_ne ha]
    have hH : (frame s).IsHom (completion G θ)
        (Function.update f (.inl (σ.symm i)) y) := by
      apply ((frame s).isHom_inverseImage_iff ((projected G θ).suspension s)
        (collapse θ) _).mpr
      rw [heq]
      exact hcollapse
    have hrep := hf.update_of_avoiding_difference (.inl (σ.symm i)) y hH
      (hpin y hy (.inl (σ.symm i)))
    exact ⟨RGraph.clique_four_suspension_hom_injective hrep, hrep⟩

/-- A concrete finite budget suffices for a common embedded frame in the
original graph, with every role-compatible replacement also embedded. -/
theorem exists_commonFrame
    (G : RGraph V (s + 3)) (θ : V → Role s)
    (hG : G.IsHom ((projected G θ).suspension s) (collapse θ))
    (S Y : Finset V) (x : V → ℝ) (hx : ProbabilityWeights x) (ε : ℝ)
    (hlink : ∀ y ∈ S, ((completion G θ).edgeDifference G).linkPolynomial x y ≤ ε)
    (hbudget : (Fintype.card (FrameVertex s) : ℝ) * (∑ v ∈ Y, x v) +
      (S.card : ℝ) * Fintype.card (FrameVertex s) * (frame s).edges.card *
        (s + 3 - 1).factorial * ε < (frame s).weightedHomDensity G x) :
    ∃ f : FrameVertex s → V, IsCommonFrame G θ S Y f := by
  obtain ⟨f, hf, hav, hpin⟩ :=
    (frame s).exists_hom_avoiding_pinned_difference_and_vertices
      G (completion G θ) S Y x hx ε hlink hbudget
  exact ⟨f, commonFrame_of_avoiding_pinned_difference G θ hG S Y f hf hav hpin⟩

end Partition

namespace Partition

variable {V : ℕ → Type*} [∀ n, DecidableEq (V n)] [∀ n, Fintype (V n)] {s : ℕ}

/-- The finite common-frame construction for varying finite carriers. -/
theorem eventually_commonFrame
    (G : ∀ n, RGraph (V n) (s + 3)) (θ : ∀ n, V n → Role s)
    (hG : ∀ n, (G n).IsHom ((projected (G n) (θ n)).suspension s) (collapse (θ n)))
    (S Y : ∀ n, Finset (V n)) (x : ∀ n, V n → ℝ)
    (hx : ∀ᶠ n in atTop, ProbabilityWeights (x n))
    (B : ℕ) (hS : ∀ n, (S n).card ≤ B)
    {c : ℝ} (hc : 0 < c)
    (hframe : ∀ᶠ n in atTop, c ≤ (frame s).weightedHomDensity (G n) (x n))
    (hmass : Tendsto (fun n => ∑ v ∈ Y n, x n v) atTop (𝓝 0))
    (hlink : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y ∈ S n,
      ((completion (G n) (θ n)).edgeDifference (G n)).linkPolynomial (x n) y ≤ ε) :
    ∀ᶠ n in atTop, ∃ f : FrameVertex s → V n, IsCommonFrame (G n) (θ n) (S n) (Y n) f := by
  have h := eventually_hom_avoiding_pinned_difference_and_vertices
    (frame s) G (fun n => completion (G n) (θ n)) S Y x hx B hS hc hframe hmass hlink
  filter_upwards [h] with n hn
  obtain ⟨f, hf, hav, hpin⟩ := hn
  exact ⟨f, commonFrame_of_avoiding_pinned_difference
    (G n) (θ n) (hG n) (S n) (Y n) f hf hav hpin⟩

/-- A global completion bound and near-optimal minimum links imply all
replacement conditions, once the frame density is uniformly positive. -/
theorem eventually_commonFrame_of_completion_bound
    (G : ∀ n, RGraph (V n) (s + 3)) (θ : ∀ n, V n → Role s)
    (hG : ∀ n, (G n).IsHom ((projected (G n) (θ n)).suspension s) (collapse (θ n)))
    (S Y : ∀ n, Finset (V n)) (x : ∀ n, V n → ℝ)
    (hx : ∀ n, ProbabilityWeights (x n))
    (B : ℕ) (hS : ∀ n, (S n).card ≤ B)
    {Λ c : ℝ} (hc : 0 < c)
    (hbound : ∀ n z, ProbabilityWeights z → (completion (G n) (θ n)).edgePolynomial z ≤ Λ)
    (hlim : Tendsto (fun n => (G n).edgePolynomial (x n)) atTop (𝓝 Λ))
    (hlower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ v,
      (s + 3 : ℝ) * Λ - ε ≤ (G n).linkPolynomial (x n) v)
    (hframe : ∀ᶠ n in atTop, c ≤ (frame s).weightedHomDensity (G n) (x n))
    (hmass : Tendsto (fun n => ∑ v ∈ Y n, x n v) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∃ f : FrameVertex s → V n, IsCommonFrame (G n) (θ n) (S n) (Y n) f := by
  have h := eventually_hom_avoiding_pinned_difference_of_completion
    (frame s) G (fun n => completion (G n) (θ n))
    (fun n => subset_completion (G n) (θ n) (hG n)) S Y x hx B hS hc
    hbound hlim (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hlower) hframe hmass
  filter_upwards [h] with n hn
  obtain ⟨f, hf, hav, hpin⟩ := hn
  exact ⟨f, commonFrame_of_avoiding_pinned_difference
    (G n) (θ n) (hG n) (S n) (Y n) f hf hav hpin⟩

end Partition
end TuranUniversality.StructuralSuspension
