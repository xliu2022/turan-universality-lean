module

public import TuranUniversality.StructuralSuspension.NearOptimalFrames

@[expose] public section

/-! # Uniform common frames with no initial nonemptiness assumption

Growing finite orders are eventually positive. Apply the already proved
minimum-degree replacement theorem after that finite initial segment,
then transport its eventual conclusion back along the shift `n ↦ n + N`.
No density argument is repeated and no graph or presentation is changed.
-/

open Filter Topology

namespace TuranUniversality.StructuralSuspension.Partition

variable {V : ℕ → Type*} [∀ n, DecidableEq (V n)] [∀ n, Fintype (V n)] {s : ℕ}

/-- The manuscript's uniform replacement lemma for growing finite hosts.
Initial empty hosts are allowed. Every common and prescribed replacement
frame is an ordinary embedding in the original host. -/
theorem eventually_commonFrame_of_minimum_degree_growing
    (F : Finset (FiniteGraph 3)) (G : ∀ n, RGraph (V n) (s + 3))
    (θ : ∀ n, V n → Role s) (hG : ∀ n, Presents F (G n) (θ n))
    {μ₀ : ℝ} (hμ₀ : (3 : ℝ) / 4 < μ₀) (hμ : μ₀ ≤ familyTuranDensity F)
    (hsize : Tendsto (fun n => Fintype.card (V n)) atTop atTop)
    (hdegree : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ v,
      ((s + 3 : ℝ) * (MassConvergence.cap s * (familyTuranDensity F / 6)) - ε) *
        (Fintype.card (V n) : ℝ) ^ (s + 3 - 1) ≤ ((G n).degree v : ℝ))
    (S Y : ∀ n, Finset (V n)) (B K : ℕ)
    (hS : ∀ n, (S n).card ≤ B) (hY : ∀ n, (Y n).card ≤ K) :
    ∀ᶠ n in atTop, ∃ f : FrameVertex s → V n,
      IsCommonFrame (G n) (θ n) (S n) (Y n) f := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hsize.eventually (eventually_ge_atTop 1))
  let : ∀ n, Nonempty (V (n + N)) := fun n => Fintype.card_pos_iff.mp (by
    have h := hN (n + N) (by omega)
    omega)
  have hshift : Tendsto (fun n : ℕ => n + N) atTop atTop := tendsto_add_atTop_nat N
  have htail := eventually_commonFrame_of_minimum_degree
    (V := fun n => V (n + N)) F (fun n => G (n + N)) (fun n => θ (n + N))
    (fun n => hG (n + N)) hμ₀ hμ (hsize.comp hshift)
    (fun ε hε => hshift.eventually (hdegree ε hε))
    (fun n => S (n + N)) (fun n => Y (n + N)) B K
    (fun n => hS (n + N)) (fun n => hY (n + N))
  change (∀ᶠ n in Filter.map (fun n : ℕ => n + N) atTop,
    ∃ f : FrameVertex s → V n, IsCommonFrame (G n) (θ n) (S n) (Y n) f) at htail
  simpa only [map_add_atTop_eq_nat] using htail

end TuranUniversality.StructuralSuspension.Partition
