module

public import TuranUniversality.StructuralThree.EffectiveEnergy
public import TuranUniversality.StructuralThree.PhasePathEnergy

@[expose] public section

/-! # Quantitative forward propagation in the actual effective network

Directions are retained when a walk is simplified: unit edges can be
traversed both ways and doubling edges only forward. Distinct edge identifiers
are charged once along a simple path. Nonnegative mass, rather than an
assumed propagation estimate, then gives the cubic first-drop barrier.
-/

open scoped BigOperators

namespace TuranUniversality.StructuralThree.EffectiveEnergy

universe u v

variable {V : Type u} {E : Type v} [DecidableEq V] [DecidableEq E]

set_option backward.isDefEq.respectTransparency false

/-- A walk in the complete graph retains its actual directed network steps. -/
def Network.Follows (N : Network V E) {a b : V}
    (p : (⊤ : SimpleGraph V).Walk a b) : Prop :=
  ∀ d ∈ p.darts, N.Step d.fst d.snd

theorem Network.Follows.take {N : Network V E} {a b : V}
    {p : (⊤ : SimpleGraph V).Walk a b} (h : N.Follows p) (n : ℕ) :
    N.Follows (p.take n) := by
  intro d hd
  rw [SimpleGraph.Walk.darts_take] at hd
  exact h d (List.mem_of_mem_take hd)

theorem Network.Follows.bypass {N : Network V E} {a b : V}
    {p : (⊤ : SimpleGraph V).Walk a b} (h : N.Follows p) :
    N.Follows p.bypass :=
  fun d hd => h d (p.darts_bypass_subset_darts hd)

theorem Network.exists_following_path {N : Network V E} {a b : V}
    (h : N.Reachable a b) :
    ∃ p : (⊤ : SimpleGraph V).Walk a b, p.IsPath ∧ N.Follows p := by
  have hw : ∃ p : (⊤ : SimpleGraph V).Walk a b, N.Follows p := by
    induction h with
    | refl => exact ⟨.nil, by simp [Network.Follows]⟩
    | @tail b c hab hbc ih =>
      obtain ⟨p, hp⟩ := ih
      by_cases heq : b = c
      · subst c
        exact ⟨p, hp⟩
      · refine ⟨p.concat heq, ?_⟩
        intro d hd
        simp only [SimpleGraph.Walk.darts_concat, List.concat_eq_append,
          List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | rfl
        · exact hp d hd
        · exact hbc
  obtain ⟨p, hp⟩ := hw
  exact ⟨p.bypass, p.bypass_isPath, hp.bypass⟩

theorem Network.Follows.reachable {N : Network V E} {a b : V}
    {p : (⊤ : SimpleGraph V).Walk a b} (h : N.Follows p) : N.Reachable a b := by
  induction p with
  | nil => exact .refl
  | @cons a b c hadj p ih =>
    apply Relation.ReflTransGen.head
    · exact h ⟨(a, b), hadj⟩ (by simp)
    · exact ih (fun d hd => h d (by simp [hd]))

theorem Network.Follows.reachable_getVert {N : Network V E} {a b : V}
    {p : (⊤ : SimpleGraph V).Walk a b} (h : N.Follows p) (i : ℕ) :
    N.Reachable a (p.getVert i) :=
  (h.take i).reachable

theorem Network.Follows.get_step {N : Network V E} {a b : V}
    {p : (⊤ : SimpleGraph V).Walk a b} (h : N.Follows p)
    (i : Fin p.length) : N.Step (p.getVert i) (p.getVert (i + 1)) := by
  have hi : i.val < p.darts.length := by rw [p.length_darts]; exact i.isLt
  have hs := h p.darts[i.val] (List.getElem_mem hi)
  simpa only [SimpleGraph.Walk.darts_getElem_eq_getVert] using hs

/-- Choosing actual edge identifiers is proof-only; the effective network
itself remains the finite, explicitly supplied network. -/
theorem Network.Follows.exists_edges {N : Network V E} {a b : V}
    {p : (⊤ : SimpleGraph V).Walk a b} (h : N.Follows p) :
    ∃ f : Fin p.length → E,
      ∀ i, N.Traverses (f i) (p.getVert i) (p.getVert (i + 1)) := by
  classical
  choose f hf using h.get_step
  exact ⟨f, hf⟩

theorem Network.path_edge_ids_injective {N : Network V E} {a b : V}
    (p : (⊤ : SimpleGraph V).Walk a b) (hp : p.IsPath)
    (f : Fin p.length → E)
    (hf : ∀ i, N.Traverses (f i) (p.getVert i) (p.getVert (i + 1))) :
    Function.Injective f := by
  intro i j hij
  apply Fin.ext
  apply PhasePathEnergy.path_edge_injective p hp
    (Finset.mem_range.mpr i.isLt) (Finset.mem_range.mpr j.isLt)
  calc
    s(p.getVert i, p.getVert (i + 1)) = s(N.source (f i), N.target (f i)) :=
      (hf i).pair_eq
    _ = s(N.source (f j), N.target (f j)) := by rw [hij]
    _ = s(p.getVert j, p.getVert (j + 1)) := (hf j).pair_eq.symm

theorem Network.path_error_energy_le {N : Network V E} {a b : V}
    (p : (⊤ : SimpleGraph V).Walk a b) (hp : p.IsPath)
    (f : Fin p.length → E)
    (hf : ∀ i, N.Traverses (f i) (p.getVert i) (p.getVert (i + 1)))
    (x : V → ℝ) :
    (∑ i, (N.stepError x (f i) (p.getVert i) (p.getVert (i + 1))) ^ 2) ≤
      N.energy x := by
  classical
  have hinj := N.path_edge_ids_injective p hp f hf
  calc
    (∑ i, (N.stepError x (f i) (p.getVert i) (p.getVert (i + 1))) ^ 2) =
        ∑ i, (N.residual x (f i)) ^ 2 := Finset.sum_congr rfl fun i _ => (hf i).stepError_sq x
    _ = ∑ e ∈ Finset.univ.image f, (N.residual x e) ^ 2 := by
      rw [Finset.sum_image hinj.injOn]
    _ ≤ ∑ e ∈ N.edges, (N.residual x e) ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro e he
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
        exact (hf i).1
      · exact fun _ _ _ => sq_nonneg _
    _ ≤ N.energy x := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem Network.path_error_sum_ge {N : Network V E} {a b : V}
    (p : (⊤ : SimpleGraph V).Walk a b) (f : Fin p.length → E)
    (x : V → ℝ) (hx : ∀ a, 0 ≤ x a) :
    x a - x b ≤ ∑ i, N.stepError x (f i) (p.getVert i) (p.getVert (i + 1)) := by
  have htel : (∑ i : Fin p.length, (x (p.getVert i) - x (p.getVert (i + 1)))) =
      x a - x b := by
    rw [Fin.sum_univ_eq_sum_range (fun i => x (p.getVert i) - x (p.getVert (i + 1)))]
    simpa using PhasePathEnergy.sum_path_differences (fun i => x (p.getVert i)) p.length
  rw [← htel]
  exact Finset.sum_le_sum fun i _ => N.difference_le_stepError x (f i) _ _ (hx _)

omit [DecidableEq V] in
theorem Network.path_predecessor_injective {a b : V}
    (p : (⊤ : SimpleGraph V).Walk a b) (hp : p.IsPath) :
    Function.Injective (fun i : Fin p.length => p.getVert i) := by
  intro i j hij
  apply Fin.ext
  exact hp.getVert_injOn (by change i.val ≤ p.length; omega)
    (by change j.val ≤ p.length; omega) hij

theorem Network.path_predecessor_mass [Fintype V] {a b : V}
    (p : (⊤ : SimpleGraph V).Walk a b) (hp : p.IsPath)
    (x : V → ℝ) (hx : ∀ a, 0 ≤ x a) (r v : ℝ)
    (hr : ∀ i : Fin p.length, r ≤ x (p.getVert i))
    (hv : ∑ a, x a ≤ v) : (p.length : ℝ) * r ≤ v := by
  classical
  calc
    (p.length : ℝ) * r = ∑ _i : Fin p.length, r := by simp
    _ ≤ ∑ i : Fin p.length, x (p.getVert i) := Finset.sum_le_sum fun i _ => hr i
    _ = ∑ a ∈ Finset.univ.image (fun i : Fin p.length => p.getVert i), x a :=
      (Finset.sum_image (Network.path_predecessor_injective p hp).injOn).symm
    _ ≤ ∑ a, x a := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      exact fun a _ _ => hx a
    _ ≤ v := hv

/-- The actual energy barrier on a simple directed path. -/
theorem Network.path_mass_energy_barrier [Fintype V]
    (N : Network V E) {a b : V}
    (p : (⊤ : SimpleGraph V).Walk a b) (hp : p.IsPath) (hfollow : N.Follows p)
    (x : V → ℝ) (hx : ∀ a, 0 ≤ x a) (r d v : ℝ)
    (hr : 0 ≤ r) (hd : 0 ≤ d) (hdrop : d ≤ x a - x b)
    (hpred : ∀ i : Fin p.length, r ≤ x (p.getVert i))
    (hv : ∑ a, x a ≤ v) : r * d ^ 2 ≤ v * N.energy x := by
  obtain ⟨f, hf⟩ := hfollow.exists_edges
  have hs := hdrop.trans (N.path_error_sum_ge p f x hx)
  have hcs := square_le_count_energy
    (fun i => N.stepError x (f i) (p.getVert i) (p.getVert (i + 1))) d hd hs
  have he : d ^ 2 ≤ (p.length : ℝ) * N.energy x := by
    calc
      d ^ 2 ≤ (p.length : ℝ) *
          ∑ i, (N.stepError x (f i) (p.getVert i) (p.getVert (i + 1))) ^ 2 := by
        simpa using hcs
      _ ≤ (p.length : ℝ) * N.energy x :=
        mul_le_mul_of_nonneg_left (N.path_error_energy_le p hp f hf x) (Nat.cast_nonneg _)
  exact mass_energy_barrier r d p.length v (N.energy x) hr (N.energy_nonneg x) he
    (Network.path_predecessor_mass p hp x hx r v hpred hv)

/-- A reachable first drop pays the sharp cubic barrier used by the
forward gate. Both the path length and its energy come from actual finite
mass and actual edge squares. -/
theorem Network.first_drop_barrier [Fintype V] (N : Network V E)
    (x : V → ℝ) (hx : ∀ a, 0 ≤ x a) (root b : V) (c v : ℝ)
    (ha : 0 < x root) (hc : 0 < c) (hc1 : c < 1)
    (hv : ∑ a, x a ≤ v) (hreach : N.Reachable root b)
    (hlow : x b ≤ c * x root) :
    c * (1 - c) ^ 2 * (x root) ^ 3 ≤ v * N.energy x := by
  classical
  obtain ⟨p, hp, hf⟩ := N.exists_following_path hreach
  have hex : ∃ j, j ≤ p.length ∧ x (p.getVert j) ≤ c * x root :=
    ⟨p.length, le_rfl, by simpa using hlow⟩
  let j := Nat.find hex
  have hj : j ≤ p.length ∧ x (p.getVert j) ≤ c * x root := Nat.find_spec hex
  have hfirst : ∀ i < j, c * x root < x (p.getVert i) := by
    intro i hi
    apply lt_of_not_ge
    intro hle
    exact Nat.find_min hex hi ⟨le_trans (Nat.le_of_lt hi) hj.1, hle⟩
  have hpred : ∀ i : Fin (p.take j).length,
      c * x root ≤ x ((p.take j).getVert i) := by
    intro i
    have hi : i.val < j := lt_of_lt_of_le i.isLt (by
      rw [SimpleGraph.Walk.take_length]
      exact min_le_left _ _)
    rw [SimpleGraph.Walk.take_getVert, min_eq_right (Nat.le_of_lt hi)]
    exact (hfirst i hi).le
  have hdrop : (1 - c) * x root ≤ x root - x (p.getVert j) := by
    nlinarith [hj.2]
  have h := N.path_mass_energy_barrier (p.take j) (hp.take j) (hf.take j)
    x hx (c * x root) ((1 - c) * x root) v (by positivity)
    (by positivity) hdrop hpred hv
  calc
    c * (1 - c) ^ 2 * (x root) ^ 3 =
        (c * x root) * ((1 - c) * x root) ^ 2 := by ring
    _ ≤ v * N.energy x := h

/-- Division form of the first-drop estimate. -/
theorem Network.first_drop_energy_lower [Fintype V] (N : Network V E)
    (x : V → ℝ) (hx : ∀ a, 0 ≤ x a) (root b : V) (c v : ℝ)
    (ha : 0 < x root) (hc : 0 < c) (hc1 : c < 1) (hvpos : 0 < v)
    (hv : ∑ a, x a ≤ v) (hreach : N.Reachable root b)
    (hlow : x b ≤ c * x root) :
    c * (1 - c) ^ 2 * (x root) ^ 3 / v ≤ N.energy x := by
  apply (div_le_iff₀ hvpos).mpr
  simpa [mul_comm] using N.first_drop_barrier x hx root b c v ha hc hc1 hv hreach hlow

/-- Every reachable weight is strictly above half the starting mass. -/
theorem Network.reachable_weight_gt_half [Fintype V] (N : Network V E)
    (x : V → ℝ) (hx : ∀ a, 0 ≤ x a) (root : V) (v : ℝ)
    (ha : 0 < x root) (hvpos : 0 < v) (hv : ∑ a, x a ≤ v)
    (henergy : N.energy x < (x root) ^ 3 / (8 * v))
    {b : V} (hreach : N.Reachable root b) : x root / 2 < x b := by
  by_contra h
  have hb : x b ≤ (1 / 2 : ℝ) * x root := by simpa [div_eq_mul_inv, mul_comm] using le_of_not_gt h
  have hbar := N.first_drop_barrier x hx root b (1 / 2) v ha (by norm_num)
    (by norm_num) hv hreach hb
  have hsmall : N.energy x * (8 * v) < (x root) ^ 3 :=
    (lt_div_iff₀ (by positivity)).mp henergy
  norm_num at hbar
  nlinarith

/-- Under the forward gate no reachable required incidence can be missing. -/
theorem Network.reachable_not_grounded [Fintype V] (N : Network V E)
    (x : V → ℝ) (hx : ∀ a, 0 ≤ x a) (root : V) (v : ℝ)
    (ha : 0 < x root) (hvpos : 0 < v) (hv : ∑ a, x a ≤ v)
    (henergy : N.energy x < (x root) ^ 3 / (8 * v))
    {b : V} (hreach : N.Reachable root b) : b ∉ N.grounded := by
  intro hb
  have hbig := N.reachable_weight_gt_half x hx root v ha hvpos hv henergy hreach
  have hsq := N.ground_sq_le_energy x hb
  have hav : x root ≤ v := (Finset.single_le_sum (fun a _ => hx a)
    (Finset.mem_univ root)).trans hv
  have hhalf : (x root / 2) ^ 2 ≤ (x b) ^ 2 :=
    (sq_le_sq₀ (by positivity) (hx b)).mpr hbig.le
  have hbar := mass_energy_barrier (x root / 2) (x root / 2) 1 v (N.energy x)
    (by positivity) (N.energy_nonneg x) (by simpa using hhalf.trans hsq)
    (by nlinarith)
  have hsmall : N.energy x * (8 * v) < (x root) ^ 3 :=
    (lt_div_iff₀ (by positivity)).mp henergy
  nlinarith

/-- All vertices of a simple path, including its endpoint, are distinct. -/
theorem Network.path_vertex_mass [Fintype V] {a b : V}
    (p : (⊤ : SimpleGraph V).Walk a b) (hp : p.IsPath)
    (x : V → ℝ) (hx : ∀ a, 0 ≤ x a) (r v : ℝ)
    (hr : ∀ i : Fin (p.length + 1), r ≤ x (p.getVert i))
    (hv : ∑ a, x a ≤ v) : ((p.length : ℝ) + 1) * r ≤ v := by
  classical
  have hinj : Function.Injective (fun i : Fin (p.length + 1) => p.getVert i) := by
    intro i j hij
    apply Fin.ext
    exact hp.getVert_injOn (by change i.val ≤ p.length; omega)
      (by change j.val ≤ p.length; omega) hij
  calc
    ((p.length : ℝ) + 1) * r = ∑ _i : Fin (p.length + 1), r := by simp
    _ ≤ ∑ i : Fin (p.length + 1), x (p.getVert i) := Finset.sum_le_sum fun i _ => hr i
    _ = ∑ a ∈ Finset.univ.image (fun i : Fin (p.length + 1) => p.getVert i), x a :=
      (Finset.sum_image hinj.injOn).symm
    _ ≤ ∑ a, x a := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      exact fun a _ _ => hx a
    _ ≤ v := hv

/-- A forward doubling edge cannot occur among the actual edges of a
simple path returning from its target to its source. -/
theorem Network.return_path_excludes_doubling_edge {N : Network V E}
    {e : E} (hd : N.doubling e = true)
    (p : (⊤ : SimpleGraph V).Walk (N.target e) (N.source e)) (hp : p.IsPath)
    (f : Fin p.length → E)
    (hf : ∀ i, N.Traverses (f i) (p.getVert i) (p.getVert (i + 1))) :
    ∀ i, f i ≠ e := by
  intro i hi
  have ht := hf i
  rw [hi] at ht
  rcases ht.2 with ⟨hs, _⟩ | ⟨hd', _⟩
  · have hiend : i.val = p.length := hp.getVert_injOn
      (by change i.val ≤ p.length; omega) (by change p.length ≤ p.length; rfl)
      (by simpa using hs.symm)
    omega
  · simp [hd] at hd'

/-- The cycle made of an actual doubling edge and a simple return path
has a cubic energy barrier. No edge square is charged twice. -/
theorem Network.doubling_cycle_barrier [Fintype V] (N : Network V E)
    (x : V → ℝ) (hx : ∀ a, 0 ≤ x a) {e : E}
    (he : e ∈ N.edges) (hd : N.doubling e = true)
    (p : (⊤ : SimpleGraph V).Walk (N.target e) (N.source e))
    (hp : p.IsPath) (hfollow : N.Follows p) (r v : ℝ) (hr : 0 ≤ r)
    (hsource : r ≤ x (N.source e))
    (hvertices : ∀ i : Fin (p.length + 1), r ≤ x (p.getVert i))
    (hv : ∑ a, x a ≤ v) : r ^ 3 ≤ v * N.energy x := by
  classical
  obtain ⟨f, hf⟩ := hfollow.exists_edges
  have hfi := N.path_edge_ids_injective p hp f hf
  have hfe := N.return_path_excludes_doubling_edge hd p hp f hf
  let ids : Option (Fin p.length) → E := fun i => i.elim e f
  let err : Option (Fin p.length) → ℝ := fun i =>
    i.elim (N.residual x e)
      (fun j => N.stepError x (f j) (p.getVert j) (p.getVert (j + 1)))
  have hids : Function.Injective ids := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact False.elim (hfe j (show e = f j from hij).symm)
    | some i =>
      cases j with
      | none => exact False.elim (hfe i (show f i = e from hij))
      | some j => exact congrArg Option.some (hfi (show f i = f j from hij))
  have hmem : ∀ i, ids i ∈ N.edges := by
    intro i
    cases i with
    | none => exact he
    | some i => exact (hf i).1
  have hsq : ∀ i, (err i) ^ 2 = (N.residual x (ids i)) ^ 2 := by
    intro i
    cases i with
    | none => rfl
    | some i => exact (hf i).stepError_sq x
  have herr : (∑ i, (err i) ^ 2) ≤ N.energy x := by
    calc
      (∑ i, (err i) ^ 2) = ∑ i, (N.residual x (ids i)) ^ 2 :=
        Finset.sum_congr rfl (fun i _ => hsq i)
      _ ≤ N.energy x := N.sum_residual_sq_le_energy x ids hids hmem
  have hsum : r ≤ ∑ i, err i := by
    rw [Fintype.sum_option]
    change r ≤ N.residual x e + ∑ i, N.stepError x (f i) (p.getVert i) (p.getVert (i + 1))
    rw [N.residual_doubling x hd]
    have hpath := N.path_error_sum_ge p f x hx
    linarith
  have hcs := square_le_count_energy err r hr hsum
  have hdrop : r ^ 2 ≤ ((p.length : ℝ) + 1) * N.energy x := by
    calc
      r ^ 2 ≤ ((p.length : ℝ) + 1) * ∑ i, (err i) ^ 2 := by
        simpa using hcs
      _ ≤ ((p.length : ℝ) + 1) * N.energy x :=
        mul_le_mul_of_nonneg_left herr (by positivity)
  have hbar := mass_energy_barrier r r ((p.length : ℝ) + 1) v (N.energy x)
    hr (N.energy_nonneg x) hdrop (Network.path_vertex_mass p hp x hx r v hvertices hv)
  simpa [pow_succ, mul_comm] using hbar

/-- A reachable forward doubling edge cannot lie on a directed cycle
when the forward-gate energy budget holds. The return reachability is
arbitrary; loop erasure is performed inside the proof. -/
theorem Network.no_reachable_doubling_cycle [Fintype V] (N : Network V E)
    (x : V → ℝ) (hx : ∀ a, 0 ≤ x a) (root : V) (v : ℝ)
    (ha : 0 < x root) (hvpos : 0 < v) (hv : ∑ a, x a ≤ v)
    (henergy : N.energy x < (x root) ^ 3 / (8 * v))
    {e : E} (he : e ∈ N.edges) (hd : N.doubling e = true)
    (hroot : N.Reachable root (N.source e)) :
    ¬N.Reachable (N.target e) (N.source e) := by
  intro hreturn
  obtain ⟨p, hp, hf⟩ := N.exists_following_path hreturn
  have htarget : N.Reachable root (N.target e) := hroot.tail (N.forward_step he)
  have hsource := N.reachable_weight_gt_half x hx root v ha hvpos hv henergy hroot
  have hvertices : ∀ i : Fin (p.length + 1), x root / 2 ≤ x (p.getVert i) := by
    intro i
    exact (N.reachable_weight_gt_half x hx root v ha hvpos hv henergy
      (htarget.trans (hf.reachable_getVert i))).le
  have hbar := N.doubling_cycle_barrier x hx he hd p hp hf (x root / 2) v
    (by positivity) hsource.le hvertices hv
  have hsmall : N.energy x * (8 * v) < (x root) ^ 3 :=
    (lt_div_iff₀ (by positivity)).mp henergy
  nlinarith

/-- The numerical budget of a positive gain implies the forward-gate
threshold once the physical-to-effective comparison has been established.
That comparison is kept as an explicit, separately checkable hypothesis. -/
theorem positive_gain_budget (a u v γ D E : ℝ)
    (ha : 0 < a) (hu : 0 ≤ u) (hv : 0 < v)
    (hγ : 128 * u * v < γ) (hphysical : E ≤ 8 * D)
    (hD : D < u * a ^ 3 / γ) : E < a ^ 3 / (8 * v) := by
  have hγpos : 0 < γ := lt_of_le_of_lt (by positivity) hγ
  have h64 : 64 * u * v < γ := by nlinarith [mul_nonneg hu hv.le]
  calc
    E ≤ 8 * D := hphysical
    _ < 8 * (u * a ^ 3 / γ) := mul_lt_mul_of_pos_left hD (by norm_num)
    _ = (8 * u * a ^ 3) / γ := by ring
    _ < a ^ 3 / (8 * v) := by
      apply (div_lt_div_iff₀ hγpos (by positivity)).mpr
      nlinarith [mul_lt_mul_of_pos_right h64 (pow_pos ha 3)]

/-- Unit-copy squares give a quarter-mass bound without introducing a
square-root relaxation into the formal statement. -/
theorem port_weight_gt_quarter (a master port D : ℝ)
    (ha : 0 < a) (hmaster : a / 2 < master)
    (herror : (master - port) ^ 2 ≤ D) (hD : D < a ^ 2 / 16) :
    a / 4 < port := by
  by_contra h
  have hport : port ≤ a / 4 := le_of_not_gt h
  have hgap : a / 4 < master - port := by linarith
  have hsq : (a / 4) ^ 2 < (master - port) ^ 2 :=
    (sq_lt_sq₀ (by positivity) (by linarith)).mpr hgap
  nlinarith

/-- The parameters from the positive-gain regime imply the unit-port
square budget. Here the marked mass is at most 1/q and γ=L/(4q). -/
theorem positive_gain_port_budget (a u q L γ D : ℝ)
    (ha : 0 < a) (hq : 0 < q) (hu : 0 ≤ u) (hL : 64 * u < L)
    (hγ : γ = L / (4 * q)) (hamax : a ≤ 1 / q)
    (hD : D < u * a ^ 3 / γ) : D < a ^ 2 / 16 := by
  have hLpos : 0 < L := lt_of_le_of_lt (by positivity) hL
  have hqne : q ≠ 0 := ne_of_gt hq
  have hLne : L ≠ 0 := ne_of_gt hLpos
  have haq : a * q ≤ 1 := (le_div_iff₀ hq).mp hamax
  have hnum : u * a ^ 3 * (4 * q) ≤ 4 * u * a ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left haq (show 0 ≤ 4 * u * a ^ 2 by positivity)]
  calc
    D < u * a ^ 3 / γ := hD
    _ = (u * a ^ 3 * (4 * q)) / L := by rw [hγ]; field_simp
    _ ≤ (4 * u * a ^ 2) / L := (div_le_div_iff_of_pos_right hLpos).mpr hnum
    _ < a ^ 2 / 16 := by
      apply (div_lt_div_iff₀ hLpos (by norm_num)).mpr
      nlinarith [mul_lt_mul_of_pos_right hL (sq_pos_of_pos ha)]

end TuranUniversality.StructuralThree.EffectiveEnergy
