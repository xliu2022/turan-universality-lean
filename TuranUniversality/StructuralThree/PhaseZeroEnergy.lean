module

public import TuranUniversality.StructuralThree.PhaseAttachment

@[expose] public section

/-! # The actual zero-defect phase support

No finiteness of the ambient data type and no sign hypothesis on its
weights are required. Zero physical defect makes every nonzero component
complete; opposite types force a payload in it, and the actual anchor
identifies all nonzero phase support with one completed four-vertex set.
-/

namespace TuranUniversality.StructuralThree.PhaseZeroEnergy

open Weighted PhaseRelations PhaseCompletion
open scoped BigOperators

universe u
variable {Data : Type u} [DecidableEq Data]

set_option backward.isDefEq.respectTransparency false

theorem physical_defects_zero (A : System Data) (x : Data → ℝ) (hzero : A.defect x = 0) :
    A.J.defect x x = 0 ∧ A.F.defect x x = 0 ∧ A.G.defect x x = 0 := by
  have hJ := A.J.defect_nonneg x x
  have hF := A.F.defect_nonneg x x
  have hG := A.G.defect_nonneg x x
  unfold System.defect at hzero
  constructor
  · linarith
  constructor <;> linarith

theorem neighbor_weight_eq (A : System Data) (x : Data → ℝ) (hzero : A.defect x = 0)
    {a b : Data} (hab : A.Neighbor a b) : x a = x b := by
  obtain ⟨hJ, hF, hG⟩ := physical_defects_zero A x hzero
  have hJp := ((A.J.defect_eq_zero_iff x x).mp hJ).1
  have hFp := ((A.F.defect_eq_zero_iff x x).mp hF).1
  have hGp := ((A.G.defect_eq_zero_iff x x).mp hG).1
  rcases (A.neighbor_iff a b).mp hab with h | h | h | h | h | h
  · exact hJp _ h
  · exact (hJp _ h).symm
  · exact hFp _ h
  · exact (hFp _ h).symm
  · exact hGp _ h
  · exact (hGp _ h).symm

theorem connected_weight_eq (A : System Data) (x : Data → ℝ) (hzero : A.defect x = 0)
    {a b : Data} (hab : A.Connected a b) : x a = x b := by
  induction hab with
  | refl => rfl
  | tail _ hn ih => exact ih.trans (neighbor_weight_eq A x hzero hn)

theorem left_partner_of_nonzero {U V : Finset Data} (P : PartialMatching U V)
    (x : Data → ℝ) (hzero : P.defect x x = 0) (a : Data) (ha : a ∈ U) (hxa : x a ≠ 0) :
    ∃ b, (a, b) ∈ P.pairs := by
  obtain ⟨p, hp, hpa⟩ := Finset.mem_image.mp (P.left_matched_of_nonzero x x hzero a ha hxa)
  exact ⟨p.2, by simpa only [← hpa] using hp⟩

theorem right_partner_of_nonzero {U V : Finset Data} (P : PartialMatching U V)
    (x : Data → ℝ) (hzero : P.defect x x = 0) (b : Data) (hb : b ∈ V) (hxb : x b ≠ 0) :
    ∃ a, (a, b) ∈ P.pairs := by
  obtain ⟨p, hp, hpb⟩ := Finset.mem_image.mp (P.right_matched_of_nonzero x x hzero b hb hxb)
  exact ⟨p.1, by simpa only [← hpb] using hp⟩

/-- Completeness is deduced at every vertex of the actual component. -/
theorem closed_of_nonzero (A : System Data) (x : Data → ℝ) (hzero : A.defect x = 0)
    (p : Data) (hxp : x p ≠ 0) : A.ClosedAt p := by
  obtain ⟨hJ, hF, hG⟩ := physical_defects_zero A x hzero
  intro z hz
  have hxz : x z ≠ 0 := (connected_weight_eq A x hzero hz) ▸ hxp
  constructor
  · intro hzX
    exact ⟨left_partner_of_nonzero A.J x hJ z hzX hxz,
      left_partner_of_nonzero A.F x hF z hzX hxz,
      left_partner_of_nonzero A.G x hG z hzX hxz⟩
  · intro hzY
    exact ⟨right_partner_of_nonzero A.J x hJ z hzY hxz,
      right_partner_of_nonzero A.F x hF z hzY hxz,
      right_partner_of_nonzero A.G x hG z hzY hxz⟩

/-- Every nonzero marked payload has the actual completed four-position
component, with precisely equal weights throughout it. -/
theorem completion_of_nonzero (A : System Data) (x : Data → ℝ) (hzero : A.defect x = 0)
    (p : Data) (hp : p ∈ A.payload) (hxp : x p ≠ 0) :
    ∃ c b₀ b₁, Completion A p c b₀ b₁ ∧ ∀ z, A.Connected p z → x z = x p := by
  obtain ⟨c, b₀, b₁, h⟩ := exists_completion A p hp (closed_of_nonzero A x hzero p hxp)
  exact ⟨c, b₀, b₁, h, fun _ hz => (connected_weight_eq A x hzero hz).symm⟩

/-- Opposite source types force a payload in every nonzero component;
an auxiliary-only component cannot carry any nonzero mass. -/
theorem nonzero_connects_payload (A : System Data) (x : Data → ℝ) (hzero : A.defect x = 0)
    (z : Data) (hz : z ∈ A.X ∪ A.Y) (hxz : x z ≠ 0) :
    ∃ p ∈ A.payload, A.Connected z p ∧ x p = x z := by
  obtain ⟨hJ, hF, _⟩ := physical_defects_zero A x hzero
  have hsource (a : Data) (ha : a ∈ A.X) (hxa : x a ≠ 0) :
      ∃ p ∈ A.payload, A.Connected a p := by
    by_cases hap : a ∈ A.payload
    · exact ⟨a, hap, A.connected_refl a⟩
    · obtain ⟨b, hab⟩ := left_partner_of_nonzero A.J x hJ a ha hxa
      have hxb : x b ≠ 0 :=
        (((A.J.defect_eq_zero_iff x x).mp hJ).1 _ hab) ▸ hxa
      obtain ⟨p, hpb⟩ := right_partner_of_nonzero A.F x hF b (A.J.right_mem _ hab) hxb
      have hp : p ∈ A.payload := by
        by_contra hnot
        exact hap ((A.opposite a p b hab hpb).mpr hnot)
      exact ⟨p, hp, (A.connected_of_J hab).trans (A.connected_symm (A.connected_of_F hpb))⟩
  rcases Finset.mem_union.mp hz with hzX | hzY
  · obtain ⟨p, hp, hzp⟩ := hsource z hzX hxz
    exact ⟨p, hp, hzp, (connected_weight_eq A x hzero hzp).symm⟩
  · obtain ⟨a, haz⟩ := right_partner_of_nonzero A.J x hJ z hzY hxz
    have hxa : x a ≠ 0 :=
      (((A.J.defect_eq_zero_iff x x).mp hJ).1 _ haz).symm ▸ hxz
    obtain ⟨p, hp, hap⟩ := hsource a (A.J.left_mem _ haz) hxa
    have hzp := (A.connected_symm (A.connected_of_J haz)).trans hap
    exact ⟨p, hp, hzp, (connected_weight_eq A x hzero hzp).symm⟩

/-- The single-anchor rule identifies every nonzero phase component with
any completed component already present in the system. -/
theorem nonzero_in_completed_component (A : System Data) (x : Data → ℝ)
    (hzero : A.defect x = 0) {p c b₀ b₁ : Data} (C : Completion A p c b₀ b₁)
    (z : Data) (hz : z ∈ A.X ∪ A.Y) (hxz : x z ≠ 0) : A.Connected p z := by
  obtain ⟨q, hq, hzq, hxq⟩ := nonzero_connects_payload A x hzero z hz hxz
  have hJ := (physical_defects_zero A x hzero).1
  obtain ⟨b, hqb⟩ := left_partner_of_nonzero A.J x hJ q (A.payload_subset hq) (hxq ▸ hxz)
  have hpq := A.anchor p q b₀ b C.payload_mem hq C.J_payload hqb
  exact hpq.symm ▸ A.connected_symm hzq

theorem nonzero_support_subset_four (A : System Data) (x : Data → ℝ)
    (hzero : A.defect x = 0) {p c b₀ b₁ : Data} (C : Completion A p c b₀ b₁)
    (z : Data) (hz : z ∈ A.X ∪ A.Y) (hxz : x z ≠ 0) :
    z = p ∨ z = c ∨ z = b₀ ∨ z = b₁ :=
  (C.component z).mp (nonzero_in_completed_component A x hzero C z hz hxz)

theorem zero_outside_four (A : System Data) (x : Data → ℝ)
    (hzero : A.defect x = 0) {p c b₀ b₁ : Data} (C : Completion A p c b₀ b₁)
    (z : Data) (hz : z ∈ A.X ∪ A.Y) (hnot : z ∉ ({p, c, b₀, b₁} : Finset Data)) : x z = 0 := by
  by_contra hxz
  exact hnot (by simpa using nonzero_support_subset_four A x hzero C z hz hxz)

/-- The entire actual phase-domain mass equals the four equal completed
weights. There can be further zero-weight vertices in the finite domains. -/
theorem phase_mass_eq_four (A : System Data) (x : Data → ℝ)
    (hzero : A.defect x = 0) {p c b₀ b₁ : Data} (C : Completion A p c b₀ b₁) :
    (∑ z ∈ A.X ∪ A.Y, x z) = 4 * x p := by
  have hpX := A.payload_subset C.payload_mem
  have hcX := (Finset.mem_sdiff.mp C.seed_mem).1
  have hsub : ({p, c, b₀, b₁} : Finset Data) ⊆ A.X ∪ A.Y := by
    intro z hz
    rcases (show z = p ∨ z = c ∨ z = b₀ ∨ z = b₁ by simpa using hz) with rfl | rfl | rfl | rfl
    · exact Finset.mem_union_left _ hpX
    · exact Finset.mem_union_left _ hcX
    · exact Finset.mem_union_right _ C.first_mem
    · exact Finset.mem_union_right _ C.second_mem
  have hsum := Finset.sum_subset (f := x) hsub (zero_outside_four A x hzero C)
  rw [← hsum]
  have hpc := C.payload_ne_seed
  have hpb₀ := A.source_ne_port hpX C.first_mem
  have hpb₁ := A.source_ne_port hpX C.second_mem
  have hcb₀ := A.source_ne_port hcX C.first_mem
  have hcb₁ := A.source_ne_port hcX C.second_mem
  have hbb := C.ports_ne
  have hxc : x c = x p := (connected_weight_eq A x hzero
    ((C.component c).mpr (Or.inr (Or.inl rfl)))).symm
  have hxb₀ : x b₀ = x p := (connected_weight_eq A x hzero (A.connected_of_J C.J_payload)).symm
  have hxb₁ : x b₁ = x p := (connected_weight_eq A x hzero (A.connected_of_F C.F_payload)).symm
  simp [hpc, hpb₀, hpb₁, hcb₀, hcb₁, hbb, hxc, hxb₀, hxb₁]
  ring

end TuranUniversality.StructuralThree.PhaseZeroEnergy
