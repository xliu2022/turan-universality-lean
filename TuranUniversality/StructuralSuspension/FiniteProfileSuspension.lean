module

public import TuranUniversality.StructuralSuspension.SuspendedProduct
public import TuranUniversality.Hypergraph.FiniteProfiles
public import Mathlib.Data.Multiset.Sum
public import Mathlib.Data.Finset.Sum

@[expose] public section

/-! # Suspension of a finite multiset role pattern

An allowed outer multiset has each root role exactly once, together with
one allowed inner triple. Inner repetitions remain repetitions. Realizing
this finite pattern on a partition of actual vertices gives exactly the
suspended product of the realized inner pattern on the data subtype.
-/

namespace TuranUniversality

namespace FiniteRolePattern

variable {R V : Type*} [DecidableEq R] [DecidableEq V]

def suspendMultiset (s : ℕ) (m : Multiset R) : Multiset (Fin s ⊕ R) :=
  (Finset.univ : Finset (Fin s)).val.disjSum m

omit [DecidableEq R] in
theorem suspendMultiset_injective (s : ℕ) :
    Function.Injective (suspendMultiset (R := R) s) := by
  intro m n h
  apply Multiset.map_injective Sum.inr_injective
  exact add_left_cancel h

@[simp] theorem count_inl_suspendMultiset (s : ℕ) (m : Multiset R) (i : Fin s) :
    (suspendMultiset s m).count (.inl i) = 1 := by
  rw [suspendMultiset, Multiset.disjSum, Multiset.count_add,
    Multiset.count_map_eq_count' (Sum.inl : Fin s → Fin s ⊕ R) _ Sum.inl_injective i,
    Multiset.count_eq_one_of_mem (Finset.univ : Finset (Fin s)).nodup (Finset.mem_univ i)]
  simp

omit [DecidableEq R] in
@[simp] theorem inl_mem_suspendMultiset (s : ℕ) (m : Multiset R) (i : Fin s) :
    Sum.inl i ∈ suspendMultiset s m := by simp [suspendMultiset]

/-- Add one copy of every root role to each allowed inner multiset. -/
def suspension (P : FiniteRolePattern R 3) (s : ℕ) :
    FiniteRolePattern (Fin s ⊕ R) (s + 3) where
  edges := P.edges.image (suspendMultiset s)
  uniform := by
    intro m hm
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm
    simp only [suspendMultiset, Multiset.card_disjSum]
    change (Finset.univ : Finset (Fin s)).card + a.card = s + 3
    simp only [Finset.card_univ, Fintype.card_fin, P.uniform a ha]

omit [DecidableEq R] in
theorem suspendEdge_multiset_map (s : ℕ) (e : Finset V) (ρ : V → R) :
    (RGraph.suspendEdge s e).val.map (StructuralSuspension.fixedRootMap s ρ) =
      suspendMultiset s (e.val.map ρ) := by
  have he : RGraph.suspendEdge s e = (Finset.univ : Finset (Fin s)).disjSum e := by
    ext w
    cases w <;> simp [RGraph.suspendEdge]
  rw [he, Finset.val_disjSum, Multiset.map_disjSum]
  simp only [StructuralSuspension.fixedRootMap, Sum.map_inl, Sum.map_inr, id_eq,
    suspendMultiset, Multiset.disjSum, Multiset.map_map, Function.comp_def]

omit [DecidableEq V] in
theorem root_fiber_card_of_suspension_pattern (P : FiniteRolePattern R 3) (s : ℕ)
    (e : Finset V) (τ : V → Fin s ⊕ R)
    (he : e.val.map τ ∈ (P.suspension s).edges) (i : Fin s) :
    (e.filter (fun v => τ v = .inl i)).card = 1 := by
  obtain ⟨m, _, hm⟩ := Finset.mem_image.mp he
  have hcount : (e.val.map τ).count (.inl i) = 1 := by
    rw [← hm]
    exact count_inl_suspendMultiset s m i
  simpa only [Multiset.count_map, eq_comm (a := Sum.inl i), ← Finset.filter_val,
    Finset.card] using hcount

end FiniteRolePattern

namespace StructuralSuspension.Partition

variable {R V : Type*} [DecidableEq R] [DecidableEq V] [Fintype V] {s : ℕ}

/-- Keep the old root labels and refine the data role by its inner pattern. -/
def suspensionRole (θ : V → Role s) (ρ : DataVertex θ → R) : V → Fin s ⊕ R :=
  fixedRootMap s ρ ∘ dataPlace θ

omit [DecidableEq R] [DecidableEq V] in
@[simp] theorem suspensionRole_eq_inl (θ : V → Role s)
    (ρ : DataVertex θ → R) (v : V) (i : Fin s) :
    suspensionRole θ ρ v = .inl i ↔ θ v = .inl i := by
  rw [← dataPlace_eq_inl θ v i]
  cases h : dataPlace θ v <;> simp [suspensionRole, fixedRootMap, h]

omit [DecidableEq R] [DecidableEq V] in
theorem suspensionRole_eq_inr (θ : V → Role s)
    (ρ : DataVertex θ → R) (v : V) (a : R) :
    suspensionRole θ ρ v = .inr a ↔ ∃ w : DataVertex θ, v = w.val ∧ ρ w = a := by
  change Sum.map id ρ (dataPlace θ v) = .inr a ↔ _
  cases h : dataPlace θ v with
  | inl i =>
    simp only [Sum.map_inl, Sum.inl_ne_inr, false_iff]
    rintro ⟨w, hv, _⟩
    have hw := (dataPlace_eq_inr θ v w).mpr hv
    rw [h] at hw
    exact Sum.inl_ne_inr hw
  | inr w =>
    simp only [Sum.map_inr, Sum.inr.injEq]
    constructor
    · exact fun hρ => ⟨w, (dataPlace_eq_inr θ v w).mp h, hρ⟩
    · rintro ⟨u, hu, hρ⟩
      have hwu : w = u := Sum.inr.inj (h.symm.trans ((dataPlace_eq_inr θ v u).mpr hu))
      simpa only [hwu] using hρ

omit [DecidableEq V] in
theorem suspensionRole_root_count (θ : V → Role s) (ρ : DataVertex θ → R) (i : Fin s) :
    (Finset.univ.filter (fun v => suspensionRole θ ρ v = .inl i)).card =
      (Finset.univ.filter (fun v => θ v = .inl i)).card := by
  simp only [suspensionRole_eq_inl]

theorem suspensionRole_data_count (θ : V → Role s) (ρ : DataVertex θ → R) (a : R) :
    (Finset.univ.filter (fun v => suspensionRole θ ρ v = .inr a)).card =
      (Finset.univ.filter (fun w => ρ w = a)).card := by
  have him : (Finset.univ.filter (fun w => ρ w = a)).image Subtype.val =
      Finset.univ.filter (fun v => suspensionRole θ ρ v = .inr a) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      suspensionRole_eq_inr]
    constructor
    · rintro ⟨w, hw, hv⟩
      exact ⟨w, hv.symm, hw⟩
    · rintro ⟨w, hv, hw⟩
      exact ⟨w, hw, hv.symm⟩
  rw [← him, Finset.card_image_of_injective _ Subtype.val_injective]

/-- The finite multiset pattern realizes precisely the actual suspended
product, including repeated inner roles and arbitrary root class sizes. -/
theorem suspension_graph_eq_product (P : FiniteRolePattern R 3)
    (θ : V → Role s) (ρ : DataVertex θ → R) :
    (P.suspension s).graph (suspensionRole θ ρ) =
      suspendedProduct θ (P.graph ρ) := by
  classical
  ext e
  rw [FiniteRolePattern.mem_graph, suspendedProduct, RGraph.mem_inverseImage]
  constructor
  · rintro ⟨hc, he⟩
    obtain ⟨m, hm, hme⟩ := Finset.mem_image.mp he
    have hpattern : e.val.map (suspensionRole θ ρ) ∈ (P.suspension s).edges :=
      Finset.mem_image.mpr ⟨m, hm, hme⟩
    have hi : Set.InjOn (dataPlace θ) e := by
      intro a ha b hb hab
      cases h : dataPlace θ a with
      | inl i =>
        have hb' : dataPlace θ b = .inl i := hab.symm.trans h
        have hra : suspensionRole θ ρ a = .inl i :=
          (suspensionRole_eq_inl θ ρ a i).mpr ((dataPlace_eq_inl θ a i).mp h)
        have hrb : suspensionRole θ ρ b = .inl i :=
          (suspensionRole_eq_inl θ ρ b i).mpr ((dataPlace_eq_inl θ b i).mp hb')
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp
          (P.root_fiber_card_of_suspension_pattern s e (suspensionRole θ ρ) hpattern i)
        have haz : a = z := Finset.mem_singleton.mp (hz ▸ Finset.mem_filter.mpr ⟨ha, hra⟩)
        have hbz : b = z := Finset.mem_singleton.mp (hz ▸ Finset.mem_filter.mpr ⟨hb, hrb⟩)
        exact haz.trans hbz.symm
      | inr w =>
        exact ((dataPlace_eq_inr θ a w).mp h).trans
          ((dataPlace_eq_inr θ b w).mp (hab.symm.trans h)).symm
    let d := (e.image (dataPlace θ)).toRight
    have hde : e.image (dataPlace θ) = RGraph.suspendEdge s d := by
      ext w
      cases w with
      | inl i =>
        simp only [RGraph.mem_suspendEdge_left, iff_true]
        have hmem : Sum.inl i ∈ e.val.map (suspensionRole θ ρ) := by
          rw [← hme]
          exact FiniteRolePattern.inl_mem_suspendMultiset s m i
        obtain ⟨v, hv, hvi⟩ := Multiset.mem_map.mp hmem
        exact Finset.mem_image.mpr ⟨v, hv,
          (dataPlace_eq_inl θ v i).mpr ((suspensionRole_eq_inl θ ρ v i).mp hvi)⟩
      | inr v =>
        rw [RGraph.mem_suspendEdge_right]
        exact Finset.mem_toRight.symm
    have hdcard : d.card = 3 := by
      have hq := Finset.card_image_of_injOn hi
      rw [hde, RGraph.suspendEdge_card, hc] at hq
      omega
    have hmmap : m = d.val.map ρ := by
      apply FiniteRolePattern.suspendMultiset_injective s
      calc
        FiniteRolePattern.suspendMultiset s m = e.val.map (suspensionRole θ ρ) := hme
        _ = (e.image (dataPlace θ)).val.map (fixedRootMap s ρ) := by
          rw [Finset.image_val_of_injOn hi, Multiset.map_map]
          rfl
        _ = FiniteRolePattern.suspendMultiset s (d.val.map ρ) := by
          rw [hde, FiniteRolePattern.suspendEdge_multiset_map]
    refine ⟨hc, ((P.graph ρ).mem_suspension s _).mpr ⟨d, ?_, hde.symm⟩⟩
    exact (P.mem_graph ρ d).mpr ⟨hdcard, hmmap ▸ hm⟩
  · rintro ⟨hc, he⟩
    have hi : Set.InjOn (dataPlace θ) e :=
      Finset.injOn_of_card_image_eq (((P.graph ρ).suspension s).uniform _ he |>.trans hc.symm)
    obtain ⟨d, hd, hde⟩ := ((P.graph ρ).mem_suspension s _).mp he
    refine ⟨hc, Finset.mem_image.mpr ⟨d.val.map ρ, ((P.mem_graph ρ d).mp hd).2, ?_⟩⟩
    calc
      FiniteRolePattern.suspendMultiset s (d.val.map ρ) =
          (RGraph.suspendEdge s d).val.map (fixedRootMap s ρ) :=
        (FiniteRolePattern.suspendEdge_multiset_map s d ρ).symm
      _ = e.val.map (suspensionRole θ ρ) := by
        rw [hde, Finset.image_val_of_injOn hi, Multiset.map_map]
        rfl

end StructuralSuspension.Partition
end TuranUniversality
