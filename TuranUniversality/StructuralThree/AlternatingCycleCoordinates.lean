module

public import TuranUniversality.StructuralThree.CycleChordSemantics
public import TuranUniversality.StructuralThree.CyclicMarkerRigidity

@[expose] public section

/-! # Exact cyclic coordinates for the first two code matchings -/

namespace TuranUniversality.Weighted.PerfectPairing

universe u
variable {V : Type u} [DecidableEq V] {I J : Finset V}

theorem union_neighbor_cases (M : PerfectPairing I) (N : PerfectPairing J)
    {a b c d : V} (hab : (M.graph ⊔ N.graph).Adj a b)
    (hac : (M.graph ⊔ N.graph).Adj a c) (hbc : b≠c)
    (had : (M.graph ⊔ N.graph).Adj a d) : d=b ∨ d=c := by
  rcases hab with hab | hab <;> rcases hac with hac | hac
  · exact False.elim (hbc (M.graph_right_unique hab hac))
  · rcases had with had | had
    · exact Or.inl (M.graph_right_unique had hab)
    · exact Or.inr (N.graph_right_unique had hac)
  · rcases had with had | had
    · exact Or.inr (M.graph_right_unique had hac)
    · exact Or.inl (N.graph_right_unique had hab)
  · exact False.elim (hbc (N.graph_right_unique hab hac))

end TuranUniversality.Weighted.PerfectPairing

namespace TuranUniversality.StructuralThree.AlternatingCycleCoordinates

open Weighted Construction AlternatingCyclePairings AlternatingCycleHamiltonian
open MarkedCyclePairings CycleChordSemantics

theorem vertex_bijective (n : ℕ) [NeZero n] : Function.Bijective (@vertex n _) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨vertex_injective n,?_⟩
  simp [Fintype.card_sum,two_mul]

noncomputable def coordinates (n : ℕ) [NeZero n] : Fin (2*n) ≃ (Fin n ⊕ Fin n) :=
  Equiv.ofBijective vertex (vertex_bijective n)

@[simp] theorem coordinates_apply (n : ℕ) [NeZero n] (a : Fin (2*n)) :
    coordinates n a=vertex a := rfl

theorem plus_minus_ne (n : ℕ) [NeZero n] (hn : 2<n) (a : Fin (2*n)) :
    a+1≠a-1 := by
  intro h
  have hh : a+((1 : Fin (2*n))+1)=a+0 := by
    calc
      _ = (a+1)+1 := (add_assoc _ _ _).symm
      _ = (a-1)+1 := congrArg (fun z => z+1) h
      _ = a+0 := by simp
  have hz := add_left_cancel hh
  have hv := congrArg Fin.val hz
  change ((1%(2*n))+(1%(2*n)))%(2*n)=0 at hv
  rw [Nat.mod_eq_of_lt (show 1<2*n by omega)] at hv
  norm_num only [show (1+1 : ℕ)=2 by omega,Nat.mod_eq_of_lt (show 2<2*n by omega)] at hv

theorem adjacency_iff (n : ℕ) [NeZero n] (hn : 2<n) (a b : Fin (2*n)) :
    (cycleUnion n).Adj (vertex a) (vertex b) ↔ b=a+1 ∨ a=b+1 := by
  constructor
  · intro hab
    have hnext := next_adj n a
    have hprev : (cycleUnion n).Adj (vertex a) (vertex (a-1)) := by
      have h := (next_adj n (a-1)).symm
      simpa only [sub_add_cancel] using h
    have hne : vertex (a+1)≠vertex (a-1) :=
      fun h => plus_minus_ne n hn a (vertex_injective n h)
    rcases PerfectPairing.union_neighbor_cases _ _ hnext hprev hne hab with h | h
    · exact Or.inl (vertex_injective n h)
    · have heq := vertex_injective n h
      exact Or.inr (by rw [heq,sub_add_cancel])
  · rintro (rfl | h)
    · exact next_adj n a
    · rw [h]
      exact (next_adj n b).symm

def chord (n : ℕ) [NeZero n] (c : Fin (2*n)) : Finset (Fin n ⊕ Fin n) :=
  {vertex (c-1),vertex (c+1)}

theorem vertex_even (n a : ℕ) [NeZero n] (ha : a<n) :
    vertex (⟨2*a,by omega⟩ : Fin (2*n))=Sum.inl (⟨a,ha⟩ : Fin n) := by
  have hpar : (2*a)%2=0 := by omega
  simp only [vertex,hpar,ite_true]
  congr 1
  apply Fin.ext
  change (2*a)/2=a
  omega

theorem vertex_odd (n a : ℕ) [NeZero n] (ha : a+1<n) :
    vertex (⟨2*a+1,by omega⟩ : Fin (2*n))=Sum.inr (⟨a+1,ha⟩ : Fin n) := by
  have hpar : (2*a+1)%2≠0 := by omega
  simp only [vertex,hpar,ite_false]
  have hh : half (⟨2*a+1,by omega⟩ : Fin (2*n))=(⟨a,by omega⟩ : Fin n) := by
    apply Fin.ext
    change (2*a+1)/2=a
    omega
  rw [hh,add_one_mk (by omega) ha]

theorem minus_one_mk {q a : ℕ} [NeZero q] (ha : a<q) (ha0 : 0<a) :
    (⟨a,ha⟩ : Fin q)-1=⟨a-1,by omega⟩ := by
  apply Fin.ext
  have h1 : (1 : Fin q).val=1 := by
    change 1%q=1
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.sub_val_of_le (by change (1 : Fin q).val≤a; rw [h1]; omega)]
  change a-(1 : Fin q).val=a-1
  rw [h1]

theorem marker_chords (n e : ℕ) [NeZero n] (he : e+5<n) :
    markerPairs n e he=
      (CyclicMarkerRigidity.markers (2*n) (8+2*e) (by omega) (by omega)).image (chord n) := by
  have h₁ : chord n (⟨1,by omega⟩ : Fin (2*n))=
      {Sum.inl (⟨0,by omega⟩ : Fin n),Sum.inl (⟨1,by omega⟩ : Fin n)} := by
    unfold chord
    rw [minus_one_mk (by omega) (by omega),add_one_mk (by omega) (by omega)]
    rw [vertex_even n 0 (by omega),vertex_even n 1 (by omega)]
  have h₄ : chord n (⟨4,by omega⟩ : Fin (2*n))=
      {Sum.inr (⟨2,by omega⟩ : Fin n),Sum.inr (⟨3,by omega⟩ : Fin n)} := by
    unfold chord
    rw [minus_one_mk (by omega) (by omega),add_one_mk (by omega) (by omega)]
    rw [vertex_odd n 1 (by omega),vertex_odd n 2 (by omega)]
  have hₘ : chord n (⟨8+2*e,by omega⟩ : Fin (2*n))=
      {Sum.inr (⟨e+4,by omega⟩ : Fin n),Sum.inr (⟨e+5,he⟩ : Fin n)} := by
    unfold chord
    rw [minus_one_mk (by omega) (by omega),add_one_mk (by omega) (by omega)]
    have hsub : 8+2*e-1=2*(e+3)+1 := by omega
    have hadd : 8+2*e+1=2*(e+4)+1 := by omega
    simp only [hsub,hadd]
    rw [vertex_odd n (e+3) (by omega),vertex_odd n (e+4) he]
  simp only [CyclicMarkerRigidity.markers,Finset.image_insert,Finset.image_singleton,
    h₁,h₄,hₘ,markerPairs]

end TuranUniversality.StructuralThree.AlternatingCycleCoordinates
