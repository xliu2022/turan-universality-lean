module

public import TuranUniversality.StructuralThree.MacroRegion

@[expose] public section

/-!
# A rational affine chart for the actual block-constant mass hyperplane

There is one free coordinate for each actual nonempty root block and one for
each type other than a distinguished type. Root coordinates are copied to the
vertices of their blocks; the distinguished type is recovered from total mass.
All formulas work over any commutative ring and use only integer coefficients.
The direction map is injective, so this chart has no redundant coordinates.
-/

namespace TuranUniversality.StructuralThree.MacroAffineChart

open scoped BigOperators

universe u v w k

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [DecidableEq Kinds] [DecidableEq Modules]

abbrev RootIndex (S : ScalarData Roots Kinds Modules) :=
  {b : Option Modules // (S.rootFiber b).Nonempty}

abbrev OtherKinds (A₀ : Kinds) := {A : Kinds // A ≠ A₀}

abbrev Coord (S : ScalarData Roots Kinds Modules) (A₀ : Kinds) :=
  RootIndex S ⊕ OtherKinds A₀

def blockIndex (S : ScalarData Roots Kinds Modules) (i : Roots) : RootIndex S :=
  ⟨S.rootBlock i, ⟨i, (S.mem_rootFiber _ _).mpr rfl⟩⟩

noncomputable def representative (S : ScalarData Roots Kinds Modules) (b : RootIndex S) : Roots :=
  b.property.choose

theorem representative_mem (S : ScalarData Roots Kinds Modules) (b : RootIndex S) :
    representative S b ∈ S.rootFiber b.val := b.property.choose_spec

@[simp] theorem blockIndex_representative (S : ScalarData Roots Kinds Modules) (b : RootIndex S) :
    blockIndex S (representative S b) = b := by
  apply Subtype.ext
  exact (S.mem_rootFiber _ _).mp (representative_mem S b)

noncomputable def encode (S : ScalarData Roots Kinds Modules) (A₀ : Kinds)
    {K : Type k} (p : Roots ⊕ Kinds → K) : Coord S A₀ → K
  | .inl b => p (.inl (representative S b))
  | .inr A => p (.inr A.val)

variable [Fintype Kinds]
variable {K : Type k} [CommRing K]

/-- Summing copied root values explicitly makes every coefficient an integer;
the multiplicity of a block coordinate is its actual fiber cardinality. -/
def decodeWithMass (S : ScalarData Roots Kinds Modules) (A₀ : Kinds)
    (c : K) (x : Coord S A₀ → K) : Roots ⊕ Kinds → K
  | .inl i => x (.inl (blockIndex S i))
  | .inr A => if h : A = A₀ then
      c - (∑ i, x (.inl (blockIndex S i))) - ∑ B : OtherKinds A₀, x (.inr B)
    else x (.inr ⟨A, h⟩)

def decode (S : ScalarData Roots Kinds Modules) (A₀ : Kinds)
    (x : Coord S A₀ → K) : Roots ⊕ Kinds → K := decodeWithMass S A₀ 1 x

def direction (S : ScalarData Roots Kinds Modules) (A₀ : Kinds)
    (d : Coord S A₀ → K) : Roots ⊕ Kinds → K := decodeWithMass S A₀ 0 d

theorem map_decodeWithMass (S : ScalarData Roots Kinds Modules) (A₀ : Kinds)
    {K' : Type*} [CommRing K'] (f : K →+* K') (c : K) (x : Coord S A₀ → K) :
    (fun a => f (decodeWithMass S A₀ c x a)) =
      decodeWithMass S A₀ (f c) (fun i => f (x i)) := by
  funext a
  cases a with
  | inl i => rfl
  | inr A =>
    by_cases h : A = A₀
    · simp only [decodeWithMass, dite_eq_left h, map_sub, map_sum]
    · simp only [decodeWithMass, dite_eq_right h]

theorem map_decode (S : ScalarData Roots Kinds Modules) (A₀ : Kinds)
    {K' : Type*} [CommRing K'] (f : K →+* K') (x : Coord S A₀ → K) :
    (fun a => f (decode S A₀ x a)) = decode S A₀ (fun i => f (x i)) := by
  simpa only [decode, map_one] using map_decodeWithMass S A₀ f (1 : K) x

theorem decodeWithMass_blockConstant (S : ScalarData Roots Kinds Modules) (A₀ : Kinds)
    (c : K) (x : Coord S A₀ → K) (i j : Roots) (hij : S.rootBlock i = S.rootBlock j) :
    decodeWithMass S A₀ c x (.inl i) = decodeWithMass S A₀ c x (.inl j) := by
  change x (.inl (blockIndex S i)) = x (.inl (blockIndex S j))
  rw [show blockIndex S i = blockIndex S j from Subtype.ext hij]

theorem decodeWithMass_sum (S : ScalarData Roots Kinds Modules) (A₀ : Kinds)
    (c : K) (x : Coord S A₀ → K) : (∑ a, decodeWithMass S A₀ c x a) = c := by
  rw [Fintype.sum_sum_type,
    Fintype.sum_eq_add_sum_subtype_ne (fun A => decodeWithMass S A₀ c x (.inr A)) A₀]
  have hother : (∑ B : OtherKinds A₀, decodeWithMass S A₀ c x (.inr B.val)) =
      ∑ B : OtherKinds A₀, x (.inr B) := by
    apply Finset.sum_congr rfl
    intro B _
    simp only [decodeWithMass, dite_eq_right B.property]
  rw [hother]
  simp only [decodeWithMass, dite_true]
  ring

@[simp] theorem encode_decodeWithMass (S : ScalarData Roots Kinds Modules) (A₀ : Kinds)
    (c : K) (x : Coord S A₀ → K) : encode S A₀ (decodeWithMass S A₀ c x) = x := by
  funext a
  cases a with
  | inl b => simp only [encode, decodeWithMass, blockIndex_representative]
  | inr A => simp only [encode, decodeWithMass, dite_eq_right A.property]

theorem decodeWithMass_encode (S : ScalarData Roots Kinds Modules) (A₀ : Kinds)
    (c : K) (p : Roots ⊕ Kinds → K) (hmass : (∑ a, p a) = c)
    (hblock : ∀ i j, S.rootBlock i = S.rootBlock j → p (.inl i) = p (.inl j)) :
    decodeWithMass S A₀ c (encode S A₀ p) = p := by
  have hr (i : Roots) : encode S A₀ p (.inl (blockIndex S i)) = p (.inl i) := by
    apply hblock
    exact (S.mem_rootFiber _ _).mp (representative_mem S (blockIndex S i))
  funext a
  cases a with
  | inl i => exact hr i
  | inr A =>
    by_cases hA : A = A₀
    · subst A
      rw [Fintype.sum_sum_type,
        Fintype.sum_eq_add_sum_subtype_ne (fun A => p (.inr A)) A₀] at hmass
      simp only [decodeWithMass, dite_true]
      simp_rw [hr]
      simp only [encode]
      linear_combination -hmass
    · simp only [decodeWithMass, dite_eq_right hA, encode]

@[simp] theorem encode_decode (S : ScalarData Roots Kinds Modules) (A₀ : Kinds)
    (x : Coord S A₀ → K) : encode S A₀ (decode S A₀ x) = x :=
  encode_decodeWithMass S A₀ 1 x

@[simp] theorem encode_direction (S : ScalarData Roots Kinds Modules) (A₀ : Kinds)
    (d : Coord S A₀ → K) : encode S A₀ (direction S A₀ d) = d :=
  encode_decodeWithMass S A₀ 0 d

theorem decode_injective (S : ScalarData Roots Kinds Modules) (A₀ : Kinds) :
    Function.Injective (decode S A₀ (K := K)) :=
  Function.LeftInverse.injective (encode_decode S A₀)

theorem direction_injective (S : ScalarData Roots Kinds Modules) (A₀ : Kinds) :
    Function.Injective (direction S A₀ (K := K)) :=
  Function.LeftInverse.injective (encode_direction S A₀)

@[simp] theorem direction_zero (S : ScalarData Roots Kinds Modules) (A₀ : Kinds) :
    direction S A₀ (0 : Coord S A₀ → K) = 0 := by
  funext a
  cases a with
  | inl i => rfl
  | inr A => by_cases h : A = A₀ <;> simp [direction, decodeWithMass, h]

theorem direction_eq_zero_iff (S : ScalarData Roots Kinds Modules) (A₀ : Kinds)
    (d : Coord S A₀ → K) : direction S A₀ d = 0 ↔ d = 0 := by
  rw [← direction_zero S A₀]
  exact (direction_injective S A₀).eq_iff

theorem direction_ne_zero_iff (S : ScalarData Roots Kinds Modules) (A₀ : Kinds)
    (d : Coord S A₀ → K) : direction S A₀ d ≠ 0 ↔ d ≠ 0 :=
  not_congr (direction_eq_zero_iff S A₀ d)

theorem direction_sum (S : ScalarData Roots Kinds Modules) (A₀ : Kinds)
    (d : Coord S A₀ → K) : (∑ a, direction S A₀ d a) = 0 :=
  decodeWithMass_sum S A₀ 0 d

theorem decode_affine (S : ScalarData Roots Kinds Modules) (A₀ : Kinds)
    (x d : Coord S A₀ → K) (t : K) :
    decode S A₀ (fun i => x i + t * d i) =
      fun a => decode S A₀ x a + t * direction S A₀ d a := by
  funext a
  cases a with
  | inl i => rfl
  | inr A =>
    by_cases h : A = A₀
    · simp only [decode, direction, decodeWithMass, dite_eq_left h,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    · simp only [decode, direction, decodeWithMass, dite_eq_right h]

theorem direction_add (S : ScalarData Roots Kinds Modules) (A₀ : Kinds)
    (d e : Coord S A₀ → K) : direction S A₀ (d + e) = direction S A₀ d + direction S A₀ e := by
  funext a
  cases a with
  | inl i => rfl
  | inr A =>
    by_cases h : A = A₀
    · simp only [direction, decodeWithMass, dite_eq_left h, Pi.add_apply, Finset.sum_add_distrib]
      ring
    · simp only [direction, decodeWithMass, dite_eq_right h, Pi.add_apply]

theorem direction_smul (S : ScalarData Roots Kinds Modules) (A₀ : Kinds)
    (t : K) (d : Coord S A₀ → K) : direction S A₀ (t • d) = t • direction S A₀ d := by
  funext a
  cases a with
  | inl i => rfl
  | inr A =>
    by_cases h : A = A₀
    · simp only [direction, decodeWithMass, dite_eq_left h, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      ring
    · simp only [direction, decodeWithMass, dite_eq_right h, Pi.smul_apply, smul_eq_mul]

def directionLinearMap (S : ScalarData Roots Kinds Modules) (A₀ : Kinds) :
    (Coord S A₀ → K) →ₗ[K] (Roots ⊕ Kinds → K) where
  toFun := direction S A₀
  map_add' := direction_add S A₀
  map_smul' := direction_smul S A₀

theorem decode_mem_affineDomain (S : ScalarData Roots Kinds Modules) (A₀ : Kinds)
    (x : Coord S A₀ → ℝ) : decode S A₀ x ∈ MacroRegion.affineDomain S :=
  ⟨decodeWithMass_sum S A₀ 1 x, decodeWithMass_blockConstant S A₀ 1 x⟩

theorem decode_encode (S : ScalarData Roots Kinds Modules) (A₀ : Kinds)
    (p : Roots ⊕ Kinds → ℝ) (hp : p ∈ MacroRegion.affineDomain S) :
    decode S A₀ (encode S A₀ p) = p :=
  decodeWithMass_encode S A₀ 1 p hp.1 hp.2

theorem direction_blockConstant (S : ScalarData Roots Kinds Modules) (A₀ : Kinds)
    (d : Coord S A₀ → ℝ) : S.BlockConstant (fun i => direction S A₀ d (.inl i)) :=
  decodeWithMass_blockConstant S A₀ 0 d

theorem direction_mass_zero (S : ScalarData Roots Kinds Modules) (A₀ : Kinds)
    (d : Coord S A₀ → ℝ) :
    rootMass (fun i => direction S A₀ d (.inl i)) +
      typeMass (fun A => direction S A₀ d (.inr A)) = 0 := by
  simpa only [rootMass, typeMass, Fintype.sum_sum_type] using direction_sum S A₀ d

theorem continuous_decode (S : ScalarData Roots Kinds Modules) (A₀ : Kinds) :
    Continuous (decode S A₀ (K := ℝ)) := by
  apply continuous_pi
  intro a
  cases a with
  | inl i => exact continuous_apply _
  | inr A =>
    by_cases h : A = A₀
    · simp only [decode, decodeWithMass, dite_eq_left h]
      fun_prop
    · simpa only [decode, decodeWithMass, dite_eq_right h] using
        (continuous_apply (Sum.inr (⟨A, h⟩ : OtherKinds A₀) : Coord S A₀))

end TuranUniversality.StructuralThree.MacroAffineChart
