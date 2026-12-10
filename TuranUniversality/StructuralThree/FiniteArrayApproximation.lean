module

public import TuranUniversality.StructuralThree.FiniteArrayComparisons

@[expose] public section

/-! # Quantitative rigidity of independently sampled finite arrays

Type totals need hold only outside an event of probability `δT`, and the
prescribed row degrees only outside an event of probability `δD`. A single
type has mismatch probability at most `2 δT`; a single symmetric off-diagonal
entry has mismatch probability at most `3 δD`. For a fixed finite array all
types and entries agree with one actual sampled array except with probability
at most `2 |I| δT + 3 |Relation| |I|² δD`.

All probabilities are from the literal independent product law. The bound
is independent of the packet carrier sizes and of their smallest masses.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.FiniteArrayApproximation

open scoped BigOperators Classical
open FiniteArrayRigidity FiniteProductArrayLaw FiniteProductSwap
  FiniteArrayComparisons FiniteCoupling

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe i x u k e
variable {I : Type i} [Fintype I] [DecidableEq I]
  {X : Type x} {U : Type u} {Kind : Type k} [DecidableEq Kind] {Relation : Type e}

def typeCoupling (i : I) (k : Fin 2) (c d : Configuration I X U) : Configuration I X U :=
  if k = 0 then c else mix {i} ∅ c d

def relationCoupling (i j : I) (k : Fin 3) (c d : Configuration I X U) : Configuration I X U :=
  if k = 0 then c else if k = 1 then mix {j} {({i,j} : Finset I)} c d
    else mix {i,j} {({i,j} : Finset I)} c d

def entry (R : Relation → I → I → X → X → U → ℝ)
    (e : Relation) (i j : I) (c : Configuration I X U) : ℝ :=
  if i = j then 0 else R e i j (c.1 i) (c.1 j) (c.2 {i,j})

def arrayValue (type : I → X → Kind) (R : Relation → I → I → X → X → U → ℝ)
    (c : Configuration I X U) : (I → Kind) × (Relation → I → I → ℝ) :=
  (fun i => type i (c.1 i),fun e i j => entry R e i j c)

section Probability

variable [Fintype X] [Fintype U]
variable (μ : I → X → ℝ) (ν : Finset I → U → ℝ)
  (hμ : ∀ i,ProbabilityWeights (μ i)) (hν : ∀ s,ProbabilityWeights (ν s))

theorem typeCoupling_marginal (i : I) (k : Fin 2) (f : Configuration I X U → ℝ) :
    pairExpect (law μ ν hμ hν) (fun c d => f (typeCoupling i k c d)) =
      (law μ ν hμ hν).expect f := by
  fin_cases k
  · simpa [typeCoupling] using pairExpect_left (law μ ν hμ hν) f
  · simpa [typeCoupling] using mixed_expect μ ν hμ hν {i} ∅ f

theorem relationCoupling_marginal (i j : I) (k : Fin 3) (f : Configuration I X U → ℝ) :
    pairExpect (law μ ν hμ hν) (fun c d => f (relationCoupling i j k c d)) =
      (law μ ν hμ hν).expect f := by
  fin_cases k
  · simpa [relationCoupling] using pairExpect_left (law μ ν hμ hν) f
  · simpa [relationCoupling] using mixed_expect μ ν hμ hν {j} {({i,j} : Finset I)} f
  · simpa [relationCoupling] using mixed_expect μ ν hμ hν {i,j} {({i,j} : Finset I)} f

theorem type_pairMismatch_le (a : I → ℝ) (type : I → X → Kind) (y : Kind → ℝ)
    (i : I) (ha : 0 < a i) :
    pairMismatch (law μ ν hμ hν) (fun c => type i (c.1 i)) ≤
      2 * failure (law μ ν hμ hν) (TotalGood a type y) := by
  have h := pairMismatch_le_of_coupling (law μ ν hμ hν) (fun c => type i (c.1 i))
    (typeCoupling i) (fun _ => TotalGood a type y) (by
      intro c d hg
      exact two_total_configs a type y c d i ha
        (by simpa only [typeCoupling,ite_true,TotalGood] using hg 0)
        (by simpa [typeCoupling,TotalGood] using hg 1))
  have hm (k : Fin 2) := typeCoupling_marginal μ ν hμ hν i k (bad (TotalGood a type y))
  change ∀ k : Fin 2,pairExpect (law μ ν hμ hν)
    (fun c d => bad (TotalGood a type y) (typeCoupling i k c d)) =
      failure (law μ ν hμ hν) (TotalGood a type y) at hm
  simpa only [hm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using h

theorem relation_pairMismatch_le
    (R : Relation → I → I → X → X → U → ℝ) (degree : Relation → I → X → ℝ)
    (hsymm : ∀ e i j a b v,R e i j a b v = R e j i b a v)
    (e : Relation) (i j : I) (hij : i ≠ j) :
    pairMismatch (law μ ν hμ hν) (fun c => R e i j (c.1 i) (c.1 j) (c.2 {i,j})) ≤
      3 * failure (law μ ν hμ hν) (DegreeGood R degree) := by
  have h := pairMismatch_le_of_coupling (law μ ν hμ hν)
    (fun c => R e i j (c.1 i) (c.1 j) (c.2 {i,j}))
    (relationCoupling i j) (fun _ => DegreeGood R degree) (by
      intro c d hg
      exact three_degree_configs R degree hsymm c d e i j hij
        (by simpa only [relationCoupling,ite_true] using hg 0)
        (by simpa [relationCoupling] using hg 1)
        (by simpa [relationCoupling] using hg 2))
  have hm (k : Fin 3) := relationCoupling_marginal μ ν hμ hν i j k (bad (DegreeGood R degree))
  change ∀ k : Fin 3,pairExpect (law μ ν hμ hν)
    (fun c d => bad (DegreeGood R degree) (relationCoupling i j k c d)) =
      failure (law μ ν hμ hν) (DegreeGood R degree) at hm
  simpa only [hm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using h

theorem entry_pairMismatch_le
    (R : Relation → I → I → X → X → U → ℝ) (degree : Relation → I → X → ℝ)
    (hsymm : ∀ e i j a b v,R e i j a b v = R e j i b a v)
    (e : Relation) (i j : I) :
    pairMismatch (law μ ν hμ hν) (entry R e i j) ≤
      3 * failure (law μ ν hμ hν) (DegreeGood R degree) := by
  by_cases hij : i = j
  · simp only [entry,hij,ite_true,pairMismatch,pairExpect,FiniteLaw.expect_const]
    exact mul_nonneg (by norm_num) (failure_nonneg _ _)
  · have hf : entry R e i j = (fun c : Configuration I X U => R e i j (c.1 i) (c.1 j) (c.2 {i,j})) := by
      funext c
      exact ite_eq_right hij
    rw [hf]
    exact relation_pairMismatch_le μ ν hμ hν R degree hsymm e i j hij

theorem type_near_constant (a : I → ℝ) (type : I → X → Kind) (y : Kind → ℝ)
    (i : I) (ha : 0 < a i) :
    ∃ c,(law μ ν hμ hν).Leaf c ∧
      mismatch (law μ ν hμ hν) (fun d => type i (d.1 i)) (type i (c.1 i)) ≤
        2 * failure (law μ ν hμ hν) (TotalGood a type y) := by
  obtain ⟨c,hc,he⟩ := exists_reference (law μ ν hμ hν) (fun c => type i (c.1 i))
  exact ⟨c,hc,he.trans (type_pairMismatch_le μ ν hμ hν a type y i ha)⟩

theorem relation_near_constant
    (R : Relation → I → I → X → X → U → ℝ) (degree : Relation → I → X → ℝ)
    (hsymm : ∀ e i j a b v,R e i j a b v = R e j i b a v)
    (e : Relation) (i j : I) (hij : i ≠ j) :
    ∃ c,(law μ ν hμ hν).Leaf c ∧
      mismatch (law μ ν hμ hν) (fun d => R e i j (d.1 i) (d.1 j) (d.2 {i,j}))
        (R e i j (c.1 i) (c.1 j) (c.2 {i,j})) ≤
          3 * failure (law μ ν hμ hν) (DegreeGood R degree) := by
  obtain ⟨c,hc,he⟩ := exists_reference (law μ ν hμ hν)
    (fun c => R e i j (c.1 i) (c.1 j) (c.2 {i,j}))
  exact ⟨c,hc,he.trans (relation_pairMismatch_le μ ν hμ hν R degree hsymm e i j hij)⟩

section FiniteRelations

variable [Fintype Relation]

def errorBound (a : I → ℝ) (type : I → X → Kind) (y : Kind → ℝ)
    (R : Relation → I → I → X → X → U → ℝ) (degree : Relation → I → X → ℝ) : ℝ :=
  2 * Fintype.card I * failure (law μ ν hμ hν) (TotalGood a type y) +
    3 * Fintype.card Relation * (Fintype.card I : ℝ) ^ 2 *
      failure (law μ ν hμ hν) (DegreeGood R degree)

theorem array_pairMismatch_le
    (a : I → ℝ) (ha : ∀ i,0 < a i) (type : I → X → Kind) (y : Kind → ℝ)
    (R : Relation → I → I → X → X → U → ℝ) (degree : Relation → I → X → ℝ)
    (hsymm : ∀ e i j b c v,R e i j b c v = R e j i c b v) :
    pairMismatch (law μ ν hμ hν) (arrayValue type R) ≤
      errorBound μ ν hμ hν a type y R degree := by
  let L := law μ ν hμ hν
  let t := failure L (TotalGood a type y)
  let d := failure L (DegreeGood R degree)
  have ht : pairMismatch L (fun c i => type i (c.1 i)) ≤ (Fintype.card I : ℝ) * (2 * t) := by
    calc
      _ ≤ ∑ i,pairMismatch L (fun c => type i (c.1 i)) := pairMismatch_fun L _
      _ ≤ ∑ _i : I,2 * t := Finset.sum_le_sum fun i _ => type_pairMismatch_le μ ν hμ hν a type y i (ha i)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hj (e : Relation) (i : I) :
      pairMismatch L (fun c j => entry R e i j c) ≤ (Fintype.card I : ℝ) * (3 * d) := by
    calc
      _ ≤ ∑ j,pairMismatch L (entry R e i j) := pairMismatch_fun L _
      _ ≤ ∑ _j : I,3 * d := Finset.sum_le_sum fun j _ => entry_pairMismatch_le μ ν hμ hν R degree hsymm e i j
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hi (e : Relation) : pairMismatch L (fun c i j => entry R e i j c) ≤
      (Fintype.card I : ℝ) * ((Fintype.card I : ℝ) * (3 * d)) := by
    calc
      _ ≤ ∑ i,pairMismatch L (fun c j => entry R e i j c) := pairMismatch_fun L _
      _ ≤ ∑ _i : I,(Fintype.card I : ℝ) * (3 * d) := Finset.sum_le_sum fun i _ => hj e i
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have he : pairMismatch L (fun c e i j => entry R e i j c) ≤
      (Fintype.card Relation : ℝ) * ((Fintype.card I : ℝ) * ((Fintype.card I : ℝ) * (3 * d))) := by
    calc
      _ ≤ ∑ e,pairMismatch L (fun c i j => entry R e i j c) := pairMismatch_fun L _
      _ ≤ ∑ _e : Relation,(Fintype.card I : ℝ) * ((Fintype.card I : ℝ) * (3 * d)) :=
        Finset.sum_le_sum fun e _ => hi e
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  calc
    _ ≤ pairMismatch L (fun c i => type i (c.1 i)) + pairMismatch L (fun c e i j => entry R e i j c) :=
      pairMismatch_prod L _ _
    _ ≤ (Fintype.card I : ℝ) * (2 * t) +
        (Fintype.card Relation : ℝ) * ((Fintype.card I : ℝ) * ((Fintype.card I : ℝ) * (3 * d))) := add_le_add ht he
    _ = _ := by unfold errorBound; change _ = 2 * Fintype.card I * t + 3 * Fintype.card Relation * (Fintype.card I : ℝ) ^ 2 * d; ring

/-- The reference is one actual sampled array, so its types and all its
relation bits form a jointly consistent template. -/
theorem array_near_constant
    (a : I → ℝ) (ha : ∀ i,0 < a i) (type : I → X → Kind) (y : Kind → ℝ)
    (R : Relation → I → I → X → X → U → ℝ) (degree : Relation → I → X → ℝ)
    (hsymm : ∀ e i j b c v,R e i j b c v = R e j i c b v) :
    ∃ c,(law μ ν hμ hν).Leaf c ∧
      mismatch (law μ ν hμ hν) (arrayValue type R) (arrayValue type R c) ≤
        errorBound μ ν hμ hν a type y R degree := by
  obtain ⟨c,hc,he⟩ := exists_reference (law μ ν hμ hν) (arrayValue type R)
  exact ⟨c,hc,he.trans (array_pairMismatch_le μ ν hμ hν a ha type y R degree hsymm)⟩

/-- If an actual structural good event also has sufficiently high
probability, the single reference template may itself be chosen good. -/
theorem array_good_reference
    (a : I → ℝ) (ha : ∀ i,0 < a i) (type : I → X → Kind) (y : Kind → ℝ)
    (R : Relation → I → I → X → X → U → ℝ) (degree : Relation → I → X → ℝ)
    (hsymm : ∀ e i j b c v,R e i j b c v = R e j i c b v)
    (P : Configuration I X U → Prop)
    (hP : errorBound μ ν hμ hν a type y R degree + failure (law μ ν hμ hν) P < 1) :
    ∃ c,(law μ ν hμ hν).Leaf c ∧ P c ∧
      mismatch (law μ ν hμ hν) (arrayValue type R) (arrayValue type R c) ≤
        errorBound μ ν hμ hν a type y R degree :=
  exists_good_reference (law μ ν hμ hν) (arrayValue type R) P _
    (array_pairMismatch_le μ ν hμ hν a ha type y R degree hsymm) hP

end FiniteRelations
end Probability

end TuranUniversality.StructuralThree.FiniteArrayApproximation
