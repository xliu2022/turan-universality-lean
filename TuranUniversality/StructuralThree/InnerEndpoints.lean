module

public import TuranUniversality.StructuralThree.ProtectedRandomReduction

@[expose] public section

/-! # Actual inner endpoints and their edge certificates

The endpoint set is defined from the given finite inner graph itself. Every
endpoint has an incident actual edge, including endpoints whose incident edge
has zero weight. This is the finite edge-certificate interface; it does not
identify positive conditional degree in an infinite limit or establish the
guarded grammar's certificate and private-partner requirements.
-/

namespace TuranUniversality.StructuralThree.InnerEndpoints

universe u
variable {V : Type u} [DecidableEq V] {r : ℕ}

/-- The union of the actual inner edge sets. -/
def endpoints (J : RGraph V r) : Finset V := J.edges.biUnion id

@[simp] theorem mem_endpoints (J : RGraph V r) (v : V) :
    v ∈ endpoints J ↔ ∃ e ∈ J.edges, v ∈ e := by
  simp [endpoints]

theorem edge_subset_endpoints (J : RGraph V r) (e : Finset V) (he : e ∈ J.edges) :
    e ⊆ endpoints J := by
  intro v hv
  exact (mem_endpoints J v).mpr ⟨e, he, hv⟩

theorem endpoints_subset_iff (J : RGraph V r) (U : Finset V) :
    endpoints J ⊆ U ↔ ∀ e ∈ J.edges, e ⊆ U := by
  constructor
  · intro h e he
    exact (edge_subset_endpoints J e he).trans h
  · intro h v hv
    obtain ⟨e, he, hve⟩ := (mem_endpoints J v).mp hv
    exact h e he hve

theorem polynomial_zero_of_mass_zero (J : RGraph V r) (x : V → ℝ)
    (hx : ∀ v ∈ endpoints J, 0 ≤ x v) (hr : 0 < r)
    (ha : RandomClone.mass x (endpoints J) = 0) : J.edgePolynomial x = 0 :=
  edgePolynomial_eq_zero_of_innerMass_zero J (endpoints J)
    (edge_subset_endpoints J) x hx hr ha

theorem mass_pos_of_polynomial_pos (J : RGraph V r) (x : V → ℝ)
    (hx : ∀ v ∈ endpoints J, 0 ≤ x v) (hr : 0 < r)
    (hP : 0 < J.edgePolynomial x) : 0 < RandomClone.mass x (endpoints J) := by
  apply lt_of_le_of_ne (RandomClone.mass_nonneg x (endpoints J) hx)
  intro ha
  have hz := polynomial_zero_of_mass_zero J x hx hr ha.symm
  linarith

variable [Fintype V]

theorem mass_pos_of_coefficient_pos (J : RGraph V r) (x : V → ℝ)
    (hx : ∀ v ∈ endpoints J, 0 ≤ x v) (hr : 0 < r)
    (hκ : 0 < innerCoefficient J (endpoints J) x) :
    0 < RandomClone.mass x (endpoints J) := by
  apply lt_of_le_of_ne (RandomClone.mass_nonneg x (endpoints J) hx)
  intro ha
  have hz := innerCoefficient_eq_zero_of_innerMass_zero J (endpoints J)
    (edge_subset_endpoints J) x hx hr ha.symm
  linarith

end TuranUniversality.StructuralThree.InnerEndpoints

namespace TuranUniversality.StructuralThree.ProtectedRandomReduction

universe u
variable {V : Type u} [DecidableEq V] [Fintype V]

open InnerEndpoints

/-- Selecting from the graph-defined endpoint set supplies an actual inner
edge through the selected carrier in every terminal outcome. -/
theorem exists_certificate_for_endpoints (G J : RGraph V 3) (D : Finset V)
    (hJD : endpoints J ⊆ D) (hG : RandomClone.AtMostOne G (endpoints J))
    (x : V → ℝ) (hx : ProbabilityWeights x)
    (ha : 0 < RandomClone.mass x (endpoints J)) :
    ∃ C : Certificate G D (endpoints J) (innerCoefficient J (endpoints J) x) x,
      (ProtectedPayloadGraph.union G J).edgePolynomial x ≤
        C.law.expect (terminalScore G (innerCoefficient J (endpoints J) x)) ∧
      C.law.All (fun s => ∃ e ∈ J.edges, s.1 ∈ e) := by
  obtain ⟨C, hscore⟩ := exists_certificate_with_inner G J D (endpoints J)
    hJD hG (edge_subset_endpoints J) x hx ha
  exact ⟨C, hscore, C.origin.imp fun s hs => (mem_endpoints J s.1).mp hs.1⟩

/-- A positive actual normalized coefficient supplies the needed positive
endpoint mass; no global inner Lagrangian bound is required. -/
theorem exists_certificate_for_endpoints_of_positive_coefficient
    (G J : RGraph V 3) (D : Finset V)
    (hJD : endpoints J ⊆ D) (hG : RandomClone.AtMostOne G (endpoints J))
    (x : V → ℝ) (hx : ProbabilityWeights x)
    (hκ : 0 < innerCoefficient J (endpoints J) x) :
    ∃ C : Certificate G D (endpoints J) (innerCoefficient J (endpoints J) x) x,
      (ProtectedPayloadGraph.union G J).edgePolynomial x ≤
        C.law.expect (terminalScore G (innerCoefficient J (endpoints J) x)) ∧
      C.law.All (fun s => ∃ e ∈ J.edges, s.1 ∈ e) :=
  exists_certificate_for_endpoints G J D hJD hG x hx
    (mass_pos_of_coefficient_pos J x (fun v _ => hx.1 v) (by decide) hκ)

end TuranUniversality.StructuralThree.ProtectedRandomReduction
