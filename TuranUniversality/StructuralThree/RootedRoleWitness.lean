module

public import TuranUniversality.StructuralThree.RootedCanonicalPresentation

@[expose] public section

/-! # Bounded witnesses for failed collapsed root roles

A failed role assignment is witnessed either by one edge containing two
vertices of the same root class or by a genuine rooted forbidden graph.
Each edge of the latter is lifted to one original edge. Isolated forbidden
data positions are retained explicitly. The resulting obstruction persists
in every ordinary host with the same roles on this bounded vertex set.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.RootedRoleWitness

open RootedCanonicalPresentation RootedCanonicalClass
open scoped BigOperators

universe u v
variable {Roots : Type u} {V : Type v}
  [Fintype Roots] [DecidableEq Roots] [Fintype V] [DecidableEq V]

def vertexBound (F : Finset (RootedGraphPatterns.Packed Roots)) : ℕ :=
  3 + F.sup (fun A => A.1 + 3*A.2.edges.card)

def edgeBound (F : Finset (RootedGraphPatterns.Packed Roots)) : ℕ :=
  1 + F.sup (fun A => A.2.edges.card)

omit [Fintype Roots] [DecidableEq Roots] [Fintype V] [DecidableEq V] in
def eraseData (θ : V → Option Roots) : Roots ⊕ Data θ → Roots ⊕ V :=
  Sum.map id Subtype.val

omit [Fintype Roots] [DecidableEq Roots] [Fintype V] [DecidableEq V] in
theorem eraseData_injective (θ : V → Option Roots) : Function.Injective (eraseData θ) := by
  intro x y h
  cases x <;> cases y <;> simp_all [eraseData, Subtype.ext_iff]

omit [Fintype Roots] [DecidableEq Roots] [Fintype V] [DecidableEq V] in
theorem eraseData_collapse (θ : V → Option Roots) (x : V) :
    eraseData θ (collapse θ x) = (θ x).elim (Sum.inr x) Sum.inl := by
  cases h : θ x with
  | none =>
    rw [show collapse θ x = Sum.inr (⟨x,h⟩ : Data θ) from collapse_data θ ⟨x,h⟩]
    rfl
  | some r => rw [collapse_root θ x r h]; rfl

omit [Fintype Roots] [Fintype V] in
theorem image_transport {n : ℕ} (θ σ : V → Option Roots)
    (f : Fin n → Data θ) (g : Fin n → Data σ)
    (hfg : ∀ i, (g i).val = (f i).val)
    (a : Finset (Roots ⊕ Fin n)) (e : Finset V)
    (hroles : ∀ x ∈ e, σ x = θ x)
    (he : e.image (collapse θ) = a.image (Sum.map id f)) :
    e.image (collapse σ) = a.image (Sum.map id g) := by
  apply Finset.image_injective (eraseData_injective σ)
  calc
    (e.image (collapse σ)).image (eraseData σ) =
        (e.image (collapse θ)).image (eraseData θ) := by
      simp only [Finset.image_image]
      apply Finset.image_congr
      intro x hx
      simp only [Function.comp_apply, eraseData_collapse, hroles x hx]
    _ = (a.image (Sum.map id f)).image (eraseData θ) := by rw [he]
    _ = (a.image (Sum.map id g)).image (eraseData σ) := by
      simp only [Finset.image_image]
      apply Finset.image_congr
      intro x _
      cases x with
      | inl r => rfl
      | inr i => exact congrArg Sum.inr (hfg i).symm

omit [Fintype Roots] [Fintype V] in
/-- The witness is made from actual host edges and actual host vertices.
No local obstruction or bounded-role certificate is supplied as an input. -/
theorem failed_role_witness (F : Finset (RootedGraphPatterns.Packed Roots))
    (G : RGraph V 3) (θ : V → Option Roots) (hbad : ¬ Presents F G θ) :
    ∃ E : Finset (Finset V), ∃ S : Finset V,
      E ⊆ G.edges ∧ E.card ≤ edgeBound F ∧ S.card ≤ vertexBound F ∧
      (∀ e ∈ E, e ⊆ S) ∧
      ∀ (H : RGraph V 3) (σ : V → Option Roots),
        E ⊆ H.edges → (∀ x ∈ S, σ x = θ x) → ¬ Presents F H σ := by
  classical
  by_cases hind : RootClassesIndependent G θ
  · have hfree : ¬ RootedGraphPatterns.Free F (graph G θ) := by
      intro h
      exact hbad ⟨(collapse_hom_iff_rootClassesIndependent G θ).mpr hind,h⟩
    obtain ⟨A,hA,f,hf⟩ : ∃ A ∈ F, ∃ f : Fin A.1 → Data θ,
        A.2.IsHom (graph G θ) (Sum.map id f) := by
      simpa only [RootedGraphPatterns.Free, RootedGraphPatterns.Realizes,
        not_forall, exists_prop, Classical.not_not] using hfree
    have hpre (a : A.2.edges) : ∃ e ∈ G.edges,
        e.image (collapse θ) = a.val.image (Sum.map id f) :=
      ((mem_graph G θ _).mp (hf a.val a.property)).2
    choose pre hpre himage using hpre
    let E : Finset (Finset V) := Finset.univ.image pre
    let D : Finset V := Finset.univ.image (fun i => (f i).val)
    let U : Finset V := Finset.univ.biUnion pre
    let S : Finset V := D ∪ U
    have hES (a : A.2.edges) : pre a ⊆ S := by
      intro x hx
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hx⟩)
    have hfS (i : Fin A.1) : (f i).val ∈ S :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    have hEcard : E.card ≤ A.2.edges.card :=
      Finset.card_image_le.trans_eq (by simp)
    have hDcard : D.card ≤ A.1 := Finset.card_image_le.trans_eq (by simp)
    have hUcard : U.card ≤ 3*A.2.edges.card := by
      calc
        U.card ≤ ∑ a : A.2.edges, (pre a).card := Finset.card_biUnion_le
        _ = 3*A.2.edges.card := by simp_rw [G.uniform _ (hpre _)]; simp [Nat.mul_comm]
    refine ⟨E,S,?_,?_,?_,?_,?_⟩
    · intro e he
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
      exact hpre a
    · have h := Finset.le_sup (f := fun A : RootedGraphPatterns.Packed Roots => A.2.edges.card) hA
      unfold edgeBound
      omega
    · have hS : S.card ≤ A.1 + 3*A.2.edges.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add hDcard hUcard)
      have h := Finset.le_sup (f := fun A : RootedGraphPatterns.Packed Roots =>
        A.1 + 3*A.2.edges.card) hA
      unfold vertexBound
      omega
    · intro e he
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
      exact hES a
    · intro H σ hEH hroles hσ
      let g : Fin A.1 → Data σ := fun i => ⟨(f i).val,(hroles _ (hfS i)).trans (f i).property⟩
      apply hσ.free A hA
      refine ⟨g,?_⟩
      intro a ha
      have heH : pre ⟨a,ha⟩ ∈ H.edges :=
        hEH (Finset.mem_image.mpr ⟨⟨a,ha⟩,Finset.mem_univ _,rfl⟩)
      have heq := image_transport θ σ f g (fun _ => rfl) a (pre ⟨a,ha⟩)
        (fun x hx => hroles x (hES ⟨a,ha⟩ hx)) (himage ⟨a,ha⟩)
      exact heq ▸ hσ.hom _ heH
  · unfold RootClassesIndependent at hind
    push Not at hind
    obtain ⟨e,he,x,hx,y,hy,r,hxr,hyr,hxy⟩ := hind
    refine ⟨{e},e,?_,?_,?_,?_,?_⟩
    · simpa only [Finset.singleton_subset_iff] using he
    · simp [edgeBound]
    · rw [G.uniform e he]
      exact Nat.le_add_right _ _
    · simp
    · intro H σ hEH hroles hσ
      exact hxy (hσ.root_class_injective (hEH (Finset.mem_singleton_self _)) hx hy r
        ((hroles x hx).trans hxr) ((hroles y hy).trans hyr))

/-- If a new vertex cannot be assigned any root or data role, all failures
occur simultaneously on one uniformly bounded set of old vertices. -/
theorem all_roles_witness (F : Finset (RootedGraphPatterns.Packed Roots))
    (G : RGraph V 3) (v : V) (θ : V → Option Roots) (hbad : ¬ Canonical F G) :
    ∃ (E : Option Roots → Finset (Finset V)) (S : Finset V),
      v ∉ S ∧ S.card ≤ (Fintype.card Roots+1)*vertexBound F ∧
      (∀ a, E a ⊆ G.edges ∧ (E a).card ≤ edgeBound F ∧
        ∀ e ∈ E a, e ⊆ insert v S) ∧
      ∀ a (H : RGraph V 3) (σ : V → Option Roots),
        E a ⊆ H.edges → (∀ x ∈ insert v S, σ x = Function.update θ v a x) →
        ¬ Presents F H σ := by
  classical
  have hb (a : Option Roots) : ¬ Presents F G (Function.update θ v a) :=
    fun h => hbad h.canonical
  choose E W hEG hEcard hWcard hEW hfail using
    fun a => failed_role_witness F G (Function.update θ v a) (hb a)
  let S : Finset V := Finset.univ.biUnion (fun a => (W a).erase v)
  have hWS (a : Option Roots) : W a ⊆ insert v S := by
    intro x hx
    by_cases h : x = v
    · subst x; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨a,Finset.mem_univ _,Finset.mem_erase.mpr ⟨h,hx⟩⟩)
  refine ⟨E,S,?_,?_,?_,?_⟩
  · intro h
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp h
    exact Finset.notMem_erase _ _ ha
  · calc
      S.card ≤ ∑ a : Option Roots, ((W a).erase v).card := Finset.card_biUnion_le
      _ ≤ ∑ _a : Option Roots, vertexBound F := Finset.sum_le_sum
        (fun a _ => (Finset.card_erase_le).trans (hWcard a))
      _ = _ := by simp
  · intro a
    exact ⟨hEG a,hEcard a,fun e he => (hEW a e he).trans (hWS a)⟩
  · intro a H σ hEH hroles
    exact hfail a H σ hEH (fun x hx => hroles x (hWS a hx))

end TuranUniversality.StructuralThree.RootedRoleWitness
