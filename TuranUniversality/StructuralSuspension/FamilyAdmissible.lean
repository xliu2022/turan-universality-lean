module

public import TuranUniversality.Uniformity.Admissible
public import TuranUniversality.Density.FamilyBasic

@[expose] public section

/-! # Common-core suspensions with a finite forbidden family

The link is the existing actual three-uniform core link on the full
complement of the core. Isolated vertices are retained. A single common
core must work for every member of the input family; the definition is
not an intersection of single-forbidden admissibility predicates with
potentially different cores.
-/

namespace TuranUniversality.StructuralSuspension

universe u v
variable {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W]
  [Fintype V] [Fintype W] {r : ℕ}

/-- Edgeless graphs and actual common-core suspensions whose full data
link avoids every input graph as a homomorphic image. -/
def AdmissibleFamily (F : Finset (FiniteGraph 3)) (G : RGraph V r) : Prop :=
  G.edges = ∅ ∨ ∃ S : Finset V, G.IsCore S ∧ familyHomFree F (G.coreLink S)

instance (F : Finset (FiniteGraph 3)) (G : RGraph V r) :
    Decidable (AdmissibleFamily F G) := by
  unfold AdmissibleFamily
  infer_instance

theorem AdmissibleFamily.edgeless (F : Finset (FiniteGraph 3))
    (G : RGraph V r) (h : G.edges = ∅) : AdmissibleFamily F G := Or.inl h

/-- The entire finite-family common-core class is hereditary for ordinary
embeddings. The selected source core maps bijectively onto the target core. -/
theorem AdmissibleFamily.of_embedding {F : Finset (FiniteGraph 3)}
    {G : RGraph V r} {H : RGraph W r} {f : V → W}
    (hH : AdmissibleFamily F H) (hf : G.IsEmbedding H f) : AdmissibleFamily F G := by
  classical
  by_cases hG : G.edges = ∅
  · exact Or.inl hG
  obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hG
  rcases hH with hH | ⟨S, hS, hfree⟩
  · have h := hf.2 e₀ he₀
    rw [hH] at h
    exact False.elim (Finset.notMem_empty _ h)
  let T : Finset V := Finset.univ.filter (fun v => f v ∈ S)
  have hT (v : V) : v ∈ T ↔ f v ∈ S := by simp [T]
  have hTS : T.image f = S := by
    apply Finset.Subset.antisymm
    · intro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      exact (hT v).mp hv
    · intro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hS.subset _ (hf.2 _ he₀) hw)
      exact Finset.mem_image.mpr ⟨v, (hT v).mpr hw, rfl⟩
  have hcore : G.IsCore T := by
    refine ⟨?_, ?_⟩
    · have hc := congrArg Finset.card hTS
      rw [Finset.card_image_of_injective _ hf.1] at hc
      have := hS.card
      omega
    · intro e he v hv
      have hfv : f v ∈ e.image f := hS.subset _ (hf.2 e he) ((hT v).mp hv)
      simpa only [Finset.mem_image, hf.1.eq_iff, exists_eq_right] using hfv
  obtain ⟨g, hg, _⟩ := RGraph.coreLink_embedding hf hTS
  exact Or.inr ⟨T, hcore, familyHomFree_of_hom F _ _ hg.2 hfree⟩

theorem AdmissibleFamily.pullback {F : Finset (FiniteGraph 3)}
    {H : RGraph W r} (hH : AdmissibleFamily F H) (f : V ↪ W) :
    AdmissibleFamily F (H.pullback f) :=
  hH.of_embedding ⟨f.injective, H.pullback_isHom f⟩

theorem admissibleFamily_classMonotone (F : Finset (FiniteGraph 3)) (r : ℕ) :
    FiniteGraph.ClassMonotone (fun G : FiniteGraph r => AdmissibleFamily F G.2) := by
  rintro A G ⟨f, hf⟩ hG
  exact hG.of_embedding hf

end TuranUniversality.StructuralSuspension
