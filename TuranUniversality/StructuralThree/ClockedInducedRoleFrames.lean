module

public import TuranUniversality.StructuralThree.ClockedExtensionCutoff
public import TuranUniversality.Hypergraph.InducedMaps

@[expose] public section

/-! # Role frames on the actual deleted-vertex subtype

Frames and their prescribed roles transport along ordinary homomorphisms.
The bounded obstruction can consequently be synchronized by sampling only
inside the old induced graph; no incidence condition is imposed on the
new vertex or on isolated vertices.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedFixedParameters

open TuranUniversality.Computation RootedCanonicalClass

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

universe u v
variable {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W]

theorem Parameters.HasRoleFrame.map (p : Parameters)
    (G : RGraph V 3) (H : RGraph W 3)
    (θ : V → Option p.Roots) (σ : W → Option p.Roots) (S : Finset V)
    (hframe : p.HasRoleFrame G θ S) (g : V → W) (hg : G.IsHom H g)
    (hroles : ∀ y ∈ S, σ (g y) = θ y) :
    p.HasRoleFrame H σ (S.image g) := by
  obtain ⟨f,hf,hr,hd⟩ := hframe
  refine ⟨g ∘ f,hg.comp hf,?_,?_⟩
  · intro y hy r hyr
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    have hxrole : θ x = some r := (hroles x hx).symm.trans hyr
    rw [← Function.comp_update]
    exact hg.comp (hr x hx r hxrole)
  · intro y hy hyd r
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨s,he⟩ := hd x hx ((hroles x hx).symm.trans hyd) r
    refine ⟨s,?_⟩
    simpa only [Finset.image_insert,Finset.image_singleton,Function.comp_apply] using hg _ he

variable [Fintype V]

theorem Parameters.canonical_of_induced_roleFrames (p : Parameters) (β : BinaryWord)
    (G : RGraph V 3) (v : V)
    (σ : ↥(Finset.univ.erase v : Finset V) → Option p.Roots)
    (hfree : familyFree (RootedCanonicalFamily.family (p.rootedFamily β)
      (RootedCanonicalFamily.cutoff (p.rootedFamily β))) G)
    (hframe : ∀ S : Finset ↥(Finset.univ.erase v : Finset V), S.card ≤ p.roleWitnessSize β →
      p.HasRoleFrame (G.induced (Finset.univ.erase v)) σ S) :
    Canonical (p.rootedFamily β) G := by
  classical
  let D : Finset V := Finset.univ.erase v
  let θ : V → Option p.Roots := fun y => if h : y ∈ D then σ ⟨y,h⟩ else none
  apply p.canonical_of_actual_roleFrames β G v θ hfree
  intro S hvS hS
  let S' : Finset D := Finset.univ.filter (fun y => y.val ∈ S)
  have himage : S'.image Subtype.val = S := by
    ext y
    constructor
    · intro hy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp ha).2
    · intro hy
      have hyD : y ∈ D := Finset.mem_erase.mpr
        ⟨fun h => hvS (h ▸ hy),Finset.mem_univ _⟩
      exact Finset.mem_image.mpr ⟨⟨y,hyD⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩,rfl⟩
  have hS' : S'.card ≤ p.roleWitnessSize β := by
    have hc := Finset.card_image_of_injective S' (Subtype.val_injective (p := (· ∈ D)))
    rw [himage] at hc
    simpa only [hc] using hS
  have hroles : ∀ y ∈ S', θ y.val = σ y := by
    intro y _
    simp only [θ,dite_eq_left y.property]
    exact congrArg σ (Subtype.ext rfl)
  have h := (hframe S' hS').map p (G.induced D) G σ θ S' Subtype.val
    (G.induced_isEmbedding D).2 hroles
  simpa only [himage] using h

end TuranUniversality.StructuralThree.ClockedFixedParameters
