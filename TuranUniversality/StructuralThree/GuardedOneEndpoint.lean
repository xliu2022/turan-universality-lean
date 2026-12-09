module

public import TuranUniversality.StructuralThree.GuardedCore
public import TuranUniversality.StructuralThree.RandomClonePolynomial

@[expose] public section

/-!
# At most one inner endpoint in a fully guarded outer core

The manuscript fully guards each pair of data positions of an expanded
outer failure witness.  An outer host cannot cover a pair of inner
endpoints.  Consequently an outer-core homomorphism cannot place two
distinct core positions inside the inner endpoint set.  Private partners
of an inner-edge certificate are *not* core positions and are not required
to be injective.
-/

namespace TuranUniversality.StructuralThree.GuardedCore

universe u v
variable {C : Type u} {V : Type v}
  [DecidableEq C] [DecidableEq V] {r : ℕ}

/-- Two guarded core vertices cannot both enter an outer-independent
endpoint set.  In contrast, the private partners attached to a marked
inner endpoint are not subject to this conclusion. -/
theorem atMostOne_innerEndpoint (P : RGraph C r) (core : Finset C)
    (hcore : PairGuarded P core) (G : RGraph V r) (U : Finset V)
    (hU : RandomClone.AtMostOne G U) {f : C → V} (hf : P.IsHom G f)
    {a b : C} (ha : a ∈ core) (hb : b ∈ core)
    (hfa : f a ∈ U) (hfb : f b ∈ U) : a = b := by
  by_contra hne
  obtain ⟨e, he, hae, hbe⟩ := hcore a ha b hb hne
  have hfae : f a ∈ e.image f := Finset.mem_image.mpr ⟨a, hae, rfl⟩
  have hfbe : f b ∈ e.image f := Finset.mem_image.mpr ⟨b, hbe, rfl⟩
  have hsame : f a = f b := hU (e.image f) (hf e he)
    (f a) hfae hfa (f b) hfbe hfb
  exact hne (hf.injOn_edge he hae hbe hsame)

end TuranUniversality.StructuralThree.GuardedCore
