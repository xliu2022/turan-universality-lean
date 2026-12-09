module

public import TuranUniversality.StructuralThree.PhysicalScore

@[expose] public section

/-!
# Actual singleton declarations in the saturated typed model

With a positive number of roots, each missing perfect matching is nonempty.
Pairwise disjointness of those matchings makes a completed code exclude every
competing type. The declared type is therefore recovered from the graph's
actual root-pair link, rather than only supplied as a label.
-/

namespace TuranUniversality.StructuralThree

open Weighted

universe u v w t c

namespace TypedModel

variable {Roots : Type u} {Data : Type v} {Kinds : Type w}
  [DecidableEq Roots] [Fintype Roots] [DecidableEq Data] [Fintype Data]
  [Fintype Kinds]

omit [Fintype Kinds] in
@[simp] theorem rootLink (C : CodeSystem Roots Kinds) (kind : Data → Kinds)
    (L : Roots → Finset (Finset Data)) (hL : ∀ r p, p ∈ L r → p.card = 2)
    (J : RGraph Data 3) (d : Data) :
    (model C kind L hL J).rootLink d = codePairs C (kind d) := by
  exact LinkData.model_rootLink (links C kind L hL J) d

/-- Every prescribed type is the unique candidate of its actual completed code. -/
theorem declared (C : CodeSystem Roots Kinds) (kind : Data → Kinds)
    (L : Roots → Finset (Finset Data)) (hL : ∀ r p, p ∈ L r → p.card = 2)
    (J : RGraph Data 3) (hq : 0 < Fintype.card Roots) (d : Data) :
    C.Declared (model C kind L hL J) d (kind d) := by
  apply Finset.ext
  intro A
  rw [C.mem_candidates, rootLink, Finset.mem_singleton]
  constructor
  · intro hdisj
    by_contra hne
    have hcard := (C.missing A).card_cover
    have hroot : 0 < (Finset.univ : Finset Roots).card := by simpa using hq
    have hnonempty : (C.missing A).pairs.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp⟩ := hnonempty
    have hallowed : p ∈ codePairs C (kind d) :=
      Finset.mem_sdiff.mpr ⟨(C.missing A).subset_pairs hp,
        fun hp' => Finset.disjoint_left.mp
          (C.disjoint (kind d) A (fun h => hne h.symm)) hp' hp⟩
    exact Finset.disjoint_left.mp hdisj hallowed hp
  · rintro rfl
    exact Finset.sdiff_disjoint

theorem candidates_eq_singleton (C : CodeSystem Roots Kinds) (kind : Data → Kinds)
    (L : Roots → Finset (Finset Data)) (hL : ∀ r p, p ∈ L r → p.card = 2)
    (J : RGraph Data 3) (hq : 0 < Fintype.card Roots) (d : Data) :
    C.candidates (model C kind L hL J) d = {kind d} :=
  declared C kind L hL J hq d

end TypedModel

namespace SaturatedPresentation

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  {Data : Type t} {Components : Type c}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Data] [DecidableEq Data] [Fintype Components]
  {S : ScalarData Roots Kinds Modules}

/-- The saturated presentation's labels agree with actual singleton candidates. -/
theorem model_declared (P : SaturatedPresentation S Data Components)
    (hq : 0 < Fintype.card Roots) (d : Data) :
    S.codes.Declared P.model d (P.kind d) :=
  TypedModel.declared S.codes P.kind P.dataLink P.dataLink_uniform P.inner hq d

end SaturatedPresentation

end TuranUniversality.StructuralThree
