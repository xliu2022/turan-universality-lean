module

public import TuranUniversality.StructuralThree.PhaseRelations

@[expose] public section

/-! # A complete actual phase component has exactly four vertices

Starting with an arbitrary finite system of partial matchings, completeness
at a payload vertex and the two local phase rules force exactly one seed and
two ports. The third matching is one of the two possible perfect matchings.
The four vertices and the component size are conclusions, not input data.
-/

namespace TuranUniversality.StructuralThree.PhaseCompletion

open PhaseRelations

universe u
variable {Data : Type u} [DecidableEq Data]

/-- Every port in a complete anchored component is one of the payload's
two actual J/F partners. Its opposite-type neighbour identifies the anchor. -/
theorem port_eq_or (A : System Data) (p b₀ b₁ : Data)
    (hp : p ∈ A.payload) (hclosed : A.ClosedAt p)
    (hj : (p, b₀) ∈ A.J.pairs) (hf : (p, b₁) ∈ A.F.pairs)
    (b : Data) (hb : b ∈ A.Y) (hconn : A.Connected p b) : b = b₀ ∨ b = b₁ := by
  obtain ⟨u, hu⟩ := ((hclosed b hconn).2 hb).1
  obtain ⟨v, hv⟩ := ((hclosed b hconn).2 hb).2.1
  by_cases hup : u ∈ A.payload
  · have heq : p = u := A.anchor p u b₀ b hp hup hj hu
    subst u
    exact Or.inl (pair_left_unique A.J hu hj)
  · have hvp : v ∈ A.payload := by
      by_contra hvp
      exact hup ((A.opposite u v b hu hv).mpr hvp)
    have hvc : A.Connected p v := hconn.trans (A.connected_symm (A.connected_of_F hv))
    obtain ⟨d, hd⟩ := ((hclosed v hvc).1 (A.F.left_mem _ hv)).1
    have heq : p = v := A.anchor p v b₀ d hp hvp hj hd
    subst v
    exact Or.inr (pair_left_unique A.F hv hf)

/-- The two opposite matchings force one actual four-cycle. -/
theorem exists_rectangle (A : System Data) (p : Data)
    (hp : p ∈ A.payload) (hclosed : A.ClosedAt p) :
    ∃ c b₀ b₁ : Data,
      c ∈ A.seeds ∧ b₀ ∈ A.Y ∧ b₁ ∈ A.Y ∧ b₀ ≠ b₁ ∧
      (p, b₀) ∈ A.J.pairs ∧ (c, b₁) ∈ A.J.pairs ∧
      (p, b₁) ∈ A.F.pairs ∧ (c, b₀) ∈ A.F.pairs ∧ A.Connected p c := by
  have hpc := (hclosed p (A.connected_refl p)).1 (A.payload_subset hp)
  obtain ⟨b₀, hj⟩ := hpc.1
  obtain ⟨b₁, hf⟩ := hpc.2.1
  have hb₀ : b₀ ∈ A.Y := A.J.right_mem _ hj
  have hb₁ : b₁ ∈ A.Y := A.F.right_mem _ hf
  have hne : b₀ ≠ b₁ := by
    intro heq
    subst b₁
    exact A.no_common_JF hj hf
  have hconn₀ := A.connected_of_J hj
  obtain ⟨c, hcf⟩ := ((hclosed b₀ hconn₀).2 hb₀).2.1
  have hcx : c ∈ A.X := A.F.left_mem _ hcf
  have hcn : c ∉ A.payload := (A.opposite p c b₀ hj hcf).mp hp
  have hconnc : A.Connected p c := hconn₀.trans (A.connected_symm (A.connected_of_F hcf))
  obtain ⟨b₂, hcj⟩ := ((hclosed c hconnc).1 hcx).1
  have hb₂ : b₂ ∈ A.Y := A.J.right_mem _ hcj
  have hconn₂ : A.Connected p b₂ := hconnc.trans (A.connected_of_J hcj)
  have hcb : (c, b₁) ∈ A.J.pairs := by
    rcases port_eq_or A p b₀ b₁ hp hclosed hj hf b₂ hb₂ hconn₂ with heq | heq
    · subst b₂
      have hcp : c = p := pair_right_unique A.J hcj hj
      exact False.elim (hcn (hcp ▸ hp))
    · exact heq ▸ hcj
  exact ⟨c, b₀, b₁, Finset.mem_sdiff.mpr ⟨hcx, hcn⟩,
    hb₀, hb₁, hne, hj, hcb, hf, hcf, hconnc⟩

/-- All vertices of the actual component are the four forced positions. -/
theorem connected_iff_four (A : System Data) (p c b₀ b₁ : Data)
    (hp : p ∈ A.payload) (hclosed : A.ClosedAt p)
    (hj : (p, b₀) ∈ A.J.pairs) (hcj : (c, b₁) ∈ A.J.pairs)
    (hf : (p, b₁) ∈ A.F.pairs) (hcf : (c, b₀) ∈ A.F.pairs)
    (z : Data) : A.Connected p z ↔ z = p ∨ z = c ∨ z = b₀ ∨ z = b₁ := by
  constructor
  · intro hz
    rcases A.connected_mem (A.payload_subset hp) hz with hzx | hzy
    · obtain ⟨b, hzb⟩ := ((hclosed z hz).1 hzx).1
      have hbc : A.Connected p b := hz.trans (A.connected_of_J hzb)
      rcases port_eq_or A p b₀ b₁ hp hclosed hj hf b (A.J.right_mem _ hzb) hbc with hb | hb
      · subst b
        exact Or.inl (pair_right_unique A.J hzb hj)
      · subst b
        exact Or.inr (Or.inl (pair_right_unique A.J hzb hcj))
    · rcases port_eq_or A p b₀ b₁ hp hclosed hj hf z hzy hz with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  · rintro (rfl | rfl | rfl | rfl)
    · exact .refl
    · exact (A.connected_of_J hj).trans (A.connected_symm (A.connected_of_F hcf))
    · exact A.connected_of_J hj
    · exact A.connected_of_F hf

/-- The third actual matching must choose one of the two cross pairings. -/
theorem third_matching_dichotomy (A : System Data) (p c b₀ b₁ : Data)
    (hp : p ∈ A.payload) (hc : c ∈ A.seeds) (hclosed : A.ClosedAt p)
    (hj : (p, b₀) ∈ A.J.pairs) (hcj : (c, b₁) ∈ A.J.pairs)
    (hf : (p, b₁) ∈ A.F.pairs) (hcf : (c, b₀) ∈ A.F.pairs) :
    ((p, b₀) ∈ A.G.pairs ∧ (c, b₁) ∈ A.G.pairs) ∨
      ((p, b₁) ∈ A.G.pairs ∧ (c, b₀) ∈ A.G.pairs) := by
  have hcx := (Finset.mem_sdiff.mp hc).1
  have hcn := (Finset.mem_sdiff.mp hc).2
  have hpc : p ≠ c := fun heq => hcn (heq ▸ hp)
  have hconnc := (A.connected_of_J hj).trans (A.connected_symm (A.connected_of_F hcf))
  obtain ⟨b, hpb⟩ := ((hclosed p (A.connected_refl p)).1 (A.payload_subset hp)).2.2
  obtain ⟨d, hcd⟩ := ((hclosed c hconnc).1 hcx).2.2
  have hb := port_eq_or A p b₀ b₁ hp hclosed hj hf b (A.G.right_mem _ hpb)
    (A.connected_of_G hpb)
  have hd := port_eq_or A p b₀ b₁ hp hclosed hj hf d (A.G.right_mem _ hcd)
    (hconnc.trans (A.connected_of_G hcd))
  rcases hb with rfl | rfl <;> rcases hd with rfl | rfl
  · exact False.elim (hpc (pair_right_unique A.G hpb hcd))
  · exact Or.inl ⟨hpb, hcd⟩
  · exact Or.inr ⟨hpb, hcd⟩
  · exact False.elim (hpc (pair_right_unique A.G hpb hcd))

/-- A certificate of the complete actual component. The vertex set and
the phase choice are both derived from the relation system. -/
structure Completion (A : System Data) (p c b₀ b₁ : Data) : Prop where
  payload_mem : p ∈ A.payload
  seed_mem : c ∈ A.seeds
  first_mem : b₀ ∈ A.Y
  second_mem : b₁ ∈ A.Y
  ports_ne : b₀ ≠ b₁
  J_payload : (p, b₀) ∈ A.J.pairs
  J_seed : (c, b₁) ∈ A.J.pairs
  F_payload : (p, b₁) ∈ A.F.pairs
  F_seed : (c, b₀) ∈ A.F.pairs
  component : ∀ z, A.Connected p z ↔ z = p ∨ z = c ∨ z = b₀ ∨ z = b₁
  phase : ((p, b₀) ∈ A.G.pairs ∧ (c, b₁) ∈ A.G.pairs) ∨
    ((p, b₁) ∈ A.G.pairs ∧ (c, b₀) ∈ A.G.pairs)

/-- A closed component containing one payload is exactly one of the
manuscript's two four-position phase templates. -/
theorem exists_completion (A : System Data) (p : Data)
    (hp : p ∈ A.payload) (hclosed : A.ClosedAt p) :
    ∃ c b₀ b₁, Completion A p c b₀ b₁ := by
  obtain ⟨c, b₀, b₁, hc, hb₀, hb₁, hne, hj, hcj, hf, hcf, _⟩ :=
    exists_rectangle A p hp hclosed
  exact ⟨c, b₀, b₁, hp, hc, hb₀, hb₁, hne, hj, hcj, hf, hcf,
    connected_iff_four A p c b₀ b₁ hp hclosed hj hcj hf hcf,
    third_matching_dichotomy A p c b₀ b₁ hp hc hclosed hj hcj hf hcf⟩

namespace Completion

variable {A : System Data} {p c b₀ b₁ : Data} (C : Completion A p c b₀ b₁)

include C

theorem payload_ne_seed : p ≠ c := by
  intro h
  exact (Finset.mem_sdiff.mp C.seed_mem).2 (h ▸ C.payload_mem)

theorem distinct : Function.Injective (![p, c, b₀, b₁] : Fin 4 → Data) := by
  have hpc := C.payload_ne_seed
  have hbb := C.ports_ne
  have hp₀ := A.source_ne_port (A.payload_subset C.payload_mem) C.first_mem
  have hp₁ := A.source_ne_port (A.payload_subset C.payload_mem) C.second_mem
  have hc₀ := A.source_ne_port (Finset.mem_sdiff.mp C.seed_mem).1 C.first_mem
  have hc₁ := A.source_ne_port (Finset.mem_sdiff.mp C.seed_mem).1 C.second_mem
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- The full actual component is represented by a four-element finite set. -/
theorem component_card : ({p, c, b₀, b₁} : Finset Data).card = 4 := by
  classical
  have him : ({p, c, b₀, b₁} : Finset Data) =
      Finset.univ.image (![p, c, b₀, b₁] : Fin 4 → Data) := by
    ext z
    simp [Fin.exists_fin_succ, eq_comm]
  rw [him, Finset.card_image_of_injective _ C.distinct]
  simp

end Completion
end TuranUniversality.StructuralThree.PhaseCompletion
