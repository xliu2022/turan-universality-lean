module

public import TuranUniversality.Effective.UniformPrimrec
public import TuranUniversality.StructuralThree.PartialRootedPresentations
public import TuranUniversality.Hypergraph.Relabel

@[expose] public section

/-! # Numeric codes for the actual partial-rooted presentations

The first coordinate of a pattern code counts data positions; the root count
is a separate parameter. Partial rootings are words of length `q`, with the
ordinary vertex count as the unassigned sentinel. Data assignments are
explicitly required to avoid every assigned root vertex. This preserves an
empty data carrier and isolated forbidden data positions exactly.
-/

namespace TuranUniversality.Effective.RootedPatternCodes

open StructuralThree

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

abbrev Code := Uniform.Code

def ordinary (q : ℕ) (c : Code) : Uniform.Code := (q + c.1, c.2)

def vertexEquiv (q n : ℕ) : Fin q ⊕ Fin n ≃ Fin (q + n) := finSumFinEquiv

def decode (q : ℕ) (c : Code) : RGraph (Fin q ⊕ Fin c.1) 3 :=
  (Uniform.decode 3 (ordinary q c)).pullback (vertexEquiv q c.1).toEmbedding

def packed (q : ℕ) (c : Code) : RootedGraphPatterns.Packed (Fin q) := ⟨c.1, decode q c⟩

def family (q : ℕ) (cs : List Code) : Finset (RootedGraphPatterns.Packed (Fin q)) :=
  (cs.map (packed q)).toFinset

@[simp] theorem mem_family (q : ℕ) (cs : List Code)
    (A : RootedGraphPatterns.Packed (Fin q)) :
    A ∈ family q cs ↔ ∃ c ∈ cs, packed q c = A := by
  simp [family]

def rootWords (q n : ℕ) : List (List ℕ) := allWords (List.range (n + 1)) q

def Valid (q n : ℕ) (rs : List ℕ) : Prop :=
  ∀ i < q, ∀ j < q, rs.getD i 0 < n → rs.getD i 0 = rs.getD j 0 → i = j

instance (q n : ℕ) (rs : List ℕ) : Decidable (Valid q n rs) := by
  unfold Valid
  infer_instance

def rooting (q n : ℕ) (rs : List ℕ) (h : Valid q n rs) : Rooting (Fin q) (Fin n) :=
  ⟨fun r => if hr : rs.getD r.val 0 < n then some ⟨rs.getD r.val 0, hr⟩ else none, by
    intro a b x ha hb
    have inv (r : Fin q) (hr :
        (if hh : rs.getD r.val 0 < n then some ⟨rs.getD r.val 0, hh⟩ else none) =
          some x) : rs.getD r.val 0 = x.val := by
      split at hr
      next hh => exact congrArg Fin.val (Option.some.inj hr)
      next hh => cases hr
    exact Fin.ext (h a.val a.isLt b.val b.isLt
      (by rw [inv a ha]; exact x.isLt) ((inv a ha).trans (inv b hb).symm))⟩

@[simp] theorem rooting_some_iff (q n : ℕ) (rs : List ℕ) (h : Valid q n rs)
    (r : Fin q) (x : Fin n) :
    (rooting q n rs h).val r = some x ↔ rs.getD r.val 0 = x.val := by
  unfold rooting
  dsimp
  split
  next hr => simp only [Option.some.injEq, Fin.ext_iff]
  next hr =>
    constructor
    · intro hx; cases hx
    · intro hx
      exact False.elim (hr (hx ▸ x.isLt))

def rootingWord {q n : ℕ} (μ : Rooting (Fin q) (Fin n)) : List ℕ :=
  List.ofFn fun r : Fin q => (μ.val r).elim n Fin.val

@[simp] theorem rootingWord_getD {q n : ℕ} (μ : Rooting (Fin q) (Fin n))
    (r : Fin q) : (rootingWord μ).getD r.val 0 = (μ.val r).elim n Fin.val := by
  simp [rootingWord, List.getD_eq_getElem?_getD]

theorem rootingWord_mem {q n : ℕ} (μ : Rooting (Fin q) (Fin n)) :
    rootingWord μ ∈ rootWords q n := by
  apply (mem_allWords _ _ _).mpr
  refine ⟨by simp [rootingWord], ?_⟩
  intro a ha
  obtain ⟨r, rfl⟩ := List.mem_ofFn.mp ha
  apply List.mem_range.mpr
  cases hx : μ.val r with
  | none => simp
  | some x => simp

theorem rootingWord_valid {q n : ℕ} (μ : Rooting (Fin q) (Fin n)) :
    Valid q n (rootingWord μ) := by
  intro i hi j hj hlt heq
  have gi := rootingWord_getD μ ⟨i, hi⟩
  have gj := rootingWord_getD μ ⟨j, hj⟩
  rw [gi] at hlt heq
  rw [gj] at heq
  cases hμi : μ.val ⟨i, hi⟩ with
  | none => simp [hμi] at hlt
  | some x =>
      cases hμj : μ.val ⟨j, hj⟩ with
      | none => simp only [hμi, hμj, Option.elim_some, Option.elim_none] at heq
                exact False.elim (Nat.ne_of_lt x.isLt heq)
      | some y =>
          have hxy : x = y := Fin.ext (by simpa [hμi, hμj] using heq)
          exact congrArg Fin.val (μ.property ⟨i, hi⟩ ⟨j, hj⟩ x hμi
            (hμj.trans (congrArg some hxy.symm)))

theorem rooting_rootingWord {q n : ℕ} (μ : Rooting (Fin q) (Fin n)) :
    rooting q n (rootingWord μ) (rootingWord_valid μ) = μ := by
  apply Subtype.ext
  funext r
  cases hr : μ.val r with
  | some x =>
      apply (rooting_some_iff _ _ _ _ _ _).mpr
      rw [rootingWord_getD μ r, hr]
      rfl
  | none =>
      simp only [rooting, rootingWord_getD, hr, Option.elim_none, Nat.lt_irrefl,
        ↓reduceDIte]

/-- An ordinary vertex is data precisely when none of the root slots names it. -/
def Unassigned (q : ℕ) (rs : List ℕ) (i : ℕ) : Prop :=
  ∀ r < q, rs.getD r 0 ≠ i

instance (q : ℕ) (rs : List ℕ) (i : ℕ) : Decidable (Unassigned q rs i) := by
  unfold Unassigned
  infer_instance

theorem unassigned_iff (q n : ℕ) (rs : List ℕ) (h : Valid q n rs) (x : Fin n) :
    Unassigned q rs x.val ↔ x ∉ (rooting q n rs h).range := by
  simp only [Rooting.mem_range, rooting_some_iff, Unassigned]
  constructor
  · intro ha ⟨r, hr⟩
    exact ha r.val r.isLt hr
  · intro ha r hr heq
    exact ha ⟨⟨r, hr⟩, heq⟩

/-- Numeric values on the actual rooted carrier. Unassigned named roots can
have the sentinel value, but every vertex occurring in an edge is in range. -/
def value (q n : ℕ) (rs : List ℕ) (h : Valid q n rs) :
    Fin q ⊕ PartialRootedPresentations.Data (rooting q n rs h) → ℕ :=
  Sum.elim (fun r => rs.getD r.val 0) (fun d => d.val.val)

theorem value_encode (q n : ℕ) (rs : List ℕ) (h : Valid q n rs) (x : Fin n) :
    value q n rs h (PartialRootedPresentations.encode (rooting q n rs h) x) = x.val := by
  cases he : PartialRootedPresentations.encode (rooting q n rs h) x with
  | inl r =>
      exact (rooting_some_iff q n rs h r x).mp
        ((PartialRootedPresentations.encode_eq_root_iff _ x r).mp he)
  | inr d =>
      exact congrArg Fin.val ((PartialRootedPresentations.encode_eq_data_iff _ x d).mp he).symm

theorem encode_value (q n : ℕ) (rs : List ℕ) (h : Valid q n rs)
    (a : Fin q ⊕ PartialRootedPresentations.Data (rooting q n rs h))
    (ha : value q n rs h a < n) :
    PartialRootedPresentations.encode (rooting q n rs h) ⟨value q n rs h a, ha⟩ = a := by
  cases a with
  | inl r =>
      apply PartialRootedPresentations.encode_root
      exact (rooting_some_iff q n rs h r _).mpr rfl
  | inr d => exact PartialRootedPresentations.encode_data _ d

/-- The numeric edge test agrees with the exact partial-rooted graph,
including absent named roots and an empty actual data subtype. -/
theorem edge_iff (q : ℕ) (g : Uniform.Code) (rs : List ℕ) (h : Valid q g.1 rs)
    (e : Finset (Fin q ⊕ PartialRootedPresentations.Data (rooting q g.1 rs h)))
    (w : List ℕ) (hw : w.length = 3)
    (he : e.image (value q g.1 rs h) = w.toFinset) :
    Uniform.Edge 3 g w ↔
      e ∈ (PartialRootedPresentations.graph (Uniform.decode 3 g) (rooting q g.1 rs h)).edges := by
  constructor
  · intro hedge
    let d := Uniform.rowSet g.1 w
    have hd : d ∈ (Uniform.decode 3 g).edges := Uniform.edge_rowSet 3 g w hedge
    have hde : d.image (PartialRootedPresentations.encode (rooting q g.1 rs h)) = e := by
      ext a
      constructor
      · rintro ha
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        have hxw : x.val ∈ w := (Uniform.mem_rowSet _ _ _).mp hx
        have hxe : x.val ∈ e.image (value q g.1 rs h) := he.symm ▸ List.mem_toFinset.mpr hxw
        obtain ⟨b, hb, hbx⟩ := Finset.mem_image.mp hxe
        have hval : value q g.1 rs h b < g.1 := hbx ▸ x.isLt
        have hxx : (⟨value q g.1 rs h b, hval⟩ : Fin g.1) = x := Fin.ext hbx
        rw [← hxx, encode_value]
        exact hb
      · intro ha
        have hav : value q g.1 rs h a ∈ w := List.mem_toFinset.mp
          (he ▸ Finset.mem_image.mpr ⟨a, ha, rfl⟩)
        have halt := hedge.1.2.2 _ hav
        exact Finset.mem_image.mpr ⟨⟨value q g.1 rs h a, halt⟩,
          (Uniform.mem_rowSet _ _ _).mpr hav, encode_value _ _ _ _ _ halt⟩
    exact Finset.mem_image.mpr ⟨d, hd, hde⟩
  · intro hedge
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hedge
    apply (Uniform.edge_iff_of_image 3 g d w hw ?_).mpr hd
    rw [Finset.image_image] at he
    simpa only [Function.comp_def, value_encode] using he

end TuranUniversality.Effective.RootedPatternCodes
