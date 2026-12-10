module

public import TuranUniversality.Effective.RootedPatternCodes

@[expose] public section

/-! # Exact finite checks for supplied rooted forbidden patterns

All quantifiers in the numeric checker range over explicit finite lists. The
semantic equivalence uses the exact data subtype of a partial rooting, so it
also applies when a pattern has isolated data vertices or the host has none.
-/

namespace TuranUniversality.Effective.RootedPatternCodes

open StructuralThree

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

def DataAssignment (q : ℕ) (c : Code) (rs xs : List ℕ) : Prop :=
  ∀ i < c.1, Unassigned q rs (xs.getD i 0)

instance (q : ℕ) (c : Code) (rs xs : List ℕ) :
    Decidable (DataAssignment q c rs xs) := by
  unfold DataAssignment
  infer_instance

def mapVertex (q : ℕ) (rs xs : List ℕ) (i : ℕ) : ℕ :=
  if i < q then rs.getD i 0 else xs.getD (i - q) 0

def imageRow (q : ℕ) (rs xs w : List ℕ) : List ℕ := w.map (mapVertex q rs xs)

def EdgeAssignment (q : ℕ) (c g : Code) (rs xs : List ℕ) : Prop :=
  ∀ w ∈ Uniform.allRows 3 (q + c.1), Uniform.Edge 3 (ordinary q c) w →
    Uniform.Edge 3 g (imageRow q rs xs w)

instance (q : ℕ) (c g : Code) (rs xs : List ℕ) :
    Decidable (EdgeAssignment q c g rs xs) := by
  unfold EdgeAssignment
  infer_instance

def Realizes (q : ℕ) (c g : Code) (rs : List ℕ) : Prop :=
  ∃ xs ∈ Uniform.assignments c g, DataAssignment q c rs xs ∧ EdgeAssignment q c g rs xs

instance (q : ℕ) (c g : Code) (rs : List ℕ) : Decidable (Realizes q c g rs) := by
  unfold Realizes
  infer_instance

def Free (q : ℕ) (cs : List Code) (g : Code) (rs : List ℕ) : Prop :=
  ∀ c ∈ cs, ¬ Realizes q c g rs

instance (q : ℕ) (cs : List Code) (g : Code) (rs : List ℕ) :
    Decidable (Free q cs g rs) := by
  unfold Free
  infer_instance

def Admits (q : ℕ) (cs : List Code) (g : Code) : Prop :=
  ∃ rs ∈ rootWords q g.1, Valid q g.1 rs ∧ Free q cs g rs

instance (q : ℕ) (cs : List Code) (g : Code) : Decidable (Admits q cs g) := by
  unfold Admits
  infer_instance

def dataMap (q : ℕ) (c g : Code) (rs : List ℕ) (hr : Valid q g.1 rs)
    (xs : List ℕ) (hx : xs ∈ Uniform.assignments c g) (hd : DataAssignment q c rs xs) :
    Fin c.1 → PartialRootedPresentations.Data (rooting q g.1 rs hr) :=
  fun i => ⟨Uniform.assignmentMap c g xs hx i,
    (unassigned_iff q g.1 rs hr _).mp (hd i.val i.isLt)⟩

theorem value_dataMap (q : ℕ) (c g : Code) (rs : List ℕ) (hr : Valid q g.1 rs)
    (xs : List ℕ) (hx : xs ∈ Uniform.assignments c g) (hd : DataAssignment q c rs xs)
    (a : Fin q ⊕ Fin c.1) :
    value q g.1 rs hr (Sum.map id (dataMap q c g rs hr xs hx hd) a) =
      mapVertex q rs xs ((vertexEquiv q c.1) a).val := by
  cases a with
  | inl r =>
      change rs.getD r.val 0 = if r.val < q then rs.getD r.val 0 else xs.getD (r.val - q) 0
      simp [r.isLt]
  | inr d =>
      change xs.getD d.val 0 =
        if q + d.val < q then rs.getD (q + d.val) 0 else xs.getD (q + d.val - q) 0
      simp

/-- A row checker may target a rooted graph whose absent roots have a
sentinel value: validity of a target edge excludes those sentinel values. -/
theorem valued_hom_iff {W : Type*} [DecidableEq W]
    (c g : Uniform.Code) (H : RGraph W 3) (v : W → ℕ)
    (hH : ∀ (e : Finset W) (w : List ℕ), w.length = 3 → e.image v = w.toFinset →
      (Uniform.Edge 3 g w ↔ e ∈ H.edges))
    (f : Fin c.1 → W) (m : ℕ → ℕ) (hf : ∀ i, v (f i) = m i.val) :
    (∀ w ∈ Uniform.allRows 3 c.1, Uniform.Edge 3 c w →
      Uniform.Edge 3 g (w.map m)) ↔ (Uniform.decode 3 c).IsHom H f := by
  have him (e : Finset (Fin c.1)) (w : List ℕ)
      (hew : e.image Fin.val = w.toFinset) :
      (e.image f).image v = (w.map m).toFinset := by
    rw [Uniform.list_map_toFinset, ← hew, Finset.image_image, Finset.image_image]
    exact Finset.image_congr (fun i _ => hf i)
  constructor
  · intro h e he
    let w := e.toList.map Fin.val
    have hw : Uniform.Edge 3 c w := Uniform.edge_canonical 3 c e he
    have hew : e.image Fin.val = w.toFinset := by
      rw [Uniform.list_map_toFinset]
      simp
    exact (hH _ _ (by simp [hw.1.1]) (him e w hew)).mp
      (h w ((Uniform.mem_allRows _ _ _).mpr ⟨hw.1.1, hw.1.2.2⟩) hw)
  · intro h w _ hw
    let e := Uniform.rowSet c.1 w
    apply (hH _ _ (by simp [hw.1.1])
      (him e w (Uniform.rowSet_image _ _ hw.1.2.2))).mpr
    exact h e (Uniform.edge_rowSet _ _ _ hw)

theorem edgeAssignment_iff (q : ℕ) (c g : Code) (rs : List ℕ) (hr : Valid q g.1 rs)
    (xs : List ℕ) (hx : xs ∈ Uniform.assignments c g) (hd : DataAssignment q c rs xs) :
    EdgeAssignment q c g rs xs ↔
      (decode q c).IsHom
        (PartialRootedPresentations.graph (Uniform.decode 3 g) (rooting q g.1 rs hr))
        (Sum.map id (dataMap q c g rs hr xs hx hd)) := by
  let e := vertexEquiv q c.1
  let f : Fin q ⊕ Fin c.1 →
      Fin q ⊕ PartialRootedPresentations.Data (rooting q g.1 rs hr) :=
    Sum.map id (dataMap q c g rs hr xs hx hd)
  have h := valued_hom_iff (ordinary q c) g
    (PartialRootedPresentations.graph (Uniform.decode 3 g) (rooting q g.1 rs hr))
    (value q g.1 rs hr) (edge_iff q g rs hr) (f ∘ e.symm) (mapVertex q rs xs) (by
      intro i
      simpa only [Function.comp_apply, f, e, Equiv.apply_symm_apply] using
        value_dataMap q c g rs hr xs hx hd (e.symm i))
  change EdgeAssignment q c g rs xs ↔ (decode q c).IsHom _ f
  change EdgeAssignment q c g rs xs ↔ (Uniform.decode 3 (ordinary q c)).IsHom _
    (f ∘ e.symm) at h
  constructor
  · intro hh
    have hm := (h.mp hh).comp ((Uniform.decode 3 (ordinary q c)).pullback_isHom e.toEmbedding)
    change (decode q c).IsHom _ (fun x => f (e.symm (e x))) at hm
    simpa only [Equiv.symm_apply_apply] using hm
  · intro hh
    exact h.mpr (hh.comp ((Uniform.decode 3 (ordinary q c)).pullback_equiv_inverse e).isHom)

theorem realizes_iff (q : ℕ) (c g : Code) (rs : List ℕ) (hr : Valid q g.1 rs) :
    Realizes q c g rs ↔ RootedGraphPatterns.Realizes (packed q c)
      (PartialRootedPresentations.graph (Uniform.decode 3 g) (rooting q g.1 rs hr)) := by
  constructor
  · rintro ⟨xs, hx, hd, he⟩
    exact ⟨dataMap q c g rs hr xs hx hd,
      (edgeAssignment_iff q c g rs hr xs hx hd).mp he⟩
  · rintro ⟨f, hf⟩
    obtain ⟨xs, hx, hxs⟩ := Uniform.map_assignment c g (fun i => (f i).val)
    have hd : DataAssignment q c rs xs := by
      intro i hi
      have hval : xs.getD i 0 = (f ⟨i, hi⟩).val.val :=
        congrArg Fin.val (congrFun hxs ⟨i, hi⟩)
      rw [hval]
      exact (unassigned_iff q g.1 rs hr (f ⟨i, hi⟩).val).mpr (f ⟨i, hi⟩).property
    have hdf : dataMap q c g rs hr xs hx hd = f := by
      funext i
      apply Subtype.ext
      exact congrFun hxs i
    refine ⟨xs, hx, hd, (edgeAssignment_iff q c g rs hr xs hx hd).mpr ?_⟩
    rw [hdf]
    exact hf

theorem free_iff (q : ℕ) (cs : List Code) (g : Code) (rs : List ℕ)
    (hr : Valid q g.1 rs) :
    Free q cs g rs ↔ RootedGraphPatterns.Free (family q cs)
      (PartialRootedPresentations.graph (Uniform.decode 3 g) (rooting q g.1 rs hr)) := by
  constructor
  · intro h A hA
    obtain ⟨c, hc, rfl⟩ := (mem_family q cs A).mp hA
    exact fun hh => h c hc ((realizes_iff q c g rs hr).mpr hh)
  · intro h c hc hh
    exact h (packed q c) ((mem_family q cs _).mpr ⟨c, hc, rfl⟩)
      ((realizes_iff q c g rs hr).mp hh)

theorem admits_iff (q : ℕ) (cs : List Code) (g : Code) :
    Admits q cs g ↔ PartialRootedPresentations.Admits (family q cs) (Uniform.decode 3 g) := by
  rw [PartialRootedPresentations.admits_iff]
  constructor
  · rintro ⟨rs, _, hr, hf⟩
    exact ⟨rooting q g.1 rs hr, (free_iff q cs g rs hr).mp hf⟩
  · rintro ⟨μ, hμ⟩
    refine ⟨rootingWord μ, rootingWord_mem μ, rootingWord_valid μ,
      (free_iff q cs g (rootingWord μ) (rootingWord_valid μ)).mpr ?_⟩
    have heq := rooting_rootingWord μ
    rw [heq]
    exact hμ

end TuranUniversality.Effective.RootedPatternCodes
