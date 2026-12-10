module

public import TuranUniversality.Effective.PrefixDiagramChecker

/-! # Exact semantics of the bounded numeric prefix-diagram checker -/

@[expose] public section

namespace TuranUniversality.Effective.PrefixDiagramChecker

open StructuralThree RootedPatternCodes ComputationalGrammar CausalWindowGrammar

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000

theorem take_eq_ofFn {K : Type*} {n m : ℕ} (ks : List K) (d : K)
    (hlen : ks.length = n+m) (labels : Fin (n+m) → K)
    (hlabels : ∀ i, ks.getD i.val d = labels i) :
    ks.take n = List.ofFn (fun i : Fin n => labels (Fin.castAdd m i)) := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi hj
    have hin : i < n := by simpa using hj
    have hil : i < ks.length := by omega
    simp only [List.getElem_take, List.getElem_ofFn]
    exact (List.getD_eq_getElem ks d hil).symm.trans (hlabels ⟨i, by omega⟩)

variable {Roots Kind Block : Type} [Fintype Roots] [DecidableEq Roots]
  [Fintype Kind] [DecidableEq Kind] [DecidableEq Block]

omit [Fintype Kind] [DecidableEq Block] in
theorem roles_prefix_cell (S : Schema Kind Block) (k : ℕ) (i : Fin (k+1)) :
    roles S (prefixWindow k) (cell i) = S.masters := by
  rw [roles, assignment_cell]
  simp [cellRoles]

omit [Fintype Kind] [DecidableEq Block] in
theorem roles_prefix_port (S : Schema Kind Block) (k : ℕ) (i : Fin k) :
    roles S (prefixWindow k) (hPort i) = S.horizontals := by
  simp only [roles, assignment_hPort]

omit [DecidableEq Block] in
theorem fits_iff (S : Schema Kind Block) (d : Kind) (k : ℕ) (ks : List Kind)
    (labels : Fin (slots k) → Kind) (hlabels : ∀ i, ks.getD i.val d = labels i) :
    Fits S d k ks ↔ labels ∈ assignments (roles S (prefixWindow k)) := by
  rw [mem_assignments]
  constructor
  · intro h i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · change labels (cell (h := k) (v := 0) j) ∈ roles S (prefixWindow k) (cell j)
      rw [roles_prefix_cell, ← hlabels (cell (h := k) (v := 0) j)]
      exact h.1 j.val j.isLt
    · change labels (hPort (n := k+1) (v := 0) j) ∈ roles S (prefixWindow k) (hPort j)
      rw [roles_prefix_port, ← hlabels (hPort (n := k+1) (v := 0) j)]
      exact h.2 j.val j.isLt
  · intro h
    constructor
    · intro i hi
      have hh := h (cell (⟨i, hi⟩ : Fin (k+1)))
      rw [roles_prefix_cell, ← hlabels] at hh
      exact hh
    · intro i hi
      have hh := h (hPort (⟨i, hi⟩ : Fin k))
      rw [roles_prefix_port, ← hlabels] at hh
      exact hh

omit [Fintype Roots] [Fintype Kind] [DecidableEq Kind] in
theorem edgesHold_prefix_iff {Data : Type*} [DecidableEq Data]
    (block : Roots → Block) (G : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block)
    (k : ℕ) (f : Fin (slots k) → Data) :
    CausalCommutationSemantics.EdgesHold block G (physicalEdges S (prefixWindow k)) f ↔
      ∀ j : Fin k,
        DecodedGuardedPatterns.Relation block G S.jc
          (f (cell (h := k) (v := 0) j.castSucc)) (f (hPort (n := k+1) (v := 0) j)) ∧
        DecodedGuardedPatterns.Relation block G S.rc
          (f (hPort (n := k+1) (v := 0) j)) (f (cell (h := k) (v := 0) j.succ)) := by
  constructor
  · intro h j
    constructor
    · exact h _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ _, Finset.mem_insert_self _ _⟩))
    · exact h _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩))
  · intro h e he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp he
      simp only [hEdges, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact (h j).1
      · exact (h j).2
    · obtain ⟨j, _, _⟩ := Finset.mem_biUnion.mp he
      exact Fin.elim0 j

section Host
variable (q : ℕ) (root : Roots → ℕ) (E : Kind → Finset (Finset Roots))
  (block : Roots → Block) (S : Schema Kind Block) (d : Kind) (k : ℕ) (c : Code)
  (G : RGraph (Roots ⊕ Fin c.1) 3)
  (htwo : ∀ r s a, Uniform.Edge 3 (ordinary q c) [root r,root s,q+a.val] ↔
    ({Sum.inl r,Sum.inl s,Sum.inr a} : Finset (Roots ⊕ Fin c.1)) ∈ G.edges)
  (hone : ∀ r a b, Uniform.Edge 3 (ordinary q c) [root r,q+a.val,q+b.val] ↔
    ({Sum.inl r,Sum.inr a,Sum.inr b} : Finset (Roots ⊕ Fin c.1)) ∈ G.edges)

include htwo in
omit [Fintype Roots] in
theorem declarations_iff (ks : List Kind) (xs : List ℕ)
    (labels : Fin (slots k) → Kind) (f : Fin (slots k) → Fin c.1)
    (hlabels : ∀ i, ks.getD i.val d = labels i)
    (hf : ∀ i, xs.getD i.val 0 = (f i).val) :
    Declarations q root E d k c ks xs ↔ ComputationalSemantics.Declarations E G labels f := by
  constructor
  · intro h i
    have hh := h i.val i.isLt
    rw [hlabels i, hf i] at hh
    exact (RootedFiniteChecks.declared_iff q root E c G htwo (f i) (labels i)).mp hh
  · intro h i hi
    rw [hlabels ⟨i, hi⟩, hf ⟨i, hi⟩]
    exact (RootedFiniteChecks.declared_iff q root E c G htwo (f ⟨i, hi⟩)
      (labels ⟨i, hi⟩)).mpr (h ⟨i, hi⟩)

include hone in
omit [Fintype Roots] in
theorem guard_iff (xs : List ℕ) (f : Fin (slots k) → Fin c.1)
    (hf : ∀ i, xs.getD i.val 0 = (f i).val) :
    Guard q root k c xs ↔ DecodedIdentifications.WeakCoreGuarded G f := by
  constructor
  · intro h i j hij
    apply (RootedFiniteChecks.shadow_iff q root c G hone (f i) (f j)).mp
    rw [← hf i, ← hf j]
    apply h i.val i.isLt j.val j.isLt
    intro he
    apply hij
    apply Fin.ext
    rw [← hf i, ← hf j, he]
  · intro h i hi j hj hij
    rw [hf ⟨i, hi⟩, hf ⟨j, hj⟩]
    apply (RootedFiniteChecks.shadow_iff q root c G hone (f ⟨i, hi⟩) (f ⟨j, hj⟩)).mpr
    apply h
    intro he
    apply hij
    rw [hf ⟨i, hi⟩, hf ⟨j, hj⟩, he]

include hone in
omit [Fintype Roots] [Fintype Kind] [DecidableEq Kind] in
theorem edges_iff (xs : List ℕ) (f : Fin (slots k) → Fin c.1)
    (hf : ∀ i, xs.getD i.val 0 = (f i).val) :
    Edges q root block S k c xs ↔
      CausalCommutationSemantics.EdgesHold block G (physicalEdges S (prefixWindow k)) f := by
  rw [edgesHold_prefix_iff]
  have hcell (j : Fin k) : xs.getD j.val 0 =
      (f (cell (h := k) (v := 0) j.castSucc)).val := by
    simpa only [cell, Fin.val_castAdd, Fin.val_castSucc] using
      hf (cell (h := k) (v := 0) j.castSucc)
  have hport (j : Fin k) : xs.getD (k+1+j.val) 0 =
      (f (hPort (n := k+1) (v := 0) j)).val := by
    simpa only [hPort, Fin.val_natAdd, Fin.val_castAdd] using
      hf (hPort (n := k+1) (v := 0) j)
  have hnext (j : Fin k) : xs.getD (j.val+1) 0 =
      (f (cell (h := k) (v := 0) j.succ)).val := by
    simpa only [cell, Fin.val_castAdd, Fin.val_succ] using
      hf (cell (h := k) (v := 0) j.succ)
  constructor
  · intro h j
    have hh := h j.val j.isLt
    rw [hcell j, hport j, hnext j] at hh
    exact ⟨(RootedFiniteChecks.relation_iff q root block c G hone _ _ _).mp hh.1,
      (RootedFiniteChecks.relation_iff q root block c G hone _ _ _).mp hh.2⟩
  · intro h j hj
    let i : Fin k := ⟨j, hj⟩
    change RootedFiniteChecks.Relation q root block c S.jc (xs.getD i.val 0)
      (xs.getD (k+1+i.val) 0) ∧ RootedFiniteChecks.Relation q root block c S.rc
      (xs.getD (k+1+i.val) 0) (xs.getD (i.val+1) 0)
    rw [hcell i, hport i, hnext i]
    exact ⟨(RootedFiniteChecks.relation_iff q root block c G hone _ _ _).mpr (h i).1,
      (RootedFiniteChecks.relation_iff q root block c G hone _ _ _).mpr (h i).2⟩

include htwo hone in
omit [Fintype Roots] in
theorem law_iff (allowedWords : List (List Kind)) (allowed : Finset (Fin (k+1) → Kind))
    (hallowed : ∀ w : Fin (k+1) → Kind, List.ofFn w ∈ allowedWords ↔ w ∈ allowed) :
    Law q root E block S d k allowedWords c ↔
      CausalWindowSemantics.TableLaw E block G S (prefixWindow k) allowed := by
  classical
  let : Primcodable Kind :=
    Primcodable.ofEquiv (Fin (Fintype.card Kind)) (Fintype.equivFin _)
  constructor
  · intro h labels hl f hd hg he
    let ks := List.ofFn labels
    let xs := List.ofFn fun i => (f i).val
    have hkrep (i) : ks.getD i.val d = labels i := ClockedPrefixCodes.getD_ofFn labels d i
    have hxrep (i) : xs.getD i.val 0 = (f i).val :=
      ClockedPrefixCodes.getD_ofFn (fun i => (f i).val) 0 i
    have hks : ks ∈ allWords (Finset.univ : Finset Kind).toList (slots k) := by
      rw [mem_allWords]
      exact ⟨List.length_ofFn, by simp⟩
    have hxs : xs ∈ Uniform.assignments (slots k, []) c := by
      rw [Uniform.assignments, mem_allWords]
      refine ⟨List.length_ofFn, ?_⟩
      intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact List.mem_range.mpr (f i).isLt
    have hout := h ks hks xs hxs ((fits_iff S d k ks labels hkrep).mpr hl)
      ((declarations_iff q root E d k c G htwo ks xs labels f hkrep hxrep).mpr hd)
      ((guard_iff q root k c G hone xs f hxrep).mpr hg)
      ((edges_iff q root block S k c G hone xs f hxrep).mpr he)
    have ht := take_eq_ofFn ks d (n := k+1) (m := k) List.length_ofFn labels hkrep
    rw [ht] at hout
    exact (hallowed _).mp hout
  · intro h ks hks xs hxs hfit hdecl hguard hedge
    let labels : Fin (slots k) → Kind := fun i => ks.getD i.val d
    let f := Uniform.assignmentMap (slots k, []) c xs hxs
    have hkrep (i) : ks.getD i.val d = labels i := rfl
    have hxrep (i) : xs.getD i.val 0 = (f i).val := rfl
    have hout := h labels ((fits_iff S d k ks labels hkrep).mp hfit) f
      ((declarations_iff q root E d k c G htwo ks xs labels f hkrep hxrep).mp hdecl)
      ((guard_iff q root k c G hone xs f hxrep).mp hguard)
      ((edges_iff q root block S k c G hone xs f hxrep).mp hedge)
    have hlen : ks.length = slots k := (mem_allWords _ _ _).mp hks |>.1
    rw [take_eq_ofFn ks d hlen labels hkrep]
    exact (hallowed _).mpr hout
end Host

end TuranUniversality.Effective.PrefixDiagramChecker
