module

public import TuranUniversality.StructuralThree.SaturatedPairEdges
public import TuranUniversality.StructuralThree.PhysicalIncidenceDegrees
public import TuranUniversality.StructuralThree.RootedDataEmbedding

@[expose] public section

/-! # Exact graph readback of named matching and time incidences

The seven sparse incidence arrays are obtained by testing opposite module
types and an actual root-block edge.  Nonempty named root blocks make this
readback an equivalence for every saturated presentation.  The entire
test is preserved under root-fixed embeddings of actual data vertices.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.SaturatedIncidenceReadback

open Weighted DecodedGuardedPatterns PhysicalIncidenceDegrees

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe u v w t c d
variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  {Data : Type t} {Components : Type c}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Data] [DecidableEq Data] [Fintype Components]
  {S : ScalarData Roots Kinds Modules}

def Opposite (M : ModuleData Kinds) (A B : Kinds) : Prop :=
  (A ∈ M.leftTypes ∧ B ∈ M.rightTypes) ∨ (B ∈ M.leftTypes ∧ A ∈ M.rightTypes)

omit [Fintype Kinds] in
theorem opposite_symm (M : ModuleData Kinds) (A B : Kinds) : Opposite M A B ↔ Opposite M B A :=
  or_comm

def readBit (S : ScalarData Roots Kinds Modules) (G : RGraph (Roots ⊕ Data) 3)
    (type : Data → Kinds) (e : Modules) (a b : Data) : ℝ := by
  classical
  exact if Opposite (S.modules e) (type a) (type b) ∧ Relation S.rootBlock G (some e) a b then 1 else 0

theorem oriented_iff (P : SaturatedPresentation S Data Components) (e : Modules)
    (hroot : ∃ r, S.rootBlock r = some e) (a b : Data) :
    (a,b) ∈ (P.relation e).incidence ↔
      P.kind a ∈ (S.modules e).leftTypes ∧ P.kind b ∈ (S.modules e).rightTypes ∧
        Relation S.rootBlock P.graph (some e) a b := by
  constructor
  · intro h
    have hm := Finset.mem_product.mp ((P.relation e).incidence_subset h)
    have ha : P.kind a ∈ (S.modules e).leftTypes := by simpa [ModuleData.leftVertices] using hm.1
    have hb : P.kind b ∈ (S.modules e).rightTypes := by simpa [ModuleData.rightVertices] using hm.2
    obtain ⟨r,hr⟩ := hroot
    exact ⟨ha,hb,r,hr,P.relation_pair_edge r e hr h⟩
  · rintro ⟨ha,hb,hr⟩
    exact P.relation_incidence e ha hb hr

theorem symmetric_iff (P : SaturatedPresentation S Data Components) (e : Modules)
    (hroot : ∃ r, S.rootBlock r = some e) (a b : Data) :
    Related (P.relation e).incidence a b ↔
      Opposite (S.modules e) (P.kind a) (P.kind b) ∧ Relation S.rootBlock P.graph (some e) a b := by
  constructor
  · intro h
    rcases h with h | h
    · have hh := (oriented_iff P e hroot a b).mp h
      exact ⟨Or.inl ⟨hh.1,hh.2.1⟩,hh.2.2⟩
    · have hh := (oriented_iff P e hroot b a).mp h
      exact ⟨Or.inr ⟨hh.1,hh.2.1⟩,DecodedMatchingRules.relation_symm _ _ _ hh.2.2⟩
  · rintro ⟨h,hr⟩
    rcases h with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · exact Or.inl ((oriented_iff P e hroot a b).mpr ⟨ha,hb,hr⟩)
    · exact Or.inr ((oriented_iff P e hroot b a).mpr
        ⟨hb,ha,DecodedMatchingRules.relation_symm _ _ _ hr⟩)

theorem readBit_actual (P : SaturatedPresentation S Data Components) (e : Modules)
    (hroot : ∃ r, S.rootBlock r = some e) (a b : Data) :
    readBit S P.graph P.kind e a b = bit (P.relation e).incidence a b := by
  classical
  have he := symmetric_iff P e hroot a b
  by_cases h : Related (P.relation e).incidence a b
  · have hh := he.mp h
    simp [readBit,bit,h,hh]
  · have hh : ¬ (Opposite (S.modules e) (P.kind a) (P.kind b) ∧
        Relation S.rootBlock P.graph (some e) a b) := fun hh => h (he.mpr hh)
    simp [readBit,bit,h,hh]

omit [Fintype Kinds] [Fintype Data] in
theorem readBit_symm (S : ScalarData Roots Kinds Modules) (G : RGraph (Roots ⊕ Data) 3)
    (type : Data → Kinds) (e : Modules) (a b : Data) :
    readBit S G type e a b = readBit S G type e b a := by
  classical
  have hr : Relation S.rootBlock G (some e) a b ↔ Relation S.rootBlock G (some e) b a :=
    ⟨DecodedMatchingRules.relation_symm _ _ _,DecodedMatchingRules.relation_symm _ _ _⟩
  simp only [readBit,opposite_symm (S.modules e) (type a) (type b),hr]

variable {Data' : Type d} [Fintype Data'] [DecidableEq Data']

omit [Fintype Kinds] [Fintype Data] in
theorem relation_embedding (G : RGraph (Roots ⊕ Data) 3) (f : Data' ↪ Data)
    (e : Modules) (a b : Data') :
    Relation S.rootBlock (RootedDataEmbedding.graph G f) (some e) a b ↔
      Relation S.rootBlock G (some e) (f a) (f b) := by
  simp only [Relation,RootedDataEmbedding.mem_graph,Finset.image_insert,Finset.image_singleton,
    Sum.map_inl,Sum.map_inr,id_eq]

omit [Fintype Kinds] [Fintype Data] in
theorem readBit_embedding (G : RGraph (Roots ⊕ Data) 3) (type : Data → Kinds)
    (f : Data' ↪ Data) (e : Modules) (a b : Data') :
    readBit S (RootedDataEmbedding.graph G f) (type ∘ f) e a b = readBit S G type e (f a) (f b) := by
  classical
  have he : (Opposite (S.modules e) (type (f a)) (type (f b)) ∧
      Relation S.rootBlock (RootedDataEmbedding.graph G f) (some e) a b) ↔
      (Opposite (S.modules e) (type (f a)) (type (f b)) ∧
        Relation S.rootBlock G (some e) (f a) (f b)) :=
    and_congr_right (fun _ => relation_embedding (S := S) G f e a b)
  by_cases h : Opposite (S.modules e) (type (f a)) (type (f b)) ∧
      Relation S.rootBlock G (some e) (f a) (f b)
  · have hh := he.mpr h
    simp [readBit,h,hh]
  · have hh := (not_congr he).mpr h
    simp [readBit,h,hh]

end TuranUniversality.StructuralThree.SaturatedIncidenceReadback
