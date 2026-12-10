module

public import TuranUniversality.StructuralThree.CompletedRoleRepetitions
public import TuranUniversality.StructuralThree.ClockedRoleProfiles
public import TuranUniversality.StructuralThree.ClockedCoveredExtras

@[expose] public section

/-! # Neutral reservoir roles cannot repeat in an actual completed edge

Unlike a general reservoir role, a type outside every module domain has
an independent actual fiber.  This includes the literal neutral type of
the fixed clocked catalogue.
-/

namespace TuranUniversality.StructuralThree

open Weighted CompletedProfile

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

namespace CompletedRolePattern

variable {Roots Data Kinds Modules Components : Type*}
  [Fintype Roots] [DecidableEq Roots] [Fintype Data] [DecidableEq Data]
  [Fintype Kinds] [DecidableEq Kinds] [Fintype Components]
  {S : ScalarData Roots Kinds Modules}

theorem pattern_count_le_one_of_outside_domain
    (P : SaturatedPresentation S Data Components) (k : Kinds)
    (hk : ∀ e, k ∉ (S.modules e).leftTypes ∪ (S.modules e).rightTypes)
    (m : Multiset (Coord Roots Data Kinds)) (hm : m ∈ (pattern P).edges) :
    m.count (.inr (.inr k)) ≤ 1 := by
  classical
  obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hm
  rw [Multiset.count_map,← Finset.filter_val]
  change (E.filter (fun a => Sum.inr (Sum.inr k) = role a)).card ≤ 1
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have haE := (Finset.mem_filter.mp ha).1
  have hbE := (Finset.mem_filter.mp hb).1
  have haK := (Finset.mem_filter.mp ha).2
  have hbK := (Finset.mem_filter.mp hb).2
  rcases a with r | (d | ⟨ka,i⟩) <;>
    simp only [role,Sum.map_inl,Sum.map_inr,id_eq,Sum.inr.injEq,
      Sum.inr_ne_inl] at haK
  rcases b with r | (d | ⟨kb,j⟩) <;>
    simp only [role,Sum.map_inl,Sum.map_inr,id_eq,Sum.inr.injEq,
      Sum.inr_ne_inl] at hbK
  subst ka
  subst kb
  by_contra hab
  let P' := SaturatedReservoirExtension.presentation P (Prod.fst : Kinds × Fin 3 → Kinds)
  have hdata : (Sum.inr (k,i) : Data ⊕ (Kinds × Fin 3)) ≠ Sum.inr (k,j) :=
    fun h => hab (congrArg Sum.inr h)
  have hadj := (RootShadow.adjacent_iff_pair_covered P'.graph
    (SaturatedReservoirExtension.isOuter P Prod.fst) hdata).mpr ⟨E,hE,haE,hbE⟩
  obtain ⟨r,hr⟩ := hadj
  obtain ⟨e,_,he⟩ := P'.relation_same_kind_domain (S.rootBlock r) (by rfl) ⟨r,rfl,hr⟩
  exact hk e he

end CompletedRolePattern

namespace ClockedFixedParameters

open TuranUniversality.Computation StructuralPhysicalTypes

theorem Parameters.historyRolePattern_neutral_count (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool)
    (m : Multiset (Coord p.Roots (CylinderPhysicalModel.Vertex A.height (A.interior+2)) p.PhysicalKinds))
    (hm : m ∈ (p.historyRolePattern β A phase).edges) :
    m.count (.inr (.inr (neutral (StructuralClockedMachine.terminal p.padding)))) ≤ 1 := by
  apply CompletedRolePattern.pattern_count_le_one_of_outside_domain
    (p.historyCore β A phase) _ (fun e => ?_) m hm
  rw [p.modules e]
  exact ClockedCoveredExtras.neutral_not_domain p e

end ClockedFixedParameters

end TuranUniversality.StructuralThree
