module

public import TuranUniversality.StructuralThree.StructuralBudgetCompletion

/-! # Every heavy indexed physical atom forces a heavy actual master

The transfer uses the actual reverse copy matchings and the actual
payload--seed attachment.  The neutral sort is the sole excluded sort.
Missing incidences are charged by the existing matching defects.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.StructuralIndexedTransfer

open StructuralPhysicalTypes DecodedMatchingExtraction RootedGraphSplit
  StructuralHorizontalEnergy StructuralTimeExtraction StructuralLocalCompiler
  StructuralPhysicalDefect StructuralBudgetCompletion MatchingPortBounds

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000

universe u v w
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  {Data : Type w} [DecidableEq Data]
  {n : ℕ} (P : RGraph (Fin n) 3)
  (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
  (H : RGraph (Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block) H)
  (S : Finset Data) (hcover : Covered (outer H) S)

local notation "D" => totalDefect terminal initial seed P E block H hH S hcover
local notation "JC" => jcMatching terminal initial seed P E block H hH S hcover
local notation "KC" => kcMatching terminal initial seed P E block H hH S hcover
local notation "PS" => phaseSystem terminal initial seed P E block H hH S hcover
local notation "AM" => PhaseAttachment.attachment PS
local notation "Masters" => vertices E (outer H) (masters terminal) S

theorem phase_seed_master {a : Data} (ha : a ∈ (PS).seeds) : a ∈ Masters := by
  obtain ⟨hx, hn⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨haS, k, hk, hdecl⟩ := (mem_vertices E (outer H)
    (StructuralPhaseRules.leftTypes (payload terminal) (seeds terminal initial seed)) S a).mp hx
  rcases (StructuralPhaseRules.mem_leftTypes _ _ k).mp hk with hk | hk
  · subst k
    exact (hn ((mem_phase_payload terminal initial seed P E block H hH S hcover a).mpr ⟨haS, hdecl⟩)).elim
  · exact (mem_vertices E (outer H) (masters terminal) S a).mpr
      ⟨haS, k, seeds_subset terminal initial seed hk, hdecl⟩

theorem phase_source_payload_or_master {a : Data} (ha : a ∈ (PS).X) :
    a ∈ (PS).payload ∨ a ∈ Masters := by
  by_cases hp : a ∈ (PS).payload
  · exact Or.inl hp
  · exact Or.inr (phase_seed_master terminal initial seed P E block H hH S hcover
      (Finset.mem_sdiff.mpr ⟨ha, hp⟩))

theorem attachment_defect_le (x : Data → ℝ) : (AM).defect x x ≤ 2 * D x :=
  (PhaseAttachment.defect_le_total PS x).trans
    (mul_le_mul_of_nonneg_left (phaseDefect_le_total terminal initial seed P E block H hH S hcover x)
      (by norm_num))

theorem master_of_payload (x : Data → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hD : D x < ε^2 / 32) (a : Data) (ha : a ∈ (PS).payload) (hx : ε / 2 < x a) :
    ∃ b ∈ Masters, ε / 4 < x b := by
  have hs : (AM).defect x x < ε^2 / 16 := by
    have h := attachment_defect_le terminal initial seed P E block H hH S hcover x
    linarith
  obtain ⟨b, hb, hxb⟩ := partner_of_small_defect AM x x a ha ε hε hx hs
  exact ⟨b, phase_seed_master terminal initial seed P E block H hH S hcover
    ((AM).right_mem _ hb), hxb⟩

/-- A single uniform quadratic threshold covers masters, both kinds of
copy port, payload vertices, and phase ports. -/
theorem master_of_indexed (x : Data → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hD : D x < ε^2 / 512) (a : Data) (ha : a ∈ S) (k : Kind State terminal)
    (hdecl : GuardedRootCode.candidates E (outer H) a = {k})
    (hk : k ≠ neutral terminal) (hx : ε ≤ x a) :
    ∃ b ∈ Masters, ε / 16 < x b := by
  have hsmall : D x < ε^2 / 16 := by nlinarith [sq_nonneg ε]
  have hheavy : ε / 2 < x a := by linarith
  rcases k with s | s | s | i
  · exact ⟨a, (mem_vertices E (outer H) (masters terminal) S a).mpr
      ⟨ha, master terminal s, master_mem terminal s, hdecl⟩, by linarith⟩
  · have hm : a ∈ vertices E (outer H) (horizontals terminal) S :=
      (mem_vertices E (outer H) (horizontals terminal) S a).mpr
        ⟨ha, horizontal terminal s, horizontal_mem terminal s, hdecl⟩
    have hd := moduleDefect_le_total terminal initial seed P E block H hH S hcover x 0
    change (JC).defect x x ≤ D x at hd
    have hr : (JC).reverse.defect x x < ε^2 / 16 := by rw [(JC).reverse_defect]; exact hd.trans_lt hsmall
    obtain ⟨b, hb, hxb⟩ := partner_of_small_defect (JC).reverse x x a hm ε hε hheavy hr
    exact ⟨b, (JC).reverse.right_mem _ hb, by linarith⟩
  · have hm : a ∈ vertices E (outer H) (outputs terminal) S :=
      (mem_vertices E (outer H) (outputs terminal) S a).mpr
        ⟨ha, output terminal s, output_mem terminal s, hdecl⟩
    have hd := moduleDefect_le_total terminal initial seed P E block H hH S hcover x 2
    change (KC).defect x x ≤ D x at hd
    have hr : (KC).reverse.defect x x < ε^2 / 16 := by rw [(KC).reverse_defect]; exact hd.trans_lt hsmall
    obtain ⟨b, hb, hxb⟩ := partner_of_small_defect (KC).reverse x x a hm ε hε hheavy hr
    exact ⟨b, vertices_mono E (outer H) (nonterminalMasters terminal) (masters terminal) S
      (nonterminalMasters_subset terminal) ((KC).reverse.right_mem _ hb), by linarith⟩
  · fin_cases i
    · have hp := (mem_phase_payload terminal initial seed P E block H hH S hcover a).mpr ⟨ha, hdecl⟩
      obtain ⟨b, hb, hxb⟩ := master_of_payload terminal initial seed P E block H hH S hcover x ε hε
        (by nlinarith [sq_nonneg ε]) a hp hheavy
      exact ⟨b, hb, by linarith⟩
    · have hm : a ∈ (PS).Y :=
        (mem_vertices_singleton E (outer H) (phase terminal) S a).mpr ⟨ha, hdecl⟩
      have hd := moduleDefect_le_total terminal initial seed P E block H hH S hcover x 4
      change (PS).J.defect x x ≤ D x at hd
      have hr : (PS).J.reverse.defect x x < ε^2 / 16 := by rw [(PS).J.reverse_defect]; exact hd.trans_lt hsmall
      obtain ⟨b, hb, hxb⟩ := partner_of_small_defect (PS).J.reverse x x a hm ε hε hheavy hr
      rcases phase_source_payload_or_master terminal initial seed P E block H hH S hcover
        ((PS).J.reverse.right_mem _ hb) with hp | hm
      · obtain ⟨c, hc, hxc⟩ := master_of_payload terminal initial seed P E block H hH S hcover
          x (ε / 4) (by positivity) (by nlinarith only [hD]) b hp (by linarith)
        exact ⟨c, hc, by linarith⟩
      · exact ⟨b, hm, by linarith⟩
    · exact (hk rfl).elim

end TuranUniversality.StructuralThree.StructuralIndexedTransfer
