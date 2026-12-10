module

public import TuranUniversality.StructuralThree.RootedPatternFamilies
public import TuranUniversality.StructuralThree.ActualTypeCertificates

@[expose] public section

/-! # Actual finite rooted patterns forbidding empty candidate codes

Each bounded illegal certificate becomes an actual three-graph with one
data position, no marked endpoints, and named roots. Avoiding the resulting
finite family is exactly global code legality. It supplies the ambient code
condition needed by the positive declaration compiler from finite graph
prohibitions themselves, instead of assuming that condition independently.
-/

namespace TuranUniversality.StructuralThree.RootedIllegalCodes

open RootedPatternFamilies

universe u v w
variable {Roots : Type u} {Data : Type v} {Kind : Type w}
  [DecidableEq Roots] [DecidableEq Data] [DecidableEq Kind]
  [Fintype Roots] [Fintype Kind]

def graph (E : Kind → Finset (Finset Roots)) (I : Finset (Finset Roots))
    (hI : I ∈ ActualTypeCertificates.illegalCertificates E) :
    RGraph (Roots ⊕ Fin 1) 3 where
  edges := I.image (fun p => p.disjSum ({0} : Finset (Fin 1)))
  uniform e he := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    have hpairs := ((ActualTypeCertificates.mem_illegalCertificates E I).mp hI).1 hp
    have hcard := (Finset.mem_powersetCard.mp hpairs).2
    simp [hcard]

def pattern (E : Kind → Finset (Finset Roots)) (I : Finset (Finset Roots))
    (hI : I ∈ ActualTypeCertificates.illegalCertificates E) :
    RootedPositivePatterns.Pattern Roots (Fin 1) where
  outer := graph E I hI
  endpoints := ∅

theorem graph_isOuter (E : Kind → Finset (Finset Roots)) (I : Finset (Finset Roots))
    (hI : I ∈ ActualTypeCertificates.illegalCertificates E) :
    RootShadow.IsOuter (graph E I hI) := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
  have hpairs := ((ActualTypeCertificates.mem_illegalCertificates E I).mp hI).1 hp
  have hcard := (Finset.mem_powersetCard.mp hpairs).2
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < p.card)
  exact ⟨i, by simp [hi]⟩

theorem graph_hom_iff (E : Kind → Finset (Finset Roots)) (I : Finset (Finset Roots))
    (hI : I ∈ ActualTypeCertificates.illegalCertificates E)
    (G : RGraph (Roots ⊕ Data) 3) (f : Fin 1 → Data) :
    (graph E I hI).IsHom G (Sum.map id f) ↔
      ActualTypeCertificates.Realized G (f 0) I := by
  rw [ActualTypeCertificates.realized_iff_edges]
  have himage (p : Finset Roots) :
      (p.disjSum ({0} : Finset (Fin 1))).image (Sum.map id f) =
        p.disjSum ({f 0} : Finset Data) := by
    ext v
    cases v with
    | inl i => simp
    | inr a => simp [eq_comm]
  constructor
  · intro h p hp
    rw [← himage p]
    exact h _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  · intro h e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    simpa only [himage] using h p hp

theorem pattern_realizes_iff (E : Kind → Finset (Finset Roots)) (I : Finset (Finset Roots))
    (hI : I ∈ ActualTypeCertificates.illegalCertificates E)
    (G J : RGraph (Roots ⊕ Data) 3) (hJ : RootedPositivePatterns.DataOnly J) :
    (pattern E I hI).Realizes G J ↔ ∃ a : Data, ActualTypeCertificates.Realized G a I := by
  rw [RootedPositivePatterns.Pattern.realizes_iff _ G J hJ]
  constructor
  · rintro ⟨f, hf, _⟩
    exact ⟨f 0, (graph_hom_iff E I hI G f).mp hf⟩
  · rintro ⟨a, ha⟩
    refine ⟨fun _ => a, (graph_hom_iff E I hI G _).mpr ha, ?_⟩
    intro b hb
    exact False.elim (Finset.notMem_empty b hb)

/-- The illegal-code family contains actual finite rooted graphs. -/
def family (E : Kind → Finset (Finset Roots)) : Finset (Packed Roots) :=
  (ActualTypeCertificates.illegalCertificates E).attach.image
    (fun I => pack (pattern E I.val I.property))

theorem free_iff_code_legal (E : Kind → Finset (Finset Roots))
    (G J : RGraph (Roots ⊕ Data) 3) (hJ : RootedPositivePatterns.DataOnly J) :
    Free (family E) G J ↔ ∀ a : Data, (GuardedRootCode.candidates E G a).Nonempty := by
  constructor
  · intro h a
    apply (ActualTypeCertificates.nonempty_iff_no_illegal_certificate E G a).mpr
    rintro ⟨I, hI, hreal⟩
    apply h (pack (pattern E I hI))
    · exact Finset.mem_image.mpr ⟨⟨I, hI⟩, Finset.mem_attach _ _, rfl⟩
    · exact (pattern_realizes_iff E I hI G J hJ).mpr ⟨a, hreal⟩
  · intro h A hA hreal
    obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨a, ha⟩ := (pattern_realizes_iff E I.val I.property G J hJ).mp hreal
    exact (ActualTypeCertificates.nonempty_iff_no_illegal_certificate E G a).mp
      (h a) ⟨I.val, I.property, ha⟩

theorem family_card_le (E : Kind → Finset (Finset Roots)) :
    (family E).card ≤ (ActualTypeCertificates.illegalCertificates E).card := by
  exact Finset.card_image_le.trans_eq Finset.card_attach

theorem family_order (E : Kind → Finset (Finset Roots))
    (A : Packed Roots) (hA : A ∈ family E) : order A = Fintype.card Roots + 1 := by
  obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hA
  simp [order, pack, pattern]

theorem family_outer_isOuter (E : Kind → Finset (Finset Roots))
    (A : Packed Roots) (hA : A ∈ family E) : RootShadow.IsOuter A.2.outer := by
  obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hA
  exact graph_isOuter E I.val I.property

end TuranUniversality.StructuralThree.RootedIllegalCodes
