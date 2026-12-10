module

public import TuranUniversality.StructuralThree.ClockedSampledArrayAgreement
public import TuranUniversality.StructuralThree.ClockedSampledTemplateEdit
public import TuranUniversality.StructuralThree.ClockedSampledSmallClasses

/-!
# Uniform actual certificates for covered near-optimal independent samples

The positive macroscopic margin is fixed before choosing any accuracy,
carrier, or sampler.  Every sufficiently good actual sample supplies its
canonical named palette, the literal finite-array invariants, the unique
payload class, and a quantitative bound on every nonmacroscopic original
class.  No semantic or completion certificate is assumed as an input.
-/

@[expose] public section

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedGoodSampleCertificate

open scoped BigOperators Classical
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  IndependentVectorSampling ClassRepresentativeSampling ClockedResultAmbiguity
  ClockedResultClosedCore ClockedIndependentSamples ClockedSampledHeavyClasses

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32000
set_option maxHeartbeats 1200000

universe u v

structure Properties (p : Parameters) (β : BinaryWord) (A : History p β)
    {Data : Type u} [Fintype Data] [DecidableEq Data]
    (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ)
    {Label : Type v} [DecidableEq Label] (c : Data → Label) (S : Finset (Option Label)) (N : ℕ)
    (a₀ : Data) (ω : Slot S N → Data) (η ε τ : ℝ)
    (R : ReductionResult p β (Data := Data))
    (selection : Selection p β R A) (neutral : Carrier p β R)
    (neutral_kind : declaredKind p β R neutral =
      StructuralPhysicalTypes.neutral (StructuralClockedMachine.terminal p.padding))
    (names : ↥(macroClasses p H x c S (η/2)) ≃ (Core A ⊕ Unit)) : Prop where
  supported : Supported p H x c S N a₀ ω
  covered : Covered p H x c S N ω
  bounds : selection.HasBounds
  points : ∀ j,samplePoint p H x c S N ω (η/2) j =
    selection.namedDataEmbedding neutral neutral_kind (names j)
  named_palette : (ClockedRawLaw.outerGraph p H).pullback
      (RootedDataEmbedding.embedding (selection.namedDataEmbedding neutral neutral_kind)) =
    (ClockedFiniteArray.presentation p A selection.phase).graph
  invariants : ClockedSampleArrayInvariants.Invariants p β A H x c S N (η/2) ω
  macro_card : (macroClasses p H x c S (η/2)).card = Fintype.card (Core A)+1
  payload_index : ∃ j : ↥(macroClasses p H x c S (η/2)),
    j.val = none ∧ names j = Sum.inl CylinderPhysicalModel.payload
  root_floor : ∀ r,η < weights p H x c S N ω (.inl r)
  named_floor : ∀ s : Core A ⊕ Unit,
    η < weights p H x c S N ω (.inr (selection.namedDataEmbedding neutral neutral_kind s))
  ambiguity_lt : ambiguity p β R < ε
  edit_lt : ((graph p β R).edgeSymmDifference selection.physicalPatch).edgePolynomial
    (originalDeclaredWeight p β R) < ε
  outside_mass : ∀ j,j ∉ macroClasses p H x c S (η/2) →
    mass (cell (classMap p H c) (dataWeights p x) j) ≤ max τ (ε + Real.sqrt ε)

abbrev Certificate (p : Parameters) (β : BinaryWord) (A : History p β)
    {Data : Type u} [Fintype Data] [DecidableEq Data]
    (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ)
    {Label : Type v} [DecidableEq Label] (c : Data → Label) (S : Finset (Option Label)) (N : ℕ)
    (a₀ : Data) (ω : Slot S N → Data) (η ε τ : ℝ)
    (R : ReductionResult p β (Data := Data)) :=
  Σ C : Selection p β R A,
    Σ d : {d : Carrier p β R // declaredKind p β R d =
      StructuralPhysicalTypes.neutral (StructuralClockedMachine.terminal p.padding)},
      {e : ↥(macroClasses p H x c S (η/2)) ≃ (Core A ⊕ Unit) //
        Properties p β A H x c S N a₀ ω η ε τ R C d.val d.property e}

namespace Certificate

variable {p : Parameters} {β : BinaryWord} {A : History p β}
    {Data : Type u} [Fintype Data] [DecidableEq Data]
    {H : RGraph (p.Roots ⊕ Data) 3} {x : p.Roots ⊕ Data → ℝ}
    {Label : Type v} [DecidableEq Label] {c : Data → Label} {S : Finset (Option Label)} {N : ℕ}
    {a₀ : Data} {ω : Slot S N → Data} {η ε τ : ℝ}
    {R : ReductionResult p β (Data := Data)}
    (Q : Certificate p β A H x c S N a₀ ω η ε τ R)

abbrev selection := Q.1
abbrev neutral := Q.2.1.val
abbrev neutral_kind := Q.2.1.property
abbrev names := Q.2.2.val
abbrev properties := Q.2.2.property
abbrev supported := Q.properties.supported
abbrev covered := Q.properties.covered
abbrev bounds := Q.properties.bounds
abbrev points := Q.properties.points
abbrev named_palette := Q.properties.named_palette
abbrev invariants := Q.properties.invariants
abbrev macro_card := Q.properties.macro_card
abbrev payload_index := Q.properties.payload_index
abbrev root_floor := Q.properties.root_floor
abbrev named_floor := Q.properties.named_floor
abbrev ambiguity_lt := Q.properties.ambiguity_lt
abbrev edit_lt := Q.properties.edit_lt
abbrev outside_mass := Q.properties.outside_mass

end Certificate

theorem exists_uniform (p : Parameters) (β : BinaryWord) (A : History p β) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (Data : Type u) [Fintype Data] [DecidableEq Data],
      ∀ (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ),
      ∀ (Label : Type v) [DecidableEq Label] (c : Data → Label)
        (S : Finset (Option Label)) (N : ℕ),
      ∀ (hH : RootedGraphPatterns.Free (p.rootedFamily β) H) (hx : ProbabilityWeights x)
        (ha : 0 < payloadMass p H x) (hN : 0 < N) (hS : none ∈ S)
        (a₀ : Data) (ω : Slot S N → Data) (τ : ℝ),
      ∀ (hω : Supported p H x c S N a₀ ω) (hcover : Covered p H x c S N ω),
      ClockedClosedCore.densityScore p β - δ ≤ score p H x c S N ω →
      mass (residual (classMap p H c) (dataWeights p x) S)/(N:ℝ) < η/2 →
      (∀ j,j ∉ S → mass (cell (classMap p H c) (dataWeights p x) j) ≤ τ) →
      Nonempty (Certificate p β A H x c S N a₀ ω η ε τ
        (ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover)) := by
  obtain ⟨η,hη,huniform⟩ := ClockedResultUniformTemplate.exists_uniform.{u} p β A
  refine ⟨η,hη,?_⟩
  intro ε hε
  let ε₀ := min ε (η^3/2)
  have hε₀ : 0 < ε₀ := lt_min hε (half_pos (pow_pos hη 3))
  obtain ⟨δ,hδ,hnear⟩ := huniform ε₀ hε₀
  refine ⟨δ,hδ,?_⟩
  intro Data _ _ H x Label _ c S N hH hx ha hN hS a₀ ω τ hω hcover hscore hres hunselected
  let R := ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover
  have hR : ClockedClosedCore.densityScore p β - δ ≤ R.score := by
    rw [ClockedIndependentSamples.result_score]
    exact hscore
  obtain ⟨C,hC,d,hd,_,hamb,_,hroot,hnamed,hheavy,_,_,hedit,hsquares⟩ := hnear Data R hR
  have hpalette : (ClockedRawLaw.outerGraph p H).pullback
      (RootedDataEmbedding.embedding (C.namedDataEmbedding d hd)) =
      (ClockedFiniteArray.presentation p A C.phase).graph := by
    apply C.namedOriginalGraph_eq d hd hC η hη.le (fun r => (hroot r).le) (fun s => (hnamed s).le)
    exact hedit.trans ((min_le_right ε (η^3/2)).trans_lt (by linarith [pow_pos hη 3]))
  obtain ⟨e,he⟩ := exists_named_equiv_of_heavy_eq p H x c S N β hH hx ha hN hS a₀ ω hω hcover
    A C d hd (η/2) (half_pos hη) hres hheavy
  have hpay := payload_class p H x c S N β hH hx ha hN hS a₀ ω hω hcover
    A C d hd hC (η/2) (by
      have hh := hnamed (Sum.inl CylinderPhysicalModel.payload)
      change η < R.terminal.weights (.inr (C.originalEmbedding CylinderPhysicalModel.payload)) at hh
      linarith) e he
  have hambε : ambiguity p β R < ε := hamb.trans_le (min_le_left _ _)
  have heditε : ((graph p β R).edgeSymmDifference C.physicalPatch).edgePolynomial
      (originalDeclaredWeight p β R) < ε := hedit.trans_le (min_le_left _ _)
  refine ⟨⟨C,⟨d,hd⟩,e,{
    supported := hω
    covered := hcover
    bounds := hC
    points := he
    named_palette := hpalette
    invariants := ClockedSampleArrayInvariants.invariants_of_named_palette p β A H x c S N
      (η/2) C.phase ω (C.namedDataEmbedding d hd) e he hpalette
    macro_card := ?_
    payload_index := hpay
    root_floor := hroot
    named_floor := hnamed
    ambiguity_lt := hambε
    edit_lt := heditε
    outside_mass := ?_
  }⟩⟩
  · have hc := Fintype.card_congr e
    simpa only [Fintype.card_coe,Fintype.card_sum,Fintype.card_unit] using hc
  · intro j hj
    exact ClockedSampledSmallClasses.outside_macro_mass_le p H x c S N β hH hx ha hN hS a₀ ω hω hcover
      A C d hd (η/2) ε hε.le hambε.le
      (fun I hI => (hsquares I hI).trans (min_le_left _ _)) hheavy τ hunselected j hj

end TuranUniversality.StructuralThree.ClockedGoodSampleCertificate
