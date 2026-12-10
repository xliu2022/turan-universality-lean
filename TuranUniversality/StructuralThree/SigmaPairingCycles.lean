module

public import TuranUniversality.StructuralThree.SigmaPerfectPairing

@[expose] public section

/-! # Alternating cycles stay in one matching block -/

namespace TuranUniversality.StructuralThree.SigmaPairingCycles

open Weighted AlternatingFourCycleCompletion
universe u v
variable {B : Type u} [Fintype B] [DecidableEq B]
variable {V : B → Type v} [∀ b, Fintype (V b)] [∀ b, DecidableEq (V b)]

theorem pair_mem_sigma (M : ∀ b, PerfectPairing (Finset.univ : Finset (V b)))
    (b : B) (x y : V b) :
    {Sigma.mk b x,Sigma.mk b y} ∈ (PerfectPairing.sigma M).pairs ↔ {x,y}∈(M b).pairs := by
  rw [PerfectPairing.pair_mem_iff_graph,PerfectPairing.sigma_graph_same,
    ← PerfectPairing.pair_mem_iff_graph]

theorem lift_square (M N : ∀ b, PerfectPairing (Finset.univ : Finset (V b)))
    (b : B) (h : AlternatingFourCycle (M b) (N b)) :
    AlternatingFourCycle (PerfectPairing.sigma M) (PerfectPairing.sigma N) := by
  obtain ⟨u,v,w,z,huv,hwz,hdis,hp,hq,hp',hq'⟩ := h
  refine ⟨Sigma.mk b u,Sigma.mk b v,Sigma.mk b w,Sigma.mk b z,
    fun h => huv (sigma_mk_injective h),fun h => hwz (sigma_mk_injective h),?_,
    (pair_mem_sigma M b u v).mpr hp,(pair_mem_sigma M b w z).mpr hq,
    (pair_mem_sigma N b u w).mpr hp',(pair_mem_sigma N b v z).mpr hq'⟩
  simpa only [Finset.image_insert,Finset.image_singleton] using
    (Finset.disjoint_image (sigma_mk_injective (i := b))).mpr hdis

theorem extract_square (M N : ∀ b, PerfectPairing (Finset.univ : Finset (V b)))
    (h : AlternatingFourCycle (PerfectPairing.sigma M) (PerfectPairing.sigma N)) :
    ∃ b, AlternatingFourCycle (M b) (N b) := by
  obtain ⟨u,v,w,z,huv,hwz,hdis,hp,hq,hp',hq'⟩ := h
  have huvE := ((PerfectPairing.sigma M).pair_mem_iff_graph _ _).mp hp
  have hwzE := ((PerfectPairing.sigma M).pair_mem_iff_graph _ _).mp hq
  have huwE := ((PerfectPairing.sigma N).pair_mem_iff_graph _ _).mp hp'
  obtain ⟨b,u⟩ := u
  obtain ⟨c,v⟩ := v
  obtain ⟨d,w⟩ := w
  obtain ⟨e,z⟩ := z
  have hbc : b=c := PerfectPairing.sigma_graph_label M huvE
  have hde : d=e := PerfectPairing.sigma_graph_label M hwzE
  have hbd : b=d := PerfectPairing.sigma_graph_label N huwE
  subst c
  subst e
  subst d
  refine ⟨b,u,v,w,z,fun h => huv (congrArg (Sigma.mk b) h),
    fun h => hwz (congrArg (Sigma.mk b) h),?_,
    (pair_mem_sigma M b u v).mp hp,(pair_mem_sigma M b w z).mp hq,
    (pair_mem_sigma N b u w).mp hp',(pair_mem_sigma N b v z).mp hq'⟩
  apply (Finset.disjoint_image (sigma_mk_injective (i := b))).mp
  simpa only [Finset.image_insert,Finset.image_singleton] using hdis

end TuranUniversality.StructuralThree.SigmaPairingCycles
