import Mathlib.Topology.Algebra.ConstMulAction

noncomputable section
namespace Lee.IntroductionToSmoothManifolds.Chapter21

variable {G M : Type*} [Group G] [MulAction G M]

abbrev p559_l07 (G : Type*) [Group G] [MulAction G M] (p : M) := MulAction.orbit G p
abbrev GroupOrbit := @p559_l07

theorem p559_l09 (G : Type*) [Group G] [MulAction G M] (p q : M) :
    (∃ g : G, g • p = q) ↔ MulAction.orbit G p = MulAction.orbit G q :=
  MulAction.mem_orbit_iff.symm.trans (MulAction.orbit_eq_iff.symm.trans eq_comm)
abbrev OrbitClasses := @p559_l09

abbrev p559_l11 (G M : Type*) [Group G] [MulAction G M] := Quotient (MulAction.orbitRel G M)
abbrev OrbitQuotient := @p559_l11

theorem lemma_21_1 [TopologicalSpace M] [ContinuousConstSMul G M] :
    IsOpenMap (Quotient.mk (MulAction.orbitRel G M) : M → p559_l11 G M) :=
  isOpenMap_quotient_mk'_mul (Γ := G) (T := M)
abbrev OpenOrbitProjection := @lemma_21_1

end Lee.IntroductionToSmoothManifolds.Chapter21
