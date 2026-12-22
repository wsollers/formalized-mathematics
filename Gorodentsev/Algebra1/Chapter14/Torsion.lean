import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
variable {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
namespace Gorodentsev.Algebra1.Chapter14

def p356_l06 (R : Type*) [CommRing R] [IsDomain R] [Module R M] (x : M) : Prop :=
  ∃ r : R, r ≠ 0 ∧ r • x = 0
abbrev TorsionVector := @p356_l06

theorem exercise_14_8 (R M : Type*) [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] :
    ∃ T : Submodule R M, ∀ x, x ∈ T ↔ TorsionVector R x := by
  refine ⟨Submodule.torsion R M, fun x => ?_⟩
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a.val, mem_nonZeroDivisors_iff_ne_zero.mp a.property, ha⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr ha⟩, h⟩
abbrev TorsionSubmodule := @exercise_14_8

theorem exercise_14_9 {N : Type*} [AddCommGroup N] [Module R N] [Module.IsTorsionFree R N]
    (f : M →ₗ[R] N) {x : M} (hx : TorsionVector R x) : f x = 0 := by
  obtain ⟨a, ha, h⟩ := hx
  have he : a • f x = 0 := by rw [← map_smul, h, map_zero]
  exact (smul_eq_zero.mp he).resolve_left ha
abbrev TorsionFreeTarget := @exercise_14_9

abbrev definition_14_1 (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M] :=
  Module.rank R M
abbrev FreeModuleRank := @definition_14_1

theorem lemma_14_3 [IsPrincipalIdealRing R] [Module.Free R M] [Module.Finite R M] (N : Submodule R M) :
    Module.Free R N ∧ Module.finrank R N ≤ Module.finrank R M :=
  ⟨inferInstance, N.finrank_le⟩
abbrev FreeSubmodule := @lemma_14_3

end Gorodentsev.Algebra1.Chapter14
