import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dual.Basis

noncomputable section
namespace Dieudonne.TreatiseOnAnalysis3.Appendix
open Module
variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- A.8.1 · A module with its underlying additive commutative group. -/
abbrev p365_l08 (R M : Type*) [CommRing R] [AddCommGroup M] := Module R M
abbrev ScalarModule := @p365_l08

/-- A.8.2 · Existence of a basis. -/
abbrev p365_l19 (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] := Module.Free R M
abbrev FreeModule := @p365_l19

/-- A.9.1 · Scalar-valued linear functionals. -/
abbrev p366_l10 (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] := Dual R M
abbrev DualModule := @p366_l10

/-- A.9.1 · Canonical evaluation into the double dual. -/
theorem p366_l14 (x : M) (f : Dual R M) : Dual.eval R M x f = f x := rfl
abbrev BidualPairing := @p366_l14

/-- A.9.2 · Pair a basis vector with the dual coordinate. -/
theorem p366_l20 {ι : Type*} [DecidableEq ι] (b : Basis ι R M) (i j : ι) :
    b.toDual (b i) (b j) = if i = j then 1 else 0 := b.toDual_apply i j
abbrev KroneckerDual := @p366_l20

/-- A.9.3 · The transpose acts by precomposition. -/
theorem p366_l36 (u : M →ₗ[R] N) (φ : Dual R N) (x : M) : u.dualMap φ x = φ (u x) := rfl
abbrev TransposePairing := @p366_l36

/-- A.9.3.1 · Additivity of transposition. -/
theorem p366_l42 (u v : M →ₗ[R] N) : (u + v).dualMap = u.dualMap + v.dualMap := by
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro x
  exact map_add φ (u x) (v x)
abbrev TransposeAdd := @p366_l42

/-- A.9.3.1 · Scalar multiplication commutes with transpose. -/
theorem p366_l44 (a : R) (u : M →ₗ[R] N) : (a • u).dualMap = a • u.dualMap := by
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro x
  exact map_smul φ a (u x)
abbrev TransposeScale := @p366_l44

/-- A.9.3.2 · Transpose reverses the order of composition. -/
theorem p366_l46 (u : M →ₗ[R] N) (v : N →ₗ[R] P) :
    (v.comp u).dualMap = u.dualMap.comp v.dualMap := rfl
abbrev TransposeComposition := @p366_l46

/-- A.9.3.4 · A change of basis and its contragredient preserve the pairing. -/
theorem p367_l07 (u : M ≃ₗ[R] N) (x : M) (φ : Dual R M) : u.symm.dualMap φ (u x) = φ x := by
  rw [LinearEquiv.dualMap_apply, u.symm_apply_apply]
abbrev ContragredientPairing := @p367_l07

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- A.9.6.1 · Complementary dimensions for a subspace and its annihilator. -/
theorem p368_l06 [FiniteDimensional K V] (U : Subspace K V) :
    finrank K U + finrank K U.dualAnnihilator = finrank K V :=
  Subspace.finrank_add_finrank_dualAnnihilator_eq U
abbrev AnnihilatorDimension := @p368_l06

/-- A.9.6.2 · The double annihilator recovers the subspace. -/
theorem p368_l08 (U : Subspace K V) : U.dualAnnihilator.dualCoannihilator = U :=
  Subspace.dualAnnihilator_dualCoannihilator_eq
abbrev DoubleAnnihilator := @p368_l08

/-- A.9.6.3 · Annihilators interchange sums and intersections. -/
theorem p368_l12 (U U' : Subspace K V) :
    (U ⊔ U').dualAnnihilator = U.dualAnnihilator ⊓ U'.dualAnnihilator ∧
    (U ⊓ U').dualAnnihilator = U.dualAnnihilator ⊔ U'.dualAnnihilator :=
  ⟨Submodule.dualAnnihilator_sup_eq U U', Subspace.dualAnnihilator_inf_eq U U'⟩
abbrev AnnihilatorLattice := @p368_l12

/-- A.9.6.4 · Kernels and images of transposes are the opposite annihilators. -/
theorem p368_l18 (u : V →ₗ[K] W) : (LinearMap.ker u).dualAnnihilator = LinearMap.range u.dualMap ∧
    (LinearMap.range u).dualAnnihilator = LinearMap.ker u.dualMap :=
  ⟨u.range_dualMap_eq_dualAnnihilator_ker.symm, u.ker_dualMap_eq_dualAnnihilator_range.symm⟩
abbrev TransposeKernelImage := @p368_l18

/-- A.9.6.5 · Transposition preserves rank. -/
theorem p368_l24 [FiniteDimensional K V] [FiniteDimensional K W] (u : V →ₗ[K] W) :
    finrank K (LinearMap.range u.dualMap) = finrank K (LinearMap.range u) :=
  u.finrank_range_dualMap_eq_finrank_range
abbrev TransposeRank := @p368_l24

end Dieudonne.TreatiseOnAnalysis3.Appendix
