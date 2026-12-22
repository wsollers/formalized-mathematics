import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank

noncomputable section
open Module
namespace Gorodentsev.Algebra1.Chapter07

abbrev p172_l07 (K V : Type*) [Field K] [AddCommGroup V] [Module K V] := Module.Dual K V
abbrev Covectors := @p172_l07

theorem exercise_7_1 {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] (b : Basis ι K V) :
    ∃ F : Module.Dual K V →ₗ[K] (ι → K), ∀ φ i, F φ i = φ (b i) := by
  exact ⟨{ toFun := fun φ i => φ (b i), map_add' := fun _ _ => rfl,
           map_smul' := fun _ _ => rfl }, fun _ _ => rfl⟩
abbrev RestrictToBasis := @exercise_7_1

theorem p175_l15 (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    Function.Injective (Module.Dual.eval K V) := Module.eval_apply_injective K
abbrev EvaluationInjection := @p175_l15

theorem exercise_7_7 {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {v : V} (h : v ≠ 0) :
    ∃ φ : Module.Dual K V, φ v ≠ 0 := by
  by_contra! hf
  apply h
  apply p175_l15 K V
  exact LinearMap.ext fun φ => (hf φ).trans (map_zero φ).symm
abbrev SeparateNonzeroVector := @exercise_7_7

theorem proposition_7_3 {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (U : Submodule K V) : finrank K U + finrank K U.dualAnnihilator = finrank K V :=
  Subspace.finrank_add_finrank_dualAnnihilator_eq U
abbrev AnnihilatorDimension := @proposition_7_3

theorem corollary_7_1 {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (U : Submodule K V) :
    U.dualAnnihilator.dualCoannihilator = U := Subspace.dualAnnihilator_dualCoannihilator_eq
abbrev DoubleAnnihilator := @corollary_7_1

theorem exercise_7_12 {K U V W : Type*} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (g : U →ₗ[K] V) :
    (f.comp g).dualMap = g.dualMap.comp f.dualMap := (LinearMap.dualMap_comp_dualMap g f).symm
abbrev ReverseComposition := @exercise_7_12

theorem proposition_7_5 {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (f : V →ₗ[K] W) :
    LinearMap.ker f.dualMap = (LinearMap.range f).dualAnnihilator ∧
    LinearMap.range f.dualMap = (LinearMap.ker f).dualAnnihilator :=
  ⟨f.ker_dualMap_eq_dualAnnihilator_range, f.range_dualMap_eq_dualAnnihilator_ker⟩
abbrev DualKernelAndImage := @proposition_7_5

theorem corollary_7_3 {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (f : V →ₗ[K] W) :
    (Function.Injective f ↔ Function.Surjective f.dualMap) ∧
    (Function.Surjective f ↔ Function.Injective f.dualMap) :=
  ⟨LinearMap.dualMap_surjective_iff.symm, LinearMap.dualMap_injective_iff.symm⟩
abbrev DualCancellation := @corollary_7_3

abbrev definition_7_1 {K m n : Type*} [Field K] [Fintype m] [Fintype n] (A : Matrix m n K) := A.rank
abbrev MatrixRank := @definition_7_1

end Gorodentsev.Algebra1.Chapter07
