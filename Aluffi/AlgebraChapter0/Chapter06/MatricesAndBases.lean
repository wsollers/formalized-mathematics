import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.LinearAlgebra.Charpoly.Basic

noncomputable section
open Polynomial
open scoped Matrix
namespace Aluffi.AlgebraChapter0.Chapter06

theorem proposition_6_1_7 {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (s : Set V)
    (h : LinearIndepOn K id s) :
    (∃ t : Set V, s ⊆ t ∧ ∃ b : Module.Basis t K V, ∀ x : t, b x = x.val) ∧ Module.Free K V :=
  ⟨⟨_, Module.Basis.subset_extend h, Module.Basis.extend h, Module.Basis.extend_apply_self h⟩,
    Module.Free.of_basis (Module.Basis.extend h)⟩
abbrev ExtendIndependentFamily := @proposition_6_1_7

theorem proposition_6_3_3 {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] (A B : Matrix n n R) :
    (IsUnit A ↔ IsUnit A.det) ∧ (A * B).det = A.det * B.det ∧
    ∃ d : (Matrix n n R)ˣ →* Rˣ, ∀ U, (d U : R) = (U : Matrix n n R).det :=
  ⟨A.isUnit_iff_isUnit_det, A.det_mul B, Units.map Matrix.detMonoidHom, fun _ => rfl⟩
abbrev DeterminantAndUnits := @proposition_6_3_3

theorem corollary_6_3_5 {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] (A : Matrix n n R) :
    A * A.adjugate = A.det • (1 : Matrix n n R) ∧
    A.adjugate * A = A.det • (1 : Matrix n n R) :=
  ⟨A.mul_adjugate, A.adjugate_mul⟩
abbrev AdjugateProducts := @corollary_6_3_5

theorem proposition_6_3_7 {K m n : Type*} [Field K] [Fintype m] [Fintype n] (A : Matrix m n K) :
    Aᵀ.rank = A.rank := Matrix.rank_transpose A
abbrev RowColumnRank := @proposition_6_3_7

theorem lemma_6_4_8 (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] [IsNoetherianRing R]
    [Module.Finite R M] : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
abbrev NoetherianFinitePresentation := @lemma_6_4_8

theorem proposition_6_5_1 {R M : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M] (N : Submodule R M) :
    Module.Free R N := inferInstance
abbrev PrincipalDomainSubmodule := @proposition_6_5_1

theorem lemma_6_6_7 {R n : Type*} [CommRing R] [Fintype n] (A B : Matrix n n R) :
    (A * B).trace = (B * A).trace := Matrix.trace_mul_comm A B
abbrev TraceCyclicity := @lemma_6_6_7

theorem theorem_6_6_11 {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
    [Module.Finite R M] (f : M →ₗ[R] M) : aeval f f.charpoly = 0 := f.aeval_self_charpoly
abbrev CayleyHamilton := @theorem_6_6_11

theorem corollary_6_7_10 {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : V →ₗ[K] V) : minpoly K f ∣ f.charpoly := f.minpoly_dvd_charpoly
abbrev MinimalDividesCharacteristic := @corollary_6_7_10

end Aluffi.AlgebraChapter0.Chapter06
