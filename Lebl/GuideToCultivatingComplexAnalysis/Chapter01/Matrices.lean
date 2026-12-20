import Lebl.GuideToCultivatingComplexAnalysis.Chapter01.Plane
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter01
open Complex Matrix
open scoped ComplexConjugate

abbrev p013_l05 := Complex.basisOneI
abbrev CartesianBasis := p013_l05

theorem p013_l81 (L : ℂ →ₗ[ℝ] ℂ) (a b : ℝ) (z w : ℂ) :
    L (a • z + b • w) = a • L z + b • L w := by rw [map_add, map_smul, map_smul]
abbrev RealLinearCombinations := p013_l81

def p013_l07 (z : ℂ) : ℂ →ₗ[ℝ] ℂ := z • (1 : ℂ →ₗ[ℝ] ℂ)
abbrev LeftMultiplication := p013_l07

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def p013_l09 (z : ℂ) : Mat := !![z.re, -z.im; z.im, z.re]
abbrev RealMatrix := p013_l09

theorem p013_l19 (z w : ℂ) :
    (LeftMultiplication z).toMatrix basisOneI basisOneI = RealMatrix z ∧
    RealMatrix z *ᵥ ![w.re,w.im] = ![(z*w).re,(z*w).im] := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, LeftMultiplication, p013_l07, RealMatrix, p013_l09]
  · funext i
    fin_cases i <;> simp [RealMatrix, p013_l09, mulVec, dotProduct, Fin.sum_univ_two,
      mul_re, mul_im] <;> ring
abbrev MatrixAction := p013_l19

theorem p013_l36 : RealMatrix 1 = 1 ∧ RealMatrix I = !![0,-1;1,0] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [RealMatrix, p013_l09, Matrix.one_apply]
abbrev IdentityAndQuarterTurn := p013_l36

theorem p013_l56 :
    conjAe.toLinearEquiv.toLinearMap.toMatrix basisOneI basisOneI = !![1,0;0,-1] ∧
    ¬ ∃ c : ℂ, ∀ z : ℂ, conj z = c * z := by
  refine ⟨toMatrix_conjAe, ?_⟩
  rintro ⟨c,h⟩
  have e : c = 1 := by simpa using (h 1).symm
  have t := congrArg Complex.im (h I)
  norm_num [e] at t
abbrev ConjugationNotAScalar := p013_l56

def p013_l64 : ℂ →+* Mat where
  toFun := RealMatrix
  map_one' := p013_l36.1
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp [RealMatrix, p013_l09]
  map_add' := by
    intro x y
    ext i j
    fin_cases i <;> fin_cases j <;> simp [RealMatrix, p013_l09] <;> ring
  map_mul' := by
    intro x y
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [RealMatrix, p013_l09, Matrix.mul_apply, Fin.sum_univ_two, mul_re, mul_im] <;> ring
abbrev MatrixEmbedding := p013_l64

theorem exercise_1_1_5_a (z w : ℂ) : RealMatrix z * RealMatrix w = RealMatrix w * RealMatrix z :=
  (map_mul MatrixEmbedding z w).symm.trans
    ((congrArg MatrixEmbedding (mul_comm z w)).trans (map_mul MatrixEmbedding w z))
abbrev ScalarMatricesCommute := exercise_1_1_5_a

theorem exercise_1_1_5_b (z w : ℂ) :
    RealMatrix (z * w) = RealMatrix z * RealMatrix w ∧
    RealMatrix (z + w) = RealMatrix z + RealMatrix w ∧
    Function.Injective RealMatrix ∧ ∃ S : Subring Mat, (S : Set Mat) = Set.range RealMatrix :=
  ⟨map_mul MatrixEmbedding z w, map_add MatrixEmbedding z w, MatrixEmbedding.injective,
    MatrixEmbedding.range, rfl⟩
abbrev ScalarMatrixSubring := exercise_1_1_5_b

theorem exercise_1_1_8_a (z : ℂ) : (RealMatrix z).det = ‖z‖^2 := by
  simp [RealMatrix, p013_l09, det_fin_two, ← normSq_eq_norm_sq, normSq_apply]
abbrev ScalarDeterminant := exercise_1_1_8_a

theorem exercise_1_1_5_c (z : ℂ) (h : RealMatrix z ≠ 0) :
    RealMatrix z * RealMatrix z⁻¹ = 1 ∧ RealMatrix z⁻¹ * RealMatrix z = 1 ∧
    RealMatrix z⁻¹ = (RealMatrix z).det⁻¹ • RealMatrix (conj z) := by
  have hz : z ≠ 0 := fun e => h ((congrArg RealMatrix e).trans (map_zero MatrixEmbedding))
  change MatrixEmbedding z * MatrixEmbedding z⁻¹ = 1 ∧
    MatrixEmbedding z⁻¹ * MatrixEmbedding z = 1 ∧ _
  rw [← map_mul, ← map_mul, mul_inv_cancel₀ hz, inv_mul_cancel₀ hz, map_one]
  refine ⟨rfl, rfl, ?_⟩
  rw [exercise_1_1_8_a, ← normSq_eq_norm_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [RealMatrix, p013_l09, inv_re, inv_im, div_eq_mul_inv] <;> ring
abbrev InvertScalarMatrix := exercise_1_1_5_c

theorem exercise_1_1_6 (z : ℂ) :
    let M := (RealMatrix z).map Complex.ofReal
    ![(1 : ℂ), -I] ≠ 0 ∧ ![(1 : ℂ), I] ≠ 0 ∧
    M *ᵥ ![1,-I] = z • ![1,-I] ∧ M *ᵥ ![1,I] = conj z • ![1,I] ∧
    (∀ t : ℂ, (t • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M).det = (t - z) * (t - conj z)) ∧
    (z = conj z ↔ z.im = 0) := by
  dsimp only
  refine ⟨fun h => one_ne_zero (congrFun h 0), fun h => one_ne_zero (congrFun h 0),
    ?_, ?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> apply Complex.ext <;>
      simp [RealMatrix, p013_l09, mulVec, dotProduct, Fin.sum_univ_two, mul_re, mul_im] <;> ring
  · funext i
    fin_cases i <;> apply Complex.ext <;>
      simp [RealMatrix, p013_l09, mulVec, dotProduct, Fin.sum_univ_two, mul_re, mul_im] <;> ring
  · intro t
    rw [det_fin_two]
    apply Complex.ext <;>
      simp [RealMatrix, p013_l09, Matrix.one_apply, mul_re, mul_im] <;> ring
  · constructor
    · intro h
      have k := congrArg Complex.im h
      rw [conj_im] at k
      linarith
    · intro h; apply Complex.ext <;> simp [h]
abbrev EigenpairsAndMultiplicity := exercise_1_1_6

theorem exercise_1_1_7 (L : ℂ →ₗ[ℝ] ℂ) :
    ∃ ξ ζ : ℂ, ∀ z, L z = ξ * z + ζ * conj z := by
  refine ⟨(L 1 - I * L I)/2, (L 1 + I * L I)/2, fun z => ?_⟩
  have e : z = z.re • (1 : ℂ) + z.im • I := by simp [real_smul, re_add_im]
  calc
    L z = L (z.re • (1 : ℂ) + z.im • I) := congrArg L e
    _ = _ := by
      rw [map_add, map_smul, map_smul, real_smul, real_smul, re_eq_add_conj, im_eq_sub_conj]
      simp only [div_eq_mul_inv, _root_.mul_inv_rev, inv_I]
      ring
abbrev SplitRealLinearOperator := exercise_1_1_7

theorem exercise_1_1_8_b (M : Mat) (ξ ζ : ℂ)
    (h : ∀ z : ℂ, M *ᵥ ![z.re,z.im] = ![(ξ*z + ζ*conj z).re,(ξ*z + ζ*conj z).im]) :
    M.det = ‖ξ‖^2 - ‖ζ‖^2 := by
  have a := congrFun (h 1) 0
  have b := congrFun (h 1) 1
  have c := congrFun (h I) 0
  have d := congrFun (h I) 1
  simp [mulVec, dotProduct, Fin.sum_univ_two, mul_re, mul_im] at a b c d
  rw [det_fin_two, a, b, c, d, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
    normSq_apply, normSq_apply]
  ring
abbrev MixedDeterminant := exercise_1_1_8_b

def p014_l09 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    Matrix (Fin m × Fin 2) (Fin n × Fin 2) ℝ :=
  fun i j => RealMatrix (A i.1 j.1) i.2 j.2
abbrev RectangularRealification := @p014_l09

def realColumn {n : ℕ} (z : Fin n → ℂ) : Fin n × Fin 2 → ℝ :=
  fun i => ![(z i.1).re, (z i.1).im] i.2

theorem p014_l10 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (z : Fin n → ℂ) :
    RectangularRealification A *ᵥ realColumn z = realColumn (A *ᵥ z) := by
  funext p
  obtain ⟨i,k⟩ := p
  fin_cases k <;> simp [RectangularRealification, p014_l09, RealMatrix, p013_l09,
    realColumn, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    re_sum, im_sum, mul_re, mul_im, sub_eq_add_neg, add_comm]
abbrev RealBlockMatrixAction := @p014_l10

theorem p014_l12 {f : ℂ → ℂ} {z c : ℂ} :
    HasDerivAt f c z ↔ HasFDerivAt f (c • (1 : ℂ →L[ℝ] ℂ)) z := by
  refine ⟨HasDerivAt.complexToReal_fderiv, fun h => ?_⟩
  rw [hasDerivAt_iff_hasFDerivAt]
  exact hasFDerivAt_of_restrictScalars ℝ h (Complex.restrictScalars_toSpanSingleton c)
abbrev ScalarRealDifferential := @p014_l12

end Lebl.GuideToCultivatingComplexAnalysis.Chapter01
