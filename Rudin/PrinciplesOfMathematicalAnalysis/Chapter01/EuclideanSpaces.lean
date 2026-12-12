import Rudin.PrinciplesOfMathematicalAnalysis.Chapter01.Schwarz
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Chapter 1, Euclidean spaces, 1.36–1.38; PDF 25–26. -/
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter01

open scoped BigOperators

def definition_1_36 (k : ℕ) := EuclideanSpace ℝ (Fin k)
abbrev RealEuclideanSpace := @definition_1_36

def euclidean_coordinates {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) : Fin k → ℝ := x
abbrev EuclideanCoordinates := @euclidean_coordinates

theorem euclidean_add_coordinates {k : ℕ} (x y : EuclideanSpace ℝ (Fin k)) (j : Fin k) :
    (x + y) j = x j + y j := rfl
abbrev EuclideanCoordinateAddition := @euclidean_add_coordinates

theorem euclidean_smul_coordinates {k : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (Fin k))
    (j : Fin k) : (a • x) j = a * x j := rfl
abbrev EuclideanCoordinateScalarMultiplication := @euclidean_smul_coordinates

@[reducible] noncomputable def euclidean_vector_space (k : ℕ) :
    Module ℝ (EuclideanSpace ℝ (Fin k)) := inferInstance
noncomputable abbrev EuclideanRealVectorSpace := @euclidean_vector_space

theorem euclidean_vector_laws {k : ℕ} (x y z : EuclideanSpace ℝ (Fin k)) (a b : ℝ) :
    x + y = y + x ∧ (x + y) + z = x + (y + z) ∧
    a • (x + y) = a • x + a • y ∧ (a + b) • x = a • x + b • x ∧
    (a * b) • x = a • (b • x) :=
  ⟨add_comm _ _, add_assoc _ _ _, smul_add _ _ _, add_smul _ _ _, mul_smul _ _ _⟩
abbrev EuclideanVectorLaws := @euclidean_vector_laws

theorem euclidean_origin {k : ℕ} (j : Fin k) : (0 : EuclideanSpace ℝ (Fin k)) j = 0 := rfl
abbrev EuclideanOriginCoordinates := @euclidean_origin

noncomputable def euclidean_inner {k : ℕ} (x y : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∑ j, x j * y j
noncomputable abbrev EuclideanScalarProduct := @euclidean_inner

theorem helper_euclidean_inner {k : ℕ} (x y : EuclideanSpace ℝ (Fin k)) :
    euclidean_inner x y = inner ℝ x y := by
  simp [euclidean_inner, PiLp.inner_apply, mul_comm]
abbrev EuclideanScalarProductIsInner := @helper_euclidean_inner

noncomputable def euclidean_norm {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) : ℝ :=
  Real.sqrt (∑ j, (x j) ^ 2)
noncomputable abbrev EuclideanLength := @euclidean_norm

theorem euclidean_norm_inner {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    euclidean_norm x = Real.sqrt (euclidean_inner x x) := by
  simp [euclidean_norm, euclidean_inner, pow_two]
abbrev EuclideanLengthFromScalarProduct := @euclidean_norm_inner

theorem helper_euclidean_norm {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    euclidean_norm x = ‖x‖ := by
  simp [euclidean_norm, EuclideanSpace.norm_eq, Real.norm_eq_abs]
abbrev EuclideanLengthIsNorm := @helper_euclidean_norm

theorem theorem_1_37a {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) : 0 ≤ ‖x‖ := norm_nonneg x
abbrev EuclideanNormNonnegative := @theorem_1_37a

theorem theorem_1_37b {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) : ‖x‖ = 0 ↔ x = 0 := norm_eq_zero
abbrev EuclideanNormZeroIffOrigin := @theorem_1_37b

theorem theorem_1_37c {k : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    ‖a • x‖ = |a| * ‖x‖ := by simp [norm_smul]
abbrev EuclideanNormScalarMultiplication := @theorem_1_37c

theorem theorem_1_37d {k : ℕ} (x y : EuclideanSpace ℝ (Fin k)) :
    |euclidean_inner x y| ≤ ‖x‖ * ‖y‖ := by
  have h := theorem_1_35 (fun j => (x j : ℂ)) (fun j => (y j : ℂ))
  simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  rw [← EuclideanSpace.real_norm_sq_eq x, ← EuclideanSpace.real_norm_sq_eq y] at h
  change (euclidean_inner x y) ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 at h
  nlinarith [abs_nonneg (euclidean_inner x y), sq_abs (euclidean_inner x y),
    mul_nonneg (norm_nonneg x) (norm_nonneg y)]
abbrev EuclideanSchwarzInequality := @theorem_1_37d

theorem euclidean_norm_add_squared {k : ℕ} (x y : EuclideanSpace ℝ (Fin k)) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * euclidean_inner x y + ‖y‖ ^ 2 := by
  rw [helper_euclidean_inner]; exact norm_add_sq_real x y
abbrev EuclideanSquaredNormOfSum := @euclidean_norm_add_squared

theorem theorem_1_37e {k : ℕ} (x y : EuclideanSpace ℝ (Fin k)) :
    ‖x + y‖ ≤ ‖x‖ + ‖y‖ := by
  have h := (le_abs_self (euclidean_inner x y)).trans (theorem_1_37d x y)
  nlinarith [euclidean_norm_add_squared x y, norm_nonneg (x + y), norm_nonneg x, norm_nonneg y]
abbrev EuclideanTriangleInequality := @theorem_1_37e

theorem theorem_1_37f {k : ℕ} (x y z : EuclideanSpace ℝ (Fin k)) :
    ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  simpa only [sub_add_sub_cancel] using theorem_1_37e (x - y) (y - z)
abbrev EuclideanDistanceTriangleInequality := @theorem_1_37f

@[reducible] noncomputable def remark_1_38_metric (k : ℕ) :
    MetricSpace (EuclideanSpace ℝ (Fin k)) := inferInstance
noncomputable abbrev EuclideanMetricSpace := @remark_1_38_metric

theorem euclidean_distance {k : ℕ} (x y : EuclideanSpace ℝ (Fin k)) :
    dist x y = ‖x - y‖ := dist_eq_norm x y
abbrev EuclideanDistanceIsNormOfDifference := @euclidean_distance

noncomputable def remark_1_38_line : EuclideanSpace ℝ (Fin 1) ≃ ℝ where
  toFun x := x 0
  invFun r := WithLp.toLp 2 (fun _ => r)
  left_inv x := by ext j; exact congrArg x (Subsingleton.elim _ _)
  right_inv r := rfl
noncomputable abbrev EuclideanLineIdentification := @remark_1_38_line

theorem remark_1_38_line_norm (x : EuclideanSpace ℝ (Fin 1)) :
    ‖x‖ = |remark_1_38_line x| := by
  simp [EuclideanSpace.norm_eq, remark_1_38_line, Real.sqrt_sq_eq_abs]
abbrev EuclideanLineNormIsAbsoluteValue := @remark_1_38_line_norm

noncomputable def remark_1_38_plane : EuclideanSpace ℝ (Fin 2) ≃ ℂ where
  toFun x := ⟨x 0, x 1⟩
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  left_inv x := by ext j; fin_cases j <;> rfl
  right_inv z := rfl
noncomputable abbrev EuclideanComplexPlaneIdentification := @remark_1_38_plane

theorem remark_1_38_plane_norm (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ = ‖remark_1_38_plane x‖ := by
  simp [EuclideanSpace.norm_eq, remark_1_38_plane, Complex.norm_def,
    Complex.normSq_apply, Fin.sum_univ_two, Real.norm_eq_abs, pow_two]
abbrev EuclideanPlaneNormIsComplexAbsoluteValue := @remark_1_38_plane_norm

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter01

