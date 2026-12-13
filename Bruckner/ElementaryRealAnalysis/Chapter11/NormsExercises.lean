import Bruckner.ElementaryRealAnalysis.Chapter11.Norms
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.FieldSimp

/-! §11.2, Exercises 1–5. The first argument uses the strictly upper triangular
sum, not a sum over ordered pairs with both orientations counted. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11

open InnerProductGeometry
open scoped RealInnerProductSpace

variable {n : ℕ}

private theorem sumWithTranspose (f : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, (f i j + f j i)) = 2 * ∑ i, ∑ j, f i j := by
  simp only [Finset.sum_add_distrib, two_mul]
  rw [Finset.sum_comm (f := fun i j => f j i)]

theorem exercise_11_2_1 (x y : Rn n) :
    (∑ i, x i * y i) ^ 2 = (∑ i, x i ^ 2) * (∑ i, y i ^ 2) -
      ∑ i, ∑ j with i < j, (x i * y j - x j * y i) ^ 2 := by
  let f (i j : Fin n) := if i < j then (x i * y j - x j * y i) ^ 2 else (0 : ℝ)
  let g (i j : Fin n) := x i ^ 2 * y j ^ 2 - x i * y i * (x j * y j)
  have h : ∀ i j, f i j + f j i = g i j + g j i := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [f, g, if_pos hij, if_neg hij.not_gt]
      ring
    · simp only [f, g, if_neg (lt_irrefl i)]
      ring
    · simp only [f, g, if_pos hji, if_neg hji.not_gt]
      ring
  have hsum : 2 * (∑ i, ∑ j, f i j) = 2 * (∑ i, ∑ j, g i j) := by
    rw [← sumWithTranspose, ← sumWithTranspose]
    simp_rw [h]
  have hg : (∑ i, ∑ j, g i j) =
      (∑ i, x i ^ 2) * (∑ i, y i ^ 2) - (∑ i, x i * y i) ^ 2 := by
    rw [pow_two (∑ i, x i * y i), Fintype.sum_mul_sum, Fintype.sum_mul_sum]
    simp only [g, Finset.sum_sub_distrib]
  rw [hg] at hsum
  simp only [Finset.sum_filter]
  dsimp only [f] at hsum
  linear_combination hsum / 2

abbrev LagrangeIdentityForFiniteCoordinates := @exercise_11_2_1

theorem exercise_11_2_1_cauchy_schwarz (x y : Rn n) :
    |⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖ := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [p668_l05, exercise_11_2_1, mul_pow, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  exact sub_le_self _ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

abbrev CauchySchwarzByLagrangeIdentity := @exercise_11_2_1_cauchy_schwarz

theorem exercise_11_2_2 (x y : Rn n) (a : ℝ) :
    (0 ≤ ‖x‖ ∧ (‖x‖ = 0 ↔ x = 0)) ∧ ‖a • x‖ = |a| * ‖x‖ ∧
    (0 ≤ dist x y ∧ (dist x y = 0 ↔ x = y)) ∧ dist x y = dist y x :=
  ⟨theorem_11_6_i x, theorem_11_6_ii x a, theorem_11_7_i x y, theorem_11_7_ii x y⟩

abbrev VerifyEuclideanNormAndDistanceLaws := @exercise_11_2_2

theorem exercise_11_2_3 (x y : Rn n) : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y

abbrev EuclideanReverseTriangleInequality := @exercise_11_2_3

theorem exercise_11_2_4 (x y : Rn 2) :
    ⟪x, y⟫_ℝ = ‖x‖ * ‖y‖ * Real.cos (angle x y) := by
  have hc := norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle x y
  linear_combination (norm_sub_sq_real x y - hc) / 2

abbrev PlanarDotProductByCosineLaw := exercise_11_2_4

theorem p673_l08 (x y : Rn 2) (hx : x ≠ 0) :
    let u := ‖x‖⁻¹ • x
    let s := ‖y‖ * Real.cos (angle x y)
    ‖u‖ = 1 ∧ (Submodule.span ℝ {x}).starProjection y = s • u ∧ ⟪x, y⟫_ℝ = ‖x‖ * s := by
  have hn := (norm_pos_iff.mpr hx).ne'
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [theorem_11_6_ii, abs_inv, abs_norm, inv_mul_cancel₀ hn]
  · rw [Submodule.starProjection_singleton, smul_smul, exercise_11_2_4]
    congr 1
    change ‖x‖ * ‖y‖ * Real.cos (angle x y) / ‖x‖ ^ 2 =
      ‖y‖ * Real.cos (angle x y) * ‖x‖⁻¹
    field_simp <;> ring
  · rw [exercise_11_2_4, mul_assoc]

abbrev DotProductUsesSignedProjectionLength := p673_l08

theorem p673_l10 (x y : Rn n) (hx : x ≠ 0) (hy : y ≠ 0) :
    0 < ‖x‖ * ‖y‖ ∧ 0 ≤ angle x y ∧ angle x y ≤ Real.pi ∧
    Real.cos (angle x y) = ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖) :=
  ⟨mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy), angle_nonneg _ _, angle_le_pi _ _,
    cos_angle _ _⟩

abbrev CosineOfTheAngleBetweenNonzeroVectors := @p673_l10

theorem exercise_11_2_5 (x y : Rn n) (θ : ℝ)
    (hθ : Real.cos θ = ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖)) : |Real.cos θ| ≤ 1 := by
  rw [hθ]
  exact abs_real_inner_div_norm_mul_norm_le_one x y

abbrev NormalizedDotProductBoundsCosine := @exercise_11_2_5

end Bruckner.ElementaryRealAnalysis.Chapter11
