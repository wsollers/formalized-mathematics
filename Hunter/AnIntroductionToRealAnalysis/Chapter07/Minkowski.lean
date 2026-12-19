import Hunter.AnIntroductionToRealAnalysis.Chapter07.Norms
import Mathlib.Analysis.Real.Sqrt

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter07

variable {n : ℕ}

theorem p107_l38 (x y : Fin n → ℝ) :
    |∑ i, x i * y i| ≤ ∑ i, |x i| * |y i| := by
  simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun i => x i * y i) Finset.univ

abbrev AbsoluteDotMajorant := @p107_l38

theorem p107_l41 (x y : Fin n → ℝ) (a b : ℝ) :
    0 ≤ ∑ i, (a * x i - b * y i) ^ 2 :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

abbrev NonnegativeQuadraticSum := @p107_l41

theorem p107_l47 (x y : Fin n → ℝ) (a b : ℝ) :
    2 * a * b * (∑ i, x i * y i) ≤
      a ^ 2 * (∑ i, x i ^ 2) + b ^ 2 * (∑ i, y i ^ 2) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [sq_nonneg (a * x i - b * y i)]

abbrev WeightedDotEstimate := @p107_l47

theorem p107_l64 (x y : Fin n → ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    let a := √(∑ i, y i ^ 2)
    let b := √(∑ i, x i ^ 2)
    0 < a ∧ 0 < b ∧ a ^ 2 * (∑ i, x i ^ 2) = b ^ 2 * (∑ i, y i ^ 2) ∧
      (a ^ 2 * (∑ i, x i ^ 2) + b ^ 2 * (∑ i, y i ^ 2)) / (2 * a * b) = b * a := by
  have pos (u : Fin n → ℝ) (hu : u ≠ 0) : 0 < √(∑ i, u i ^ 2) := by
    have h : (WithLp.toLp 2 u : E n) ≠ 0 := by simpa using hu
    simpa only [EuclideanSpace.norm_eq, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs] using
      (norm_pos_iff.mpr h)
  let a := √(∑ i, y i ^ 2)
  let b := √(∑ i, x i ^ 2)
  have ha : 0 < a := pos y hy
  have hb : 0 < b := pos x hx
  have ha' : a ^ 2 = ∑ i, y i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hb' : b ^ 2 = ∑ i, x i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨ha, hb, ?_, ?_⟩
  · change a ^ 2 * _ = b ^ 2 * _
    rw [ha', hb', mul_comm]
  · apply (div_eq_iff (show 2 * a * b ≠ 0 by positivity)).2
    change a ^ 2 * _ + b ^ 2 * _ = b * a * (2 * a * b)
    rw [← ha', ← hb']
    ring

abbrev BalancedQuadraticWeights := @p107_l64

theorem theorem_7_54 (x y : Fin n → ℝ) :
    |∑ i, x i * y i| ≤ √(∑ i, x i ^ 2) * √(∑ i, y i ^ 2) := by
  apply (p107_l38 x y).trans
  simpa only [sq_abs] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |x i|) (fun i => |y i|)

abbrev FiniteCauchySchwarz := @theorem_7_54

theorem p108_l03 (x y : Fin n → ℝ) :
    (∑ i, (x i + y i) ^ 2) =
      (∑ i, x i ^ 2) + 2 * (∑ i, x i * y i) + (∑ i, y i ^ 2) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

abbrev SquareOfCoordinateSum := @p108_l03

theorem p108_l23 (x y : Fin n → ℝ) :
    (∑ i, (x i + y i) ^ 2) ≤ (√(∑ i, x i ^ 2) + √(∑ i, y i ^ 2)) ^ 2 := by
  have hx : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hy : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [p108_l03, add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
  nlinarith [(le_abs_self _).trans (theorem_7_54 x y)]

abbrev SquaredEuclideanTriangle := @p108_l23

theorem corollary_7_55 (x y : Fin n → ℝ) :
    √(∑ i, (x i + y i) ^ 2) ≤ √(∑ i, x i ^ 2) + √(∑ i, y i ^ 2) :=
  (Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr
    (p108_l23 x y)

abbrev EuclideanMinkowski := @corollary_7_55

theorem p098_l24 (x z y : E n) : dist x y ≤ dist x z + dist z y := by
  simp only [(example_7_5 n).2]
  simpa only [sub_add_sub_cancel] using
    corollary_7_55 (fun i => x i - z i) (fun i => z i - y i)

abbrev TriangleFromMinkowski := @p098_l24

end Hunter.AnIntroductionToRealAnalysis.Chapter07
