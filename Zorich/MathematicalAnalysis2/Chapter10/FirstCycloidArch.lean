import Zorich.MathematicalAnalysis2.Chapter10.CycloidScales

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real

-- PDF 111:28–30. Compare candidates by their travel times.
-- On the first arch each ray from the origin meets the
-- cycloid just once. Its horizontal-to-depth ratio increases.
def cycloidRatio (t : ℝ) := (t - sin t) / (1 - cos t)

theorem firstArchDepthPositive {t : ℝ} (inside : t ∈ Ioo 0 (2 * π)) :
    0 < 1 - cos t := by
  have half : 0 < sin (t / 2) := sin_pos_of_pos_of_lt_pi
    (by linarith [inside.1]) (by linarith [inside.2])
  have identity := cos_two_mul_eq_one_sub (t / 2)
  rw [mul_div_cancel₀ t (by norm_num : (2 : ℝ) ≠ 0)] at identity
  rw [identity, sub_sub_cancel]
  positivity

private theorem halfAngleEstimate {u : ℝ} (positive : 0 < u) (small : u < π) :
    0 < sin u - u * cos u := by
  let F := fun x => sin x - x * cos x
  have derivative (x : ℝ) : HasDerivAt F (x * sin x) x := by
    have result := (hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (hasDerivAt_cos x))
    rw [show cos x - (1 * cos x + x * -sin x) = x * sin x by ring] at result
    exact result
  obtain ⟨x, inside, value⟩ := exists_hasDerivAt_eq_slope F (fun t => t * sin t) positive
    (fun t _ => (derivative t).continuousAt.continuousWithinAt) (fun t _ => derivative t)
  have strict := mul_pos inside.1 (sin_pos_of_pos_of_lt_pi inside.1 (inside.2.trans small))
  rw [value] at strict
  simp only [F, sin_zero, zero_mul, sub_zero] at strict
  exact (div_pos_iff_of_pos_right positive).mp strict

theorem cycloidRatioIncreasing : StrictMonoOn cycloidRatio (Ioo 0 (2 * π)) := by
  have continuous : ContinuousOn cycloidRatio (Ioo 0 (2 * π)) :=
    (continuousOn_id.sub continuous_sin.continuousOn).div
      (continuousOn_const.sub continuous_cos.continuousOn)
      (fun _ member => (firstArchDepthPositive member).ne')
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) continuous
  intro t interior
  have inside := interior_subset interior
  have positive := firstArchDepthPositive inside
  have quotient := ((hasDerivAt_id' t).sub (hasDerivAt_sin t)).div
    ((hasDerivAt_cos t).const_sub 1) positive.ne'
  have numerator : 0 < (1 - cos t) * (1 - cos t) - (t - sin t) * sin t := by
    have half : 0 < t / 2 := by linarith [inside.1]
    have small : t / 2 < π := by linarith [inside.2]
    have strict := mul_pos (sin_pos_of_pos_of_lt_pi half small) (halfAngleEstimate half small)
    have doubleCos := cos_two_mul_eq_one_sub (t / 2)
    have doubleSin := sin_two_mul (t / 2)
    rw [mul_div_cancel₀ t (by norm_num : (2 : ℝ) ≠ 0)] at doubleCos doubleSin
    have total := sin_sq_add_cos_sq t
    rw [doubleSin] at total ⊢
    nlinarith
  rw [neg_neg] at quotient
  exact quotient.deriv.symm ▸ div_pos numerator (sq_pos_of_pos positive)

end
end Zorich.MathematicalAnalysis2.Chapter10
