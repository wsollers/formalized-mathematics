import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Appendix1

theorem circleArcMetric (θ φ : ℝ) (hθ : 0 ≤ θ) (hθφ : θ ≤ φ) (hφ : φ < 2*Real.pi) :
    dist (θ : AddCircle (2*Real.pi)) (φ : AddCircle (2*Real.pi)) =
      if φ-θ ≤ Real.pi then φ-θ else 2*Real.pi-(φ-θ) := by
  rw [dist_comm,dist_eq_norm,← AddCircle.coe_sub]
  have hp : 0 < 2*Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hd : 0 ≤ φ-θ := sub_nonneg.mpr hθφ
  split_ifs with h
  · rw [(AddCircle.norm_coe_eq_abs_iff _ hp.ne').mpr]
    · exact abs_of_nonneg hd
    · rw [abs_of_nonneg hd,abs_of_pos hp]
      linarith
  · have he : ((φ-θ : ℝ) : AddCircle (2*Real.pi)) =
        ((φ-θ-2*Real.pi : ℝ) : AddCircle (2*Real.pi)) := by
      simp only [AddCircle.coe_sub,AddCircle.coe_period,sub_zero]
    rw [he,(AddCircle.norm_coe_eq_abs_iff _ hp.ne').mpr]
    · rw [abs_of_nonpos (by linarith)]
      ring
    · rw [abs_of_nonpos (by linarith),abs_of_pos hp]
      linarith
abbrev CircleArcMetric := circleArcMetric
end Kaplansky.SetTheoryAndMetricSpaces.Appendix1
