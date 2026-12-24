import Tao.Analysis2.Chapter03.UniformRiemannLimit
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Example 3.6.3, PDF 68. The integral of each power in the geometric series. -/

namespace Tao.Analysis2.Chapter03

theorem p068_l74 {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ClosedIntervalArea (fun x => x^n) 0 r (r^(n+1)/((n : ℝ)+1)) := by
  let primitive (x : ℝ) := x^(n+1)/((n : ℝ)+1)
  have derivative (x : ℝ) : HasDerivAt primitive (x^n) x := by
    apply ((hasDerivAt_pow (n+1) x).div_const ((n : ℝ)+1)).congr_deriv
    simp
    field_simp
  have continuous : Continuous (fun x : ℝ => x^n) := continuous_id.pow n
  have area := RiemannArea.ofDerivativeOn hr continuous.continuousOn
    (fun x _ => derivative x)
  rw [ClosedIntervalArea, if_pos hr.le]
  simpa [primitive] using area

abbrev IntegralOfEachPower := @p068_l74

end Tao.Analysis2.Chapter03
