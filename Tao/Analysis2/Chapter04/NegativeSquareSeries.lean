import Tao.Analysis2.Chapter04.PowerSeriesIntegral
import Tao.Analysis2.Chapter03.IntegratedPowers

/-! Exercise 4.7.9 (PDF 105). Substitute the negative square in the
geometric series and integrate term by term as in Theorem 4.5.6(e). -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Chapter03 Set

def oddCoefficient (n : ℕ) := (-1:ℝ)^n / (2*(n:ℝ)+1)

theorem arcPowerIntegral (n : ℕ) {a b : ℝ} (h : a ≤ b) :
    RiemannArea (fun t => (-t^2)^n) a b
      (oddCoefficient n * (b^(2*n+1) - a^(2*n+1))) := by
  have area := integratedPowerTerm 0 (fun _ => (-1)^n) (2*n) h
  have equal : PowerTerm 0 (fun _ => (-1)^n) (2*n) = fun t => (-t^2)^n := by
    funext t
    rw [PowerTerm, definition_4_1_1, sub_zero, show -t^2 = -1*t^2 by ring, mul_pow, ← pow_mul]
  rw [equal, sub_zero, sub_zero] at area
  push_cast at area
  rw [oddCoefficient, div_mul_eq_mul_div]
  exact area

theorem arcSeriesDifference {F : ℝ → ℝ} (slope : ∀ t, HasDerivAt F (1/(1+t^2)) t)
    {a b : ℝ} (ha : -1 < a) (h : a ≤ b) (hb : b < 1) :
    NumericalSeriesSumsTo (fun n => oddCoefficient n * (b^(2*n+1) - a^(2*n+1)))
      (F b - F a) := by
  have inside : max |a| |b| < 1 := max_lt (abs_lt.mpr ⟨ha, h.trans_lt hb⟩)
    (abs_lt.mpr ⟨ha.trans_le h, hb⟩)
  obtain ⟨r, larger, smaller⟩ := exists_between inside
  have positive := (abs_nonneg a).trans_lt (max_lt_iff.mp larger).1
  have segment (x : ↥(Icc a b)) : -(x:ℝ)^2 ∈ centeredSegment r := by
    obtain ⟨left, right⟩ := max_lt_iff.mp larger
    have bound : |(x:ℝ)| < r := abs_lt.mpr
      ⟨(abs_lt.mp left).1.trans_le x.property.1, x.property.2.trans_lt (abs_lt.mp right).2⟩
    have square : (x:ℝ)^2 < r := by nlinarith [sq_abs (x:ℝ), abs_nonneg (x:ℝ)]
    exact ⟨by linarith, by nlinarith [sq_nonneg (x:ℝ)]⟩
  have uniform : UniformSeries (fun n (x : ↥(Icc a b)) => (-(x:ℝ)^2)^(n-1))
      (fun x => 1/(1+(x:ℝ)^2)) := by
    intro ε hε
    obtain ⟨N, start, near⟩ := p068_l55 positive smaller ε hε
    refine ⟨N, start, fun n hn x => ?_⟩
    simpa only [powersFromZero, sub_neg_eq_add] using! near n hn ⟨_, segment x⟩
  let area (n : ℕ) := oddCoefficient (n-1) * (b^(2*(n-1)+1) - a^(2*(n-1)+1))
  have term (n : ℕ) (_ : 0 < n) :
      ClosedIntervalArea (fun t => (-t^2)^(n-1)) a b (area n) := by
    rw [ClosedIntervalArea, if_pos h]
    exact arcPowerIntegral (n-1) h
  obtain ⟨L, integral, limit⟩ := corollary_3_6_2 (F := fun n x => (-x^2)^(n-1))
    (f := fun t => 1/(1+t^2)) term uniform
  rw [ClosedIntervalArea, if_pos h] at integral
  have continuous : ContinuousOn (fun t : ℝ => 1/(1+t^2)) (Icc a b) :=
    continuousOn_const.div (continuousOn_const.add (continuousOn_id.pow 2)) (by
      intro t _
      change 1 + t^2 ≠ 0
      positivity)
  have primitive := areaByPrimitive h continuous (fun t _ => slope t)
  rw [← integral.lower.unique primitive.lower]
  exact limit

theorem negativeSquareSeries {F : ℝ → ℝ} (slope : ∀ t, HasDerivAt F (1/(1+t^2)) t)
    (zero : F 0 = 0) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    NumericalSeriesSumsTo (fun n => oddCoefficient n * x^(2*n+1)) (F x) := by
  rcases le_total 0 x with right | left
  · have forward := arcSeriesDifference slope (by norm_num) right hx.2
    simpa [zero] using forward
  · have backward := arcSeriesDifference slope hx.1 left zero_lt_one
    simpa [NumericalSeriesSumsTo, zero, Finset.sum_neg_distrib] using backward.neg

end

end Tao.Analysis2.Chapter04
