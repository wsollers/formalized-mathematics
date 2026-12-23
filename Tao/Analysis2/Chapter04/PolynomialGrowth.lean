import Tao.Analysis2.Chapter04.ExponentialGrowth
import Tao.Analysis2.Chapter03.IntervalPolynomials

/-! Exercise 4.5.9 (PDF 95). Majorize every monomial by the top
power for x ≥ 1 and apply Exercise 4.5.8 at the scaled argument. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Chapter03 Filter Set

theorem exercise_4_5_9 {P : ℝ → ℝ} (hP : PolynomialOn univ P) {c : ℝ} (hc : 0 < c) :
    ∃ N : ℝ, 0 < N ∧ ∀ x > N, |P x| < eulerNumber ^ (c*x) := by
  obtain ⟨n,d,hd⟩ := hP
  let B := ∑ j ∈ Finset.range (n+1), |d j|
  have hb (x : ℝ) (hx : 1 ≤ x) : |P x| ≤ B*x^(n+1) := by
    have hx' := zero_le_one.trans hx
    rw [hd (mem_univ x),expansion]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold B
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [abs_mul,abs_pow,abs_of_nonneg hx']
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hx (Finset.mem_range.mp hi).le) (abs_nonneg _)
  have ht : Tendsto (fun x : ℝ => c*x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc).mpr tendsto_id
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (((exercise_4_5_8 (n+1) (by omega)).comp ht).eventually
      (eventually_gt_atTop (B/c^(n+1))))
  refine ⟨max N 1,zero_lt_one.trans_le (le_max_right _ _),fun x hx => ?_⟩
  obtain ⟨hxN,hx₁⟩ := max_lt_iff.mp hx
  have hh := (lt_div_iff₀ (pow_pos (mul_pos hc (zero_lt_one.trans hx₁)) (n+1))).mp (hN x hxN.le)
  rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity)] at hh
  exact (hb x hx₁.le).trans_lt hh

abbrev PositiveExponentialOvertakesPolynomial := @exercise_4_5_9

end

end Tao.Analysis2.Chapter04
