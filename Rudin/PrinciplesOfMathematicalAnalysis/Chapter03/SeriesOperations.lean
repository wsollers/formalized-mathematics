import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.SummationByParts
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology

def remarks_3_46_conditional {E : Type*} [NormedAddCommGroup E] (a : ℕ → E) : Prop :=
  definition_3_21_converges a ∧ ¬ absolute_convergence a
abbrev NonabsoluteConvergence := @remarks_3_46_conditional

theorem remarks_3_46_positive (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) :
    absolute_convergence a ↔ definition_3_21_converges a := by
  simp only [absolute_convergence,Real.norm_eq_abs,abs_of_nonneg (ha _)]
abbrev NonnegativeSeriesConvergenceIsAbsolute := @remarks_3_46_positive

theorem remarks_3_46_alternating_harmonic :
    remarks_3_46_conditional (fun n : ℕ => (-1:ℝ)^n/(n+1)) := by
  have ht : Tendsto (fun n : ℕ => (1:ℝ)/(n+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hm : Antitone (fun n : ℕ => (1:ℝ)/(n+1)) := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  constructor
  · apply (helper_series_cauchy_iff _).mpr
    simpa only [div_eq_mul_inv,one_mul] using hm.cauchySeq_alternating_series_of_tendsto_zero ht
  · intro h
    have he (n : ℕ) : ‖(-1:ℝ)^n/(n+1)‖ = 1/(n+1) := by
      simp [norm_div,norm_pow,Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ) ≤ n+1 by positivity)]
    have hh : definition_3_21_converges (fun n : ℕ => (1:ℝ)/(n+1)) := by
      simpa only [absolute_convergence,he] using h
    exact theorem_3_23_harmonic.2 hh
abbrev AlternatingHarmonicIsConditionallyConvergent := @remarks_3_46_alternating_harmonic

theorem theorem_3_47 (a b : ℕ → ℂ) (A B c : ℂ)
    (ha : definition_3_21 a A) (hb : definition_3_21 b B) :
    definition_3_21 (fun n => a n+b n) (A+B) ∧
    definition_3_21 (fun n => c*a n) (c*A) := by
  constructor
  · apply (helper_series_limit_iff _ _).mpr
    simpa only [Finset.sum_add_distrib] using
      ((helper_series_limit_iff _ _).mp ha).add ((helper_series_limit_iff _ _).mp hb)
  · apply (helper_series_limit_iff _ _).mpr
    simpa only [← Finset.mul_sum] using ((helper_series_limit_iff _ _).mp ha).const_mul c
abbrev AdditionAndScalingOfConvergentSeries := @theorem_3_47

def definition_3_48 (a b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n+1), a k*b (n-k)
abbrev CauchyProductCoefficients := @definition_3_48


theorem helper_cauchy_sqrt_bound (n k : ℕ) (hk : k ≤ n) :
    (2:ℝ)/(n+2) ≤ 1/Real.sqrt (((n-k:ℕ):ℝ)+1) / Real.sqrt ((k:ℝ)+1) := by
  have he : ((n-k:ℕ):ℝ)+(k:ℝ)=(n:ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
  have hx : 0 < Real.sqrt (((n-k:ℕ):ℝ)+1) := Real.sqrt_pos.2 (by positivity)
  have hy : 0 < Real.sqrt ((k:ℝ)+1) := Real.sqrt_pos.2 (by positivity)
  have hx2 := Real.sq_sqrt (show (0:ℝ) ≤ ((n-k:ℕ):ℝ)+1 by positivity)
  have hy2 := Real.sq_sqrt (show (0:ℝ) ≤ (k:ℝ)+1 by positivity)
  rw [div_div]
  apply (div_le_div_iff₀ (by positivity) (mul_pos hx hy)).2
  nlinarith [sq_nonneg (Real.sqrt (((n-k:ℕ):ℝ)+1)-Real.sqrt ((k:ℝ)+1))]
abbrev ReciprocalSquareRootProductLowerBound := @helper_cauchy_sqrt_bound

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
