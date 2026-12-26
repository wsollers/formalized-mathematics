import Tao.Analysis2.Chapter04.IntegratedGeometric
import Tao.Analysis2.Chapter04.HarmonicEndpoints
import Tao.Analysis2.Chapter04.AbelLimit

/-! Theorem 4.5.6(e) and Exercise 4.5.5 (PDF 94–95).
Determine the radius of the logarithm series centered at one.
For Example 4.5.7 test the alternating series at the right endpoint
and apply the right endpoint form of Abel’s theorem. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter Topology

/-- At the right endpoint the magnitudes form the harmonic series
after removing the constant coefficient. This also tests the rescaled
series for the complex logarithm on PDF 101. -/
lemma logarithmNotAbsolutelyConvergentAtTwo :
    ¬ Chapter03.AbsolutelyConvergentNumericalSeries (terms 1 logCoefficients 2) := by
  intro absolute
  have tail := (convergenceAfterConstant (fun n => |terms 1 logCoefficients 2 n|)).mpr absolute
  have harmonic : (fun i => |terms 1 logCoefficients 2 (1+i)|) = harmonicTerm := by
    funext i
    norm_num [terms, PowerTerm, definition_4_1_1, logCoefficients, harmonicTerm,
      Nat.add_comm 1 i, abs_mul, abs_div, abs_pow, abs_of_pos (show 0 < (i : ℝ)+1 by positivity),
      one_div]
  rw [harmonic] at tail
  exact harmonicDivergence tail

theorem theorem_4_5_6_e_radius :
    Expansion (Ioi 0) seriesLog 1 1 logCoefficients ∧ Radius logCoefficients = 1 := by
  have interval : centered 1 1 = Ioo (0 : ℝ) 2 := by norm_num [centered]
  have expansion : Expansion (Ioi 0) seriesLog 1 1 logCoefficients :=
    expansionOfSums zero_lt_one (by rw [interval]; exact Ioo_subset_Ioi_self)
      (fun _ hx => theorem_4_5_6_e_series (interval ▸ hx))
  refine ⟨expansion, le_antisymm ?_ (by simpa using expansion.2.2.1)⟩
  by_contra! larger
  have absolute := theorem_4_1_6_b (a := 1) (x := 2) (c := logCoefficients)
    (by norm_num; exact larger)
  exact logarithmNotAbsolutelyConvergentAtTwo absolute

abbrev LogarithmAnalyticAtOneRadius := theorem_4_5_6_e_radius

abbrev exercise_4_5_5 :=
  And.intro (@theorem_4_5_6_a_derivative) (And.intro (@theorem_4_5_6_a)
    (And.intro (@theorem_4_5_6_b) (And.intro theorem_4_5_6_c
      (And.intro (@theorem_4_5_6_d) (And.intro (@theorem_4_5_6_e) theorem_4_5_6_e_radius)))))

abbrev VerifyLogarithmProperties := exercise_4_5_5

/-- At the endpoint 2 the term of degree n ≥ 1 is (−1)^(n+1)/n.
The alternating test from Exercise 4.1.2(b) starts with a negative
term, so reverse all the signs before restoring the constant term. -/
theorem p094_l23 : Chapter03.NumericalSeriesConverges logCoefficients := by
  have vanishes : Tendsto harmonicTerm atTop (𝓝 0) := by
    unfold harmonicTerm
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨L, limit⟩ := alternatingConvergence (fun i => (harmonicTermPositive i).le)
    harmonicTermDecreases vanishes
  have tail : (fun n => logCoefficients (1+n)) =
      fun n => -(harmonicTerm n * (-1)^(n+1)) := by
    funext n
    rw [logCoefficients, Nat.add_comm 1 n, pow_succ _ (n+1), harmonicTerm, div_eq_mul_inv]
    ring
  apply (convergenceAfterConstant logCoefficients).mp
  rw [tail]
  refine ⟨-L, ?_⟩
  simpa only [Finset.sum_neg_distrib] using limit.neg

abbrev AlternatingLogConverges := p094_l23

/-- At x = 2 the distance from the center is 1. Approach the endpoint
through the open interval where the series represents the logarithm. -/
theorem p094_l28 {L : ℝ} (sum : NumericalSeriesSumsTo logCoefficients L) :
    Tendsto seriesLog (𝓝[Ioo (0 : ℝ) 2] 2) (𝓝 L) := by
  have endpoint : NumericalSeriesSumsTo (fun n => logCoefficients n * (1 : ℝ)^n) L := by
    simpa using sum
  have limit := theorem_4_3_1_right (a := 1) zero_lt_one endpoint
  have interval : centered 1 1 = Ioo (0 : ℝ) 2 := by norm_num [centered]
  rw [interval, show (1 : ℝ) + 1 = 2 by norm_num] at limit
  have expansion : EqOn (PowerSeriesSum 1 logCoefficients) seriesLog (Ioo 0 2) := by
    intro x inside
    exact sumOfConvergentTerms (theorem_4_5_6_e_series inside)
  apply limit.congr'
  filter_upwards [self_mem_nhdsWithin] with x inside
  exact expansion inside

abbrev AlternatingAbelLimit := @p094_l28

end

end Tao.Analysis2.Chapter04
