import Tao.Analysis2.Chapter04.EulerNumber
import Tao.Analysis2.Chapter04.EulerExponents

/-! Proposition 4.5.4 and Exercise 4.5.3 (PDF 93–95).
Natural, integer and rational exponents, followed by rational approximation
and the limits of the exponential at positive and negative infinity. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Filter Topology

theorem p093_l27 : 1 < eulerNumber := exercise_4_5_1_positive zero_lt_one

abbrev EulerNumberGreaterThanOne := p093_l27

lemma rationalSequenceApproaching (x : ℝ) :
    ∃ q : ℕ → ℚ, Tendsto (fun n => (q n : ℝ)) atTop (𝓝 x) := by
  have density (n : ℕ) : ∃ r : ℚ, x < (r : ℝ) ∧ (r : ℝ) < x + 1 / ((n : ℝ) + 1) :=
    exists_rat_btwn (lt_add_of_pos_right _ (by positivity))
  choose q lower upper using density
  have limit := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add x
  rw [add_zero] at limit
  exact ⟨q, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds limit
    (fun n => (lower n).le) (fun n => (upper n).le)⟩

theorem proposition_4_5_4 (x : ℝ) : seriesExp x = eulerNumber ^ x := by
  obtain ⟨q, approaches⟩ := rationalSequenceApproaching x
  have seriesLimit := (theorem_4_5_2_c.1.tendsto x).comp approaches
  apply tendsto_nhds_unique seriesLimit
  apply ((tendsto_const_nhds (x := eulerNumber)).rpow approaches (Or.inl eulerPositive.ne')).congr
  intro n
  exact (exercise_4_5_3_rational (q n)).symm

abbrev ExponentialAsEulerPower := proposition_4_5_4

theorem exercise_4_5_3 (x : ℝ) : seriesExp x = eulerNumber ^ x :=
  proposition_4_5_4 x

abbrev VerifyEulerPowerIdentity := exercise_4_5_3

/-- The integer powers grow at least linearly. The reciprocal law then
controls the opposite end of the real line (PDF 93, lines 27–28). -/
theorem p093_l27_limits :
    Tendsto seriesExp atTop atTop ∧ Tendsto seriesExp atBot (𝓝 0) := by
  have growth : Tendsto seriesExp atTop atTop := by
    have gap : 0 < eulerNumber - 1 := sub_pos.mpr p093_l27
    apply tendsto_atTop.2
    intro bound
    obtain ⟨n, large⟩ := exists_nat_gt ((bound - 1) / (eulerNumber - 1))
    have bernoulli := one_add_mul_le_pow (show -2 ≤ eulerNumber - 1 by linarith) n
    rw [show 1 + (eulerNumber - 1) = eulerNumber by ring] at bernoulli
    filter_upwards [eventually_ge_atTop (n : ℝ)] with x hx
    calc
      bound ≤ 1 + (n : ℝ) * (eulerNumber - 1) := by linarith [(div_lt_iff₀ gap).mp large]
      _ ≤ eulerNumber ^ n := bernoulli
      _ = seriesExp n := (exercise_4_5_3_natural n).symm
      _ ≤ seriesExp x := seriesExpStrictMono.monotone hx
  refine ⟨growth, ((growth.comp tendsto_neg_atBot_atTop).inv_tendsto_atTop).congr ?_⟩
  intro x
  change (seriesExp (-x))⁻¹ = seriesExp x
  rw [(theorem_4_5_2_e.2 x).2, one_div, inv_inv]

abbrev ExponentialLimits := p093_l27_limits

end

end Tao.Analysis2.Chapter04
