import Bruckner.ElementaryRealAnalysis.Chapter07.TaylorFlat
import Bruckner.ElementaryRealAnalysis.Chapter10.Centered
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! §10.5, Exercise 4 (PDF 645), and Note 253 (PDF 663–664).
The function is exactly the two-sided example from Exercise 7.12.6. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Set Filter Polynomial FormalMultilinearSeries
open Chapter07 (FlatExponential exercise_7_12_6_a)
open scoped Topology ContDiff

theorem note_253 {x : ℝ} (hx : x ≠ 0) :
    AnalyticAt ℝ FlatExponential x ∧ ∀ k : ℕ, HasDerivAt (iteratedDeriv k FlatExponential)
      (iteratedDeriv (k + 1) FlatExponential x) x := by
  refine ⟨?_, fun k => (exercise_7_12_6_a k).1 x⟩
  have h : AnalyticAt ℝ (fun t : ℝ => -1 / t ^ 2) x :=
    (analyticAt_const (v := (-1 : ℝ))).div (analyticAt_id.pow 2) (pow_ne_zero _ hx)
  apply h.rexp'.congr
  filter_upwards [eventually_ne_nhds hx] with t ht
  simp [FlatExponential, Chapter07.p493_l19, ht]

abbrev FlatExponentialOffZero := @note_253

/-- The rational multiplier can always be taken to be a polynomial in `1/x`. -/
theorem note_253_1 (k : ℕ) :
    ∃ p : ℝ[X], ∀ x : ℝ, x ≠ 0 →
      iteratedDeriv k FlatExponential x = p.eval x⁻¹ * Real.exp (-1 / x ^ 2) := by
  induction k with
  | zero =>
    exact ⟨1, fun x hx => by simp [FlatExponential, Chapter07.p493_l19, hx]⟩
  | succ k ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨2 * X ^ 3 * p - X ^ 2 * p.derivative, fun x hx => ?_⟩
    have hu := hasDerivAt_inv hx
    have hd := ((p.hasDerivAt x⁻¹).comp x hu).fun_mul ((hu.fun_pow 2).fun_neg.exp)
    have he : iteratedDeriv k FlatExponential =ᶠ[𝓝 x]
        (fun t => p.eval t⁻¹ * Real.exp (-(t⁻¹ ^ 2))) := by
      filter_upwards [eventually_ne_nhds hx] with t ht
      rw [hp t ht, neg_div, one_div, inv_pow]
    rw [iteratedDeriv_succ, (hd.congr_of_eventuallyEq he).deriv]
    simp only [Function.comp_apply, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat,
      neg_div, one_div, ← inv_pow]
    norm_num <;> ring

abbrev FlatDerivativeReciprocalPolynomial := note_253_1

theorem note_253_2 (n : ℕ) :
    Tendsto (fun x : ℝ => 1 / x ^ n * Real.exp (-1 / x ^ 2)) (𝓝[≠] 0) (𝓝 0) := by
  have hx : Tendsto (fun x : ℝ => x ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0)).pow 2)
  have ht := (expNegInvGlue.tendsto_polynomial_inv_mul_zero (X ^ n + 1)).comp hx
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with x hx'
  have hne : x ≠ 0 := hx'
  have he : expNegInvGlue (x ^ 2) = Real.exp (-1 / x ^ 2) := by
    simp [expNegInvGlue, (sq_pos_of_ne_zero hne).not_ge, neg_div, one_div]
  simp only [Function.comp_apply, eval_add, eval_pow, eval_X, eval_one, he,
    Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [one_div, ← inv_pow, ← inv_pow, ← pow_mul, mul_comm 2 n, pow_mul]
  nlinarith only [sq_nonneg (|x⁻¹ ^ n| - 1), sq_abs (x⁻¹ ^ n), sq_nonneg (x⁻¹ ^ n)]

abbrev InversePowersTimesFlatExponentialVanish := note_253_2

theorem note_253_3 (k : ℕ) :
    Tendsto (iteratedDeriv k FlatExponential) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨p, hp⟩ := note_253_1 k
  have ht : Tendsto (fun x : ℝ => p.eval x⁻¹ * Real.exp (-1 / x ^ 2))
      (𝓝[≠] 0) (𝓝 0) := by
    clear hp
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [eval_add, add_mul, zero_add] using hp.add hq
    | monomial n a =>
      simpa only [eval_monomial, mul_assoc, mul_zero, one_div, inv_pow] using
        (note_253_2 n).const_mul a
  exact ht.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx using (hp x hx).symm)

abbrev FlatDerivativesTendToZero := note_253_3

theorem note_253_4 (k : ℕ) : iteratedDeriv k FlatExponential 0 = 0 :=
  tendsto_nhds_unique ((exercise_7_12_6_a k).1 0).continuousAt.continuousWithinAt
    (note_253_3 k)

abbrev FlatDerivativesVanishAtZero := note_253_4

private theorem flatPositiveNearby {U : Set ℝ} (hU : U ∈ 𝓝 (0 : ℝ)) :
    ∃ x ∈ U, 0 < FlatExponential x := by
  obtain ⟨x, hx, hne⟩ := ((show ∀ᶠ x in 𝓝[≠] (0 : ℝ), x ∈ U from
    mem_nhdsWithin_of_mem_nhds hU).and eventually_mem_nhdsWithin).exists
  refine ⟨x, hx, ?_⟩
  rw [FlatExponential, Chapter07.p493_l19, if_pos (show x ≠ 0 from hne)]
  exact Real.exp_pos _

theorem exercise_10_5_4 :
    ContDiff ℝ ∞ FlatExponential ∧
    (∀ k, iteratedDeriv k FlatExponential 0 = 0) ∧
    (∀ U ∈ 𝓝 (0 : ℝ), ¬ RepresentsOn
      (fun k => iteratedDeriv k FlatExponential 0 / (k.factorial : ℝ)) 0 FlatExponential U) ∧
    (∀ c : ℝ, AnalyticAt ℝ FlatExponential c ↔ c ≠ 0) := by
  refine ⟨contDiff_infty.mpr fun n => contDiff_nat_iff_iteratedDeriv.mpr ?_,
    note_253_4, ?_, ?_⟩
  · exact ⟨fun m _ => continuous_iff_continuousAt.mpr fun x =>
      ((exercise_7_12_6_a m).1 x).continuousAt,
      fun m _ x => ((exercise_7_12_6_a m).1 x).differentiableAt⟩
  · intro U hU hs
    obtain ⟨x, hx, hpos⟩ := flatPositiveNearby hU
    have hx' := hs x hx
    simp only [Chapter09.FunctionPartialSum, Chapter09.p562_l05, CenteredTerms,
      definition_10_1, Chapter03.PowerSeriesTerms, Chapter03.p193_l22,
      note_253_4, zero_div, zero_mul, Finset.sum_const_zero] at hx'
    exact hpos.ne (tendsto_nhds_unique tendsto_const_nhds hx')
  · intro c
    constructor
    · rintro ha rfl
      have h := ha.hasFPowerSeriesAt
      have hz : HasFPowerSeriesAt FlatExponential (0 : FormalMultilinearSeries ℝ ℝ ℝ) 0 := by
        rw [← ofScalars_series_eq_zero_of_scalar_zero ℝ ℝ]
        change HasFPowerSeriesAt FlatExponential (ofScalars ℝ (fun _ => (0 : ℝ))) 0
        simpa only [note_253_4, zero_div] using h
      obtain ⟨x, hx, hpos⟩ := flatPositiveNearby (U := {x | FlatExponential x = 0})
        hz.eventually_eq_zero
      exact hpos.ne' hx
    · exact fun hc => (note_253 hc).1

abbrev FlatExponentialAnalyticExactlyOffZero := exercise_10_5_4

end Bruckner.ElementaryRealAnalysis.Chapter10
