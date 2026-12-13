import Bruckner.ElementaryRealAnalysis.Chapter10.Fourier
import Bruckner.ElementaryRealAnalysis.Chapter10.PowerDerivatives
import Bruckner.ElementaryRealAnalysis.Chapter10.Weierstrass
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Topology.Algebra.Polynomial

/-! §10.8, Exercises 11–15 and Notes 257–260. A sequence of approximating
polynomials need not be a sequence of prefixes of one power series. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Filter Set Real Chapter08
open scoped Topology

theorem exercise_10_8_11 :
    ContinuousOn (abs : ℝ → ℝ) (Icc (-1) 1) ∧
    (∃ p : ℕ → Polynomial ℝ, Chapter09.UniformLimitOn
      (fun n x => (p n).eval x) abs (Icc (-1) 1)) ∧
    ¬ ∃ (a : ℕ → ℝ) (c : ℝ),
      Chapter09.UniformSeriesOn (CenteredTerms a c) abs (Icc (-1) 1) := by
  have hc : ContinuousOn (abs : ℝ → ℝ) (Icc (-1) 1) := continuous_abs.continuousOn
  refine ⟨hc, exercise_10_8_10 hc, ?_⟩
  · rintro ⟨a, c, hu⟩
    have hp : RepresentsOn a c abs (Icc (-1) 1) := fun _ hx => hu.tendsto_at hx
    have hm (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : x ∈ ConvergenceSet a c :=
      ⟨|x|, hp x hx⟩
    -- Whichever side contains the center, one endpoint is farther away than zero.
    have hfar : ∃ y ∈ Icc (-1 : ℝ) 1, |0 - c| < |y - c| := by
      rcases le_total c 0 with h | h
      · refine ⟨1, by norm_num, ?_⟩
        rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (by linarith : 0 ≤ 1 - c)]
        linarith
      · refine ⟨-1, by norm_num, ?_⟩
        rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (by linarith : -1 - c ≤ 0)]
        linarith
    obtain ⟨y, hy, hdist⟩ := hfar
    have hr : ENNReal.ofReal |0 - c| < SeriesRadius a :=
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).mpr hdist).trans_le
        (Chapter03.PowerConverges.le_radius (hm y hy))
    have h0 : (0 : ℝ) ∈ Metric.eball c (SeriesRadius a) := by
      rwa [Metric.mem_eball, edist_dist, Real.dist_eq]
    obtain ⟨g, hg, hi⟩ := p627_l19 a c
    apply not_differentiableAt_abs_zero
    apply ((theorem_10_16 (lt_of_le_of_lt bot_le hr) hi).1 0 h0).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one] with x hx
    exact tendsto_nhds_unique (hp x hx) (hg x (hm x hx))

abbrev UniformPolynomialLimitsNeedNotBePowerSeries := exercise_10_8_11

private theorem rationalPolynomialApproximation (a b : ℝ) (q : Polynomial ℝ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ p : Polynomial ℚ, ∀ x ∈ Icc a b,
      |(p.map (Rat.castHom ℝ)).eval x - q.eval x| < δ := by
  induction q using Polynomial.induction_on' generalizing δ with
  | monomial n c =>
    have hc : ContinuousOn (fun x : ℝ => |x ^ n|) (Icc a b) :=
      (continuous_id.pow n).abs.continuousOn
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hc
    have hpos : 0 < |B| + 1 := by positivity
    obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (lt_add_of_pos_right c (div_pos hδ hpos))
    refine ⟨Polynomial.monomial n r, fun x hx => ?_⟩
    rw [Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.eval_monomial]
    change |(r : ℝ) * x ^ n - c * x ^ n| < δ
    rw [← sub_mul, abs_mul, abs_of_pos (sub_pos.mpr hr)]
    have hb : |x ^ n| ≤ B := hB ⟨x, hx, rfl⟩
    exact (mul_le_mul_of_nonneg_left
      (show |x ^ n| ≤ |B| + 1 by linarith [le_abs_self B]) (sub_pos.mpr hr).le).trans_lt
        ((lt_div_iff₀ hpos).mp (by linarith only [hr']))
  | add q₁ q₂ ih₁ ih₂ =>
    obtain ⟨p₁, hp₁⟩ := ih₁ (δ / 2) (half_pos hδ)
    obtain ⟨p₂, hp₂⟩ := ih₂ (δ / 2) (half_pos hδ)
    refine ⟨p₁ + p₂, fun x hx => ?_⟩
    rw [Polynomial.map_add, Polynomial.eval_add, Polynomial.eval_add, add_sub_add_comm]
    exact (abs_add_le _ _).trans_lt ((add_lt_add (hp₁ x hx) (hp₂ x hx)).trans_eq
      (add_halves δ))

theorem note_257 {f : ℝ → ℝ} {a b ε : ℝ} (hf : ContinuousOn f (Icc a b)) (hε : 0 < ε) :
    ∃ (q : Polynomial ℝ) (p : Polynomial ℚ),
      (∀ x ∈ Icc a b, |f x - q.eval x| < ε / 2) ∧
      (∀ x ∈ Icc a b, |(p.map (Rat.castHom ℝ)).eval x - q.eval x| < ε / 2) := by
  obtain ⟨q, hq⟩ := theorem_10_37 hf (half_pos hε)
  obtain ⟨p, hp⟩ := rationalPolynomialApproximation a b q (ε / 2) (half_pos hε)
  exact ⟨q, p, hq, hp⟩

abbrev ApproximateFirstByRealThenRationalCoefficients := @note_257

theorem exercise_10_8_12 {f : ℝ → ℝ} {a b ε : ℝ} (hf : ContinuousOn f (Icc a b))
    (hε : 0 < ε) :
    ∃ p : Polynomial ℚ, ∀ x ∈ Icc a b, |f x - (p.map (Rat.castHom ℝ)).eval x| < ε := by
  obtain ⟨q, p, hq, hp⟩ := note_257 hf hε
  refine ⟨p, fun x hx => ?_⟩
  have hr := hp x hx
  rw [abs_sub_comm] at hr
  exact (abs_sub_le (f x) (q.eval x) _).trans_lt
    ((add_lt_add (hq x hx) hr).trans_eq (add_halves ε))

abbrev RationalCoefficientPolynomialApproximation := @exercise_10_8_12

theorem note_258 (ε : ℝ) (p : Polynomial ℝ) :
    ∃ x : ℝ, ε < |exp x - p.eval x| := by
  obtain ⟨x, hx⟩ := ((p + Polynomial.C ε).tendsto_div_exp_atTop.eventually
    (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))).exists
  have h : (p + Polynomial.C ε).eval x < 1 * exp x := (div_lt_iff₀ (exp_pos x)).mp hx
  rw [Polynomial.eval_add, Polynomial.eval_C, one_mul] at h
  exact ⟨x, (show ε < exp x - p.eval x by linarith).trans_le (le_abs_self _)⟩

abbrev ExponentialExceedsEveryPolynomialByArbitrarilyMuch := note_258

theorem exercise_10_8_13 :
    ∃ f : ℝ → ℝ, Continuous f ∧ ∀ ε : ℝ, 0 < ε →
      ¬ ∃ p : Polynomial ℝ, ∀ x : ℝ, |f x - p.eval x| < ε := by
  refine ⟨exp, continuous_exp, fun ε _ => ?_⟩
  rintro ⟨p, hp⟩
  obtain ⟨x, hx⟩ := note_258 ε p
  exact hx.not_ge (hp x).le

abbrev PolynomialApproximationFailsOnTheWholeLine := exercise_10_8_13

theorem note_259 (ε : ℝ) (p : Polynomial ℝ) :
    ∃ x ∈ Ioo (0 : ℝ) 1, ε < |1 / x - p.eval x| := by
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image
    (p.continuousOn (s := Icc (0 : ℝ) 1))
  let x := 1 / (|B| + |ε| + 2)
  have hx : x ∈ Ioo (0 : ℝ) 1 :=
    ⟨by unfold x; positivity, div_lt_self one_pos (by linarith [abs_nonneg B, abs_nonneg ε])⟩
  have hp : p.eval x ≤ B := hB ⟨x, Ioo_subset_Icc_self hx, rfl⟩
  have he : 1 / x = |B| + |ε| + 2 := one_div_one_div _
  refine ⟨x, hx, lt_of_lt_of_le ?_ (le_abs_self _)⟩
  linarith [le_abs_self B, le_abs_self ε]

abbrev ReciprocalEscapesPolynomialBoundsNearZero := note_259

theorem exercise_10_8_14 :
    ∃ f : ℝ → ℝ, ContinuousOn f (Ioo 0 1) ∧ ∀ ε : ℝ, 0 < ε →
      ¬ ∃ p : Polynomial ℝ, ∀ x ∈ Ioo 0 1, |f x - p.eval x| < ε := by
  refine ⟨fun x => 1 / x, continuousOn_const.div continuousOn_id (fun _ hx => hx.1.ne'),
    fun ε _ => ?_⟩
  rintro ⟨p, hp⟩
  obtain ⟨x, hx, h⟩ := note_259 ε p
  exact h.not_ge (hp x hx).le

abbrev PolynomialApproximationCanFailOnAnOpenInterval := exercise_10_8_14

private theorem polynomialMomentsVanish {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hm : ∀ n : ℕ, (∫ x in (0 : ℝ)..1, f x * x ^ n) = 0) (p : Polynomial ℝ) :
    (∫ x in (0 : ℝ)..1, f x * p.eval x) = 0 := by
  induction p using Polynomial.induction_on' with
  | monomial n c =>
    have he (x : ℝ) : f x * (c * x ^ n) = c * (f x * x ^ n) := mul_left_comm _ _ _
    simp_rw [Polynomial.eval_monomial, he]
    rw [intervalIntegral.integral_const_mul, hm, mul_zero]
  | add p q hp hq =>
    have hi (r : Polynomial ℝ) :
        IntervalIntegrable (fun x => f x * r.eval x) MeasureTheory.volume 0 1 :=
      (hf.mul r.continuousOn).intervalIntegrable_of_Icc zero_le_one
    simp_rw [Polynomial.eval_add, mul_add]
    rw [intervalIntegral.integral_add (hi p) (hi q), hp, hq, add_zero]

theorem note_260 {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hm : ∀ n : ℕ, (∫ x in (0 : ℝ)..1, f x * x ^ n) = 0) :
    (∀ p : Polynomial ℝ, (∫ x in (0 : ℝ)..1, f x * p.eval x) = 0) ∧
      EqOn f (fun _ => 0) (Icc 0 1) := by
  have hpoly := polynomialMomentsVanish hf hm
  refine ⟨hpoly, ?_⟩
  intro x hx
  change f x = 0
  by_contra hn
  have hI : 0 < ∫ y in (0 : ℝ)..1, f y * f y :=
    intervalIntegral.integral_pos zero_lt_one (hf.mul hf)
      (fun y _ => mul_self_nonneg (f y)) ⟨x, hx, mul_self_pos.mpr hn⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hf.abs
  have hpos : 0 < |M| + 1 := by positivity
  obtain ⟨p, hp⟩ := theorem_10_37 hf (div_pos hI hpos)
  have hs : ContinuousOn (fun y => f y * f y) (Icc 0 1) := hf.mul hf
  have hq : ContinuousOn (fun y => f y * p.eval y) (Icc 0 1) := hf.mul p.continuousOn
  obtain ⟨t, ht, _, hle⟩ := Chapter09.p592_l74 zero_lt_one hs hq
  rw [hpoly p, sub_zero, abs_of_pos hI, sub_zero, one_mul, ← mul_sub, abs_mul] at hle
  have hb : |f t| ≤ M := hM ⟨t, ht, rfl⟩
  have hlt := (lt_div_iff₀ hpos).mp (hp t ht)
  rw [mul_comm] at hlt
  exact hlt.not_ge (hle.trans (mul_le_mul_of_nonneg_right
    (by linarith [le_abs_self M]) (abs_nonneg _)))

abbrev OrthogonalityToPolynomialsForcesContinuousFunctionsToVanish := @note_260

theorem exercise_10_8_15 {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hm : ∀ n : ℕ, HasRiemannIntegral (fun x => f x * x ^ n) 0 1 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, f x = 0 := by
  have hz := (note_260 hf (fun n => (theorem_8_17_value (hm n)).2.symm)).2
  exact fun _ hx => hz hx

abbrev VanishingPowerMomentsDetermineTheZeroFunction := @exercise_10_8_15

end Bruckner.ElementaryRealAnalysis.Chapter10
