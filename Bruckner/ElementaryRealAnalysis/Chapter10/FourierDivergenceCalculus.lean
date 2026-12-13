import Bruckner.ElementaryRealAnalysis.Chapter10.FourierDivergence
import Bruckner.ElementaryRealAnalysis.Chapter10.Fejer
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! §10.8.3, PDF 655:36–39. Even the **unaveraged** partial sums can
be integrated on subintervals. Differentiation is meant here in the
weak sense, tested against differentiable functions with matching
endpoints. No pointwise derivative of the original function is assumed. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Filter Real Set Chapter08
open scoped Topology

variable {f : ℝ → ℝ}

private theorem sumContinuous (f : ℝ → ℝ) (n : ℕ) : Continuous (FourierPartial f n) :=
  p653_l26 _ _ n

private theorem errorAgainstPrefix (hf : Continuous f) {j n : ℕ} (hj : j ≤ n) :
    (∫ t in -π..π, FourierPartial f j t * (FourierPartial f n t - f t)) = 0 := by
  let u (t : ℝ) := FourierPartial f n t - f t
  have hu : Continuous u := (sumContinuous f n).sub hf
  obtain ⟨h₀, hs⟩ := p653_l55 (CosineCoeff f) (SineCoeff f) n
  have hmean : (∫ t in -π..π, u t) = 0 := by
    have hv := (theorem_8_17_value (p654_l32 hf.continuousOn 0).1).2
    simp only [Nat.cast_zero, zero_mul, cos_zero, mul_one] at hv
    unfold u FourierPartial definition_10_35
    rw [intervalIntegral.integral_sub ((sumContinuous f n).intervalIntegrable _ _)
      (hf.intervalIntegrable _ _), h₀, mul_comm _ π, hv, sub_self]
  have vanish (w : ℝ → ℝ) (hw : Continuous w)
      (he : (∫ t in -π..π, FourierPartial f n t * w t) = ∫ t in -π..π, f t * w t) :
      (∫ t in -π..π, w t * u t) = 0 := by
    have eq : (fun t => w t * u t) =
        fun t => FourierPartial f n t * w t - f t * w t := by
      funext t
      unfold u
      ring
    rw [eq, intervalIntegral.integral_sub (f := fun t => FourierPartial f n t * w t) (g := fun t => f t * w t) (((sumContinuous f n).mul hw).intervalIntegrable _ _)
      ((hf.mul hw).intervalIntegrable _ _), he, sub_self]
  change (∫ t in -π..π, TrigPartial (CosineCoeff f) (SineCoeff f) j t * u t) = 0
  rw [p653_l33 _ _ j u hu, hmean, mul_zero, zero_add]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hkn : k + 1 ≤ n := (Nat.succ_le_of_lt (Finset.mem_range.mp hk)).trans hj
  have hw : Continuous (fun t : ℝ => ((k + 1 : ℕ) : ℝ) * t) := continuous_const.mul continuous_id
  obtain ⟨h₁, h₂⟩ := p653_l35 (CosineCoeff f) (SineCoeff f) (Nat.succ_pos k) hkn
  obtain ⟨hc, hsin⟩ := p654_l32 hf.continuousOn (k + 1)
  have ec := vanish _ (Real.continuous_cos.comp hw) ((h₁.trans h₂).trans
    ((mul_comm _ π).trans (theorem_8_17_value hc).2))
  have es := vanish _ (Real.continuous_sin.comp hw) ((hs (k + 1) (Nat.succ_pos k) hkn).trans
    ((mul_comm _ π).trans (theorem_8_17_value hsin).2))
  simp only [Function.comp_apply] at ec es
  rw [ec, es, mul_zero, mul_zero, add_zero]

private theorem errorAgainstDifference (hf : Continuous f) (n : ℕ) :
    (∫ t in -π..π, (FourierPartial f n t - FejerMean f n t) *
      (FourierPartial f n t - f t)) = 0 := by
  let u (t : ℝ) := FourierPartial f n t - f t
  let v (j : ℕ) (t : ℝ) := FourierPartial f j t * u t
  have hu : Continuous u := (sumContinuous f n).sub hf
  have hv (j : ℕ) : Continuous (v j) := (sumContinuous f j).mul hu
  have hz (j : ℕ) (hj : j ≤ n) : (∫ t in -π..π, v j t) = 0 := errorAgainstPrefix hf hj
  have hc : Continuous (fun t => (∑ j ∈ Finset.range (n + 1), v j t) / ((n : ℝ) + 1)) :=
    (continuous_finsetSum _ (fun j _ => hv j)).div_const _
  have he (t : ℝ) : (FourierPartial f n t - FejerMean f n t) * (FourierPartial f n t - f t) =
      v n t - (∑ j ∈ Finset.range (n + 1), v j t) / ((n : ℝ) + 1) := by
    change (FourierPartial f n t - (∑ j ∈ Finset.range (n + 1), FourierPartial f j t) /
      ((n : ℝ) + 1)) * u t = _
    rw [sub_mul, div_mul_eq_mul_div₀, Finset.sum_mul] <;> rfl
  simp_rw [he]
  rw [intervalIntegral.integral_sub ((hv n).intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    hz n le_rfl, intervalIntegral.integral_div,
    intervalIntegral.integral_finsetSum (f := v) (fun j _ => (hv j).intervalIntegrable _ _),
    Finset.sum_eq_zero (fun j hj => hz j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))),
    zero_div, sub_zero]

/-- If the Fejér mean is within δ of f, then the mean absolute error
of the ordinary sum is at most δ. The cross term integrates to zero. -/
private theorem errorIntegralBound (hf : Continuous f) {n : ℕ} {δ : ℝ} (hd : 0 < δ)
    (h : ∀ t ∈ Icc (-π) π, |FejerMean f n t - f t| < δ) :
    (∫ t in -π..π, |FourierPartial f n t - f t|) ≤ 2 * π * δ := by
  let u (t : ℝ) := FourierPartial f n t - f t
  let v (t : ℝ) := (FourierPartial f n t - FejerMean f n t) * u t
  have hu : Continuous u := (sumContinuous f n).sub hf
  have hm : Continuous (FejerMean f n) :=
    (continuous_finsetSum (f := FourierPartial f) (Finset.range (n + 1))
      (fun j _ => sumContinuous f j)).div_const ((n : ℝ) + 1)
  have hv : Continuous v := ((sumContinuous f n).sub hm).mul hu
  have hz : (∫ t in -π..π, v t) = 0 := errorAgainstDifference hf n
  have hb : (∫ t in -π..π, δ * |u t|) ≤ ∫ t in -π..π, δ ^ 2 + v t := by
    refine intervalIntegral.integral_mono_on (neg_lt_self pi_pos).le
      ((continuous_const.mul hu.abs).intervalIntegrable _ _)
      ((continuous_const.add hv).intervalIntegrable _ _) ?_
    intro t ht
    have hc : (FejerMean f n t - f t) * u t ≤ δ * |u t| := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (h t ht).le (abs_nonneg _)
    have he : v t = (u t - (FejerMean f n t - f t)) * u t := by
      unfold v u
      ring
    rw [he]
    nlinarith only [hc, sq_nonneg (|u t| - δ), sq_abs (u t)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const
    (hv.intervalIntegrable _ _), hz, intervalIntegral.integral_const, smul_eq_mul] at hb
  exact (mul_le_mul_iff_right₀ hd).mp (hb.trans_eq (by ring))

private theorem errorIntegralTendsToZero (hf : Continuous f) (he : f (-π) = f π) :
    Tendsto (fun n => ∫ t in -π..π, |FourierPartial f n t - f t|) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd : 0 < ε / (4 * π) := by positivity
  obtain ⟨N, hN⟩ := (Chapter09.definition_9_9_iff ..).mp
    (theorem_10_36 hf.continuousOn he) _ hd
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnn : 0 ≤ ∫ t in -π..π, |FourierPartial f n t - f t| :=
    intervalIntegral.integral_nonneg_of_forall (neg_lt_self pi_pos).le (fun _ => abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  apply (errorIntegralBound hf hd (hN n hn)).trans_lt
  rw [show 2 * π * (ε / (4 * π)) = ε / 2 by field_simp [pi_ne_zero] <;> ring]
  exact half_lt_self hε

private theorem weightedIntegralLimit (hf : Continuous f) (he : f (-π) = f π)
    {a b : ℝ} (ha : -π ≤ a) (hab : a ≤ b) (hb : b ≤ π) {w : ℝ → ℝ} (hw : Continuous w) :
    Tendsto (fun n => ∫ t in a..b, w t * FourierPartial f n t)
      atTop (𝓝 (∫ t in a..b, w t * f t)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hw.continuousOn : ContinuousOn w (Icc (-π) π))
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM a ⟨ha, hab.trans hb⟩)
  have ht := (errorIntegralTendsToZero hf he).const_mul M
  rw [mul_zero] at ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  let u (t : ℝ) := FourierPartial f n t - f t
  have hu : Continuous u := (sumContinuous f n).sub hf
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (f := fun t => w t * FourierPartial f n t) (g := fun t => w t * f t)
    ((hw.mul (sumContinuous f n)).intervalIntegrable _ _) ((hw.mul hf).intervalIntegrable _ _)]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∫ t in a..b, |w t * u t| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ t in a..b, M * |u t| := by
      refine intervalIntegral.integral_mono_on hab ((hw.mul hu).abs.intervalIntegrable _ _)
        ((continuous_const.mul hu.abs).intervalIntegrable _ _) ?_
      intro t ht'
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (by
        rw [← Real.norm_eq_abs]
        exact hM t ⟨ha.trans ht'.1, ht'.2.trans hb⟩) (abs_nonneg _)
    _ = M * ∫ t in a..b, |u t| := intervalIntegral.integral_const_mul _ _
    _ ≤ M * ∫ t in -π..π, |u t| := mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_interval ha hab hb
        (Eventually.of_forall (fun t => abs_nonneg (u t))) (hu.abs.intervalIntegrable _ _)) hM₀
    _ < ε := hn

theorem p655_l38_integral (hf : Continuous f) (he : f (-π) = f π)
    {a b : ℝ} (ha : -π ≤ a) (hab : a ≤ b) (hb : b ≤ π) :
    Tendsto (fun n => ∫ t in a..b, FourierPartial f n t) atTop (𝓝 (∫ t in a..b, f t)) := by
  simpa only [one_mul] using weightedIntegralLimit hf he ha hab hb
    (w := fun _ => 1) continuous_const

abbrev FourierSeriesIntegratesOnEverySubinterval := @p655_l38_integral

private theorem prefixDerivative (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (FourierPartial f n)
      (TrigPartial (fun j => (j : ℝ) * SineCoeff f j)
        (fun j => -(j : ℝ) * CosineCoeff f j) n x) x := by
  let A (k : ℕ) (t : ℝ) :=
    CosineCoeff f (k + 1) * cos (((k : ℝ) + 1) * t) +
    SineCoeff f (k + 1) * sin (((k : ℝ) + 1) * t)
  let B (k : ℕ) := ((k : ℝ) + 1) * SineCoeff f (k + 1) * cos (((k : ℝ) + 1) * x) +
    (-((k : ℝ) + 1) * CosineCoeff f (k + 1)) * sin (((k : ℝ) + 1) * x)
  have hd (k : ℕ) : HasDerivAt (A k) (B k) x := by
    have hk := (hasDerivAt_id' x).const_mul ((k : ℝ) + 1)
    apply ((hk.cos.const_mul (CosineCoeff f (k + 1))).fun_add
      (hk.sin.const_mul (SineCoeff f (k + 1)))).congr_deriv
    unfold B
    ring
  have h := (HasDerivAt.fun_sum (u := Finset.range n)
    (A := A) (A' := B) (fun k _ => hd k)).const_add (CosineCoeff f 0 / 2)
  simpa only [FourierPartial, definition_10_35, TrigPartial, p652_l07,
    Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, zero_div, zero_add, A, B] using h

theorem p655_l38_derivative (hf : Continuous f) (he : f (-π) = f π)
    {φ ψ : ℝ → ℝ} (hd : ∀ t, HasDerivAt φ (ψ t) t) (hc : Continuous ψ)
    (hp : φ (-π) = φ π) :
    Tendsto (fun n => ∫ t in -π..π, φ t *
      TrigPartial (fun j => (j : ℝ) * SineCoeff f j)
        (fun j => -(j : ℝ) * CosineCoeff f j) n t)
      atTop (𝓝 (-(∫ t in -π..π, ψ t * f t))) := by
  have ht := weightedIntegralLimit hf he le_rfl (neg_lt_self pi_pos).le le_rfl hc
  refine ht.neg.congr' (Eventually.of_forall fun n => ?_)
  have hs : FourierPartial f n (-π) = FourierPartial f n π := by
    simp only [FourierPartial, definition_10_35, TrigPartial, p652_l07,
      ← Nat.cast_succ, mul_neg, cos_neg, sin_neg, sin_nat_mul_pi, neg_zero]
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := -π) (b := π) (u := φ) (u' := ψ) (v := FourierPartial f n)
    (v' := TrigPartial (fun j => (j : ℝ) * SineCoeff f j)
      (fun j => -(j : ℝ) * CosineCoeff f j) n)
    (fun t _ => hd t) (fun t _ => prefixDerivative f n t)
    (hc.intervalIntegrable _ _) ((p653_l26 _ _ n).intervalIntegrable _ _)
  rw [hp, hs, sub_self, zero_sub] at h
  exact h.symm

abbrev TermwiseFourierDifferentiationAgainstPeriodicTests := @p655_l38_derivative

theorem p655_l39 :
    ∃ f : ℝ → ℝ, Continuous f ∧ Function.Periodic f (2 * π) ∧ f (-π) = f π ∧
      (∀ᶠ x in residual ℝ, ∀ l : ℝ, ¬ Tendsto (fun n => FourierPartial f n x) atTop (𝓝 l)) ∧
      Chapter09.UniformLimitOn (FejerMean f) f (Icc (-π) π) ∧
      (∀ a b : ℝ, -π ≤ a → a ≤ b → b ≤ π →
        Tendsto (fun n => ∫ t in a..b, FourierPartial f n t) atTop (𝓝 (∫ t in a..b, f t))) ∧
      (∀ φ ψ : ℝ → ℝ, (∀ t, HasDerivAt φ (ψ t) t) → Continuous ψ → φ (-π) = φ π →
        Tendsto (fun n => ∫ t in -π..π, φ t * deriv (FourierPartial f n) t)
          atTop (𝓝 (-(∫ t in -π..π, ψ t * f t)))) := by
  obtain ⟨f, hf, hp, he, hu⟩ := p655_l31
  refine ⟨f, hf, hp, he, hu.mono (fun _ h => h.2), theorem_10_36 hf.continuousOn he,
    fun _ _ => p655_l38_integral hf he, fun φ ψ hd hc hφ => ?_⟩
  simp_rw [fun n t => (prefixDerivative f n t).deriv]
  exact p655_l38_derivative hf he hd hc hφ

abbrev DivergentFourierSeriesStillRecoversIntegralsAndWeakDerivative := p655_l39

end Bruckner.ElementaryRealAnalysis.Chapter10
