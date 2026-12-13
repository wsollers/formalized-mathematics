import Bruckner.ElementaryRealAnalysis.Chapter05.MonotoneLimitsExercises
import Bruckner.ElementaryRealAnalysis.Chapter09.FunctionLimits
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! §9.2, pp. 540–544. The first exponent is one. At the endpoints we
use the relative topology and the derivative within the closed interval. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

theorem p562_l47 :
    ∃ (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ), (∀ n, ContinuousOn (F n) (Icc 0 1)) ∧
      PointwiseLimitOn F f (Icc 0 1) ∧ ¬ ContinuousOn f (Icc 0 1) :=
  Chapter05.exercise_5_9_19_b

abbrev PointwiseConvergenceNeedNotPreserveContinuity := p562_l47

/-- At the first allowed index both inequalities in the printed estimate can be equalities. -/
theorem p563_l16_counterexample :
    ∃ (x ε : ℝ) (N n : ℕ), 0 < x ∧ x < 1 ∧ 0 < ε ∧ 0 < N ∧
      Real.log ε / Real.log x ≤ N ∧ N ≤ n ∧ x ^ N = ε ∧ ¬ |x ^ n - 0| < x ^ N := by
  have hn := Real.log_neg (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  refine ⟨1 / 2, 1 / 2, 1, 1, ?_⟩
  rw [div_self hn.ne]
  norm_num

abbrev PowerCutoffCanAttainTheTolerance := p563_l16_counterexample

theorem p563_l16_corrected {x ε : ℝ} (hx : 0 < x) (hx' : x < 1) (hε : 0 < ε)
    {N : ℕ} (hN : Real.log ε / Real.log x ≤ N) :
    x ^ N ≤ ε ∧ (∀ n ≥ N, |x ^ n - 0| = x ^ n ∧ x ^ n ≤ x ^ N) ∧
      ∀ n > N, |x ^ n - 0| < x ^ N ∧ |x ^ n - 0| < ε := by
  have he : x ^ N ≤ ε := by
    rw [← Real.log_le_log_iff (pow_pos hx N) hε, Real.log_pow]
    exact (div_le_iff_of_neg (Real.log_neg hx hx')).mp hN
  refine ⟨he, fun n hn => ?_, fun n hn => ?_⟩
  · exact ⟨by rw [sub_zero, abs_of_pos (pow_pos hx n)], pow_le_pow_of_le_one hx.le hx'.le hn⟩
  · rw [sub_zero, abs_of_pos (pow_pos hx n)]
    have h := pow_lt_pow_right_of_lt_one₀ hx hx' hn
    exact ⟨h, h.trans_le he⟩

abbrev PowerLogCutoffStrictBeyondThreshold := @p563_l16_corrected

abbrev p563_l19 (x : ℝ) : ℝ := if x = 1 then 1 else 0

abbrev PowerEndpointLimit := p563_l19

theorem example_9_4 :
    (∀ n : ℕ, ContinuousOn (fun x : ℝ => x ^ (n + 1)) (Icc 0 1)) ∧
      PointwiseLimitOn (fun n x => x ^ (n + 1)) PowerEndpointLimit (Icc 0 1) ∧
      ¬ ContinuousWithinAt PowerEndpointLimit (Icc 0 1) 1 := by
  refine ⟨fun n => continuousOn_pow (n + 1), ?_, ?_⟩
  · intro x hx
    rcases hx.2.eq_or_lt with h | h
    · subst x
      simpa [PowerEndpointLimit, p563_l19] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    · rw [show PowerEndpointLimit x = 0 from if_neg h.ne]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one hx.1 h).comp (tendsto_add_atTop_nat 1)
  · intro hc
    haveI : (𝓝[Ico (0 : ℝ) 1] 1).NeBot := right_nhdsWithin_Ico_neBot zero_lt_one
    have ht : Tendsto PowerEndpointLimit (𝓝[Ico 0 1] 1) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hy => (if_neg hy.2.ne).symm)
    have he := tendsto_nhds_unique (hc.mono Ico_subset_Icc_self).tendsto ht
    norm_num [PowerEndpointLimit, p563_l19] at he

abbrev PositivePowersJumpAtTheRightEndpoint := example_9_4

theorem figure_9_1 (k : ℕ) (hk : k ∈ ({1, 3, 5, 7, 9, 50} : Set ℕ)) :
    (0 : ℝ) ^ k = 0 ∧ (1 : ℝ) ^ k = 1 ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, 0 < x ^ k ∧ x ^ k < 1 ∧
        ∀ j : ℕ, k < j → x ^ j < x ^ k := by
  have h : k ≠ 0 := by
    intro he
    subst k
    norm_num [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
  exact ⟨zero_pow h, one_pow k, fun x hx =>
    ⟨pow_pos hx.1 k, pow_lt_one₀ hx.1.le hx.2 h,
      fun _ hj => pow_lt_pow_right_of_lt_one₀ hx.1 hx.2 hj⟩⟩

abbrev SixPowerGraphsShareEndpointsAndAreOrderedInside := figure_9_1

abbrev p563_l29 (n : ℕ) (x : ℝ) : ℝ := x ^ (n + 1) / ((n : ℝ) + 1)

abbrev ScaledPower := p563_l29

theorem example_9_5 :
    (∀ n x, HasDerivWithinAt (ScaledPower n) (x ^ n) (Icc 0 1) x) ∧
      PointwiseLimitOn ScaledPower (fun _ => 0) (Icc 0 1) ∧
      PointwiseLimitOn (fun n => derivWithin (ScaledPower n) (Icc 0 1))
        PowerEndpointLimit (Icc 0 1) ∧
      (∀ x : ℝ, HasDerivWithinAt (fun _ => (0 : ℝ)) 0 (Icc 0 1) x) ∧
      ¬ Tendsto (fun n => derivWithin (ScaledPower n) (Icc 0 1) 1) atTop
        (𝓝 (derivWithin (fun _ : ℝ => (0 : ℝ)) (Icc 0 1) 1)) := by
  have hd (n : ℕ) (x : ℝ) : HasDerivWithinAt (ScaledPower n) (x ^ n) (Icc 0 1) x := by
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    simpa only [ScaledPower, p563_l29, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
      mul_div_cancel_left₀ _ hn] using
      (hasDerivWithinAt_pow (s := Icc 0 1) (n + 1) x).div_const ((n : ℝ) + 1)
  have hz (x : ℝ) := hasDerivWithinAt_const x (Icc 0 1) (0 : ℝ)
  have ht : PointwiseLimitOn (fun n => derivWithin (ScaledPower n) (Icc 0 1))
      PowerEndpointLimit (Icc 0 1) := by
    intro x hx
    have hp : Tendsto (fun n : ℕ => x ^ n) atTop (𝓝 (PowerEndpointLimit x)) :=
      (tendsto_add_atTop_iff_nat (f := fun n : ℕ => x ^ n) 1).mp (example_9_4.2.1 x hx)
    exact hp.congr' (Eventually.of_forall fun n =>
      ((hd n x).derivWithin (uniqueDiffOn_Icc_zero_one x hx)).symm)
  refine ⟨hd, ?_, ht, hz, ?_⟩
  · intro x hx
    have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [ScaledPower, p563_l29, ← mul_div_assoc, mul_one, mul_zero] using
      (example_9_4.2.1 x hx).mul h
  · intro h
    have h1 : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
    have he := tendsto_nhds_unique (ht 1 h1) h
    rw [(hz 1).derivWithin (uniqueDiffOn_Icc_zero_one 1 h1)] at he
    norm_num [PowerEndpointLimit, p563_l19] at he

abbrev ScaledPowersSeparateTheDerivativeAndPointwiseLimit := example_9_5

theorem p563_l04 :
    (∀ n : ℕ, DifferentiableOn ℝ (fun x : ℝ => x ^ (n + 1)) (Icc 0 1)) ∧
      PointwiseLimitOn (fun n x => x ^ (n + 1)) PowerEndpointLimit (Icc 0 1) ∧
      ¬ DifferentiableOn ℝ PowerEndpointLimit (Icc 0 1) := by
  refine ⟨fun n x _ => (hasDerivWithinAt_pow (n + 1) x).differentiableWithinAt,
    example_9_4.2.1, fun h => ?_⟩
  exact example_9_4.2.2 (h.continuousOn 1 (right_mem_Icc.mpr zero_le_one))

abbrev PointwiseConvergenceNeedNotPreserveDifferentiability := p563_l04

theorem p565_l31 :
    (∀ (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (D : Set ℝ),
      UniformLimitOn F f D → PointwiseLimitOn F f D) ∧
    ¬ UniformLimitOn (fun n x => x ^ (n + 1)) PowerEndpointLimit (Icc 0 1) := by
  refine ⟨fun _ _ _ h _ hx => TendstoUniformlyOn.tendsto_at h hx, fun hu => ?_⟩
  have hc := TendstoUniformlyOn.continuousOn hu (Eventually.of_forall example_9_4.1).frequently
  exact example_9_4.2.2 (hc 1 (right_mem_Icc.mpr zero_le_one))

abbrev UniformConvergenceIsStrictlyStrongerOnTheUnitInterval := p565_l31

/-- The pointwise limit fixes the order “space first, then index”.
Continuity is exactly convergence in the other order to that same value. -/
theorem p565_l35 {D : Set ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ D) (hc : ∀ n, ContinuousOn (F n) D) (hp : PointwiseLimitOn F f D) :
    (∀ n, Tendsto (F n) (𝓝[D \ {x}] x) (𝓝 (F n x))) ∧
      Tendsto (fun n => F n x) atTop (𝓝 (f x)) ∧
      (ContinuousWithinAt f D x ↔ ∃ y : ℝ,
        Tendsto f (𝓝[D \ {x}] x) (𝓝 y) ∧ Tendsto (fun n => F n x) atTop (𝓝 y)) := by
  refine ⟨fun n => continuousWithinAt_sdiff_self.mpr (hc n x hx), hp x hx, ?_⟩
  constructor
  · exact fun h => ⟨f x, continuousWithinAt_sdiff_self.mpr h, hp x hx⟩
  · rintro ⟨y, hy, ht⟩
    rw [tendsto_nhds_unique ht (hp x hx)] at hy
    exact continuousWithinAt_sdiff_self.mp hy

abbrev ContinuityOfPointwiseLimitIffTheTwoOrdersAgree := @p565_l35

theorem p565_l50 (f : ℝ → ℝ → ℝ) (hf : Integrable (Function.uncurry f) (volume.prod volume)) :
    (∫ z : ℝ × ℝ, f z.1 z.2 ∂volume.prod volume) = (∫ x, ∫ y, f x y) ∧
      (∫ x, ∫ y, f x y) = ∫ y, ∫ x, f x y :=
  ⟨MeasureTheory.integral_prod (Function.uncurry f) hf, MeasureTheory.integral_integral_swap hf⟩

abbrev ProductIntegrabilityAllowsEitherOrderOfIntegration := p565_l50

abbrev p566_l09 (m n : ℕ) : ℝ := if m ≤ n then 0 else 1

abbrev StrictLowerTriangle := p566_l09

theorem example_9_7 :
    (∀ m, Tendsto (StrictLowerTriangle m) atTop (𝓝 0)) ∧
      (∀ n, Tendsto (fun m => StrictLowerTriangle m n) atTop (𝓝 1)) ∧
      Tendsto (fun m => limUnder atTop (StrictLowerTriangle m)) atTop (𝓝 0) ∧
      Tendsto (fun n => limUnder atTop (fun m => StrictLowerTriangle m n)) atTop (𝓝 1) := by
  have row (m : ℕ) : Tendsto (StrictLowerTriangle m) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop m] with n hn
    exact (if_pos hn).symm
  have col (n : ℕ) : Tendsto (fun m => StrictLowerTriangle m n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop n] with m hm
    exact (if_neg hm.not_ge).symm
  exact ⟨row, col,
    tendsto_const_nhds.congr' (Eventually.of_forall fun m => (row m).limUnder_eq.symm),
    tendsto_const_nhds.congr' (Eventually.of_forall fun n => (col n).limUnder_eq.symm)⟩

abbrev StrictLowerTriangleHasDifferentIteratedLimits := example_9_7

end

end Bruckner.ElementaryRealAnalysis.Chapter09
