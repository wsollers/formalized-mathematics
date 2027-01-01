import Copson.MetricSpaces.Chapter08.InitialValues
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp

noncomputable section
open Filter Metric Set Topology MeasureTheory
namespace Copson.MetricSpaces.Chapter08

variable {n : ℕ} {γ t : ℝ}

theorem p126_l20 (x : ℝ → StateVector n) (v : StateVector n) (t : ℝ) :
    HasDerivAt x v t ↔ ∀ i, HasDerivAt (fun u => x u i) (v i) t := by
  constructor
  · exact fun derivative i =>
      (PiLp.hasFDerivAt_apply 2 (x t) i (𝕜 := ℝ)).comp_hasDerivAt t derivative
  · intro derivatives
    have ordinary : HasDerivAt (fun u => (x u).ofLp) v.ofLp t := hasDerivAt_pi.mpr derivatives
    exact (PiLp.hasFDerivAt_toLp 2 (x t).ofLp (𝕜 := ℝ)).comp_hasDerivAt t ordinary
abbrev StateAndCoordinateDerivatives := @p126_l20

theorem p127_l08_b {F : ℝ → StateVector n → StateVector n} {t₀ δ : ℝ} {a : StateVector n} :
    ContinuousField F t₀ γ a δ ↔ ∀ i, ContinuousOn (fun p => F p.1 p.2 i)
      (window t₀ γ ×ˢ closedBall a δ) := by
  constructor
  · exact fun continuous i =>
      (PiLp.proj 2 (fun _ : Fin n => ℝ) i (𝕜 := ℝ)).continuous.comp_continuousOn continuous
  · intro coordinates
    have ordinary : ContinuousOn (fun p : ℝ × StateVector n => (F p.1 p.2).ofLp)
        (window t₀ γ ×ˢ closedBall a δ) := continuousOn_pi.mpr coordinates
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.continuous.comp_continuousOn
      ordinary
abbrev ComponentwiseFieldContinuity := @p127_l08_b

theorem p128_l13 {paths : ℕ → StateCurves n γ} {x : StateCurves n γ}
    (limit : Tendsto paths atTop (𝓝 x)) (i : Fin n) :
    TendstoUniformly (fun j u => paths j u i) (fun u => x u i) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε positive
  filter_upwards [Metric.tendsto_nhds.mp limit ε positive] with j short u
  rw [dist_comm, dist_eq_norm]
  have point := ContinuousMap.dist_apply_le_dist (f := paths j) (g := x) u
  rw [dist_eq_norm] at point
  exact (PiLp.norm_apply_le (paths j u - x u) i).trans_lt (point.trans_lt short)
abbrev CurveMetricGivesUniformCoordinates := @p128_l13

theorem p128_l21 {g : ℝ → StateVector n} (finite : IntervalIntegrable g volume 0 t) :
    ‖∫ u in (0 : ℝ)..t, g u‖^2 = ∑ i, (∫ u in (0 : ℝ)..t, g u i)^2 := by
  rw [p127_l03]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun r : ℝ => r^2)
    ((PiLp.proj 2 (fun _ : Fin n => ℝ) i (𝕜 := ℝ)).intervalIntegral_comp_comm finite).symm
abbrev IntegratedVectorSquaredLength := @p128_l21

theorem p128_l22 (g : ℝ → ℝ) (nonneg : 0 ≤ t) :
    (∫ u in (0 : ℝ)..t, g u)^2 ≤ (∫ u in (0 : ℝ)..t, |g u|)^2 := by
  rw [← sq_abs (∫ u in (0 : ℝ)..t, g u)]
  exact pow_le_pow_left₀ (abs_nonneg _) (intervalIntegral.abs_integral_le_integral_abs nonneg) 2
abbrev AbsoluteCoordinateIntegral := @p128_l22

theorem p128_l23 {g : ℝ → ℝ} (nonneg : 0 ≤ t) (regular : ContinuousOn g (Icc 0 t)) :
    (∫ u in (0 : ℝ)..t, g u)^2 ≤ t * ∫ u in (0 : ℝ)..t, (g u)^2 := by
  rcases nonneg.eq_or_lt with equal | positive
  · subst t; simp
  let mean := (∫ u in (0 : ℝ)..t, g u) / t
  have continuous : ContinuousOn g (uIcc 0 t) := by rwa [uIcc_of_le nonneg]
  have variance : 0 ≤ ∫ u in (0 : ℝ)..t, (g u)^2 - 2*mean*g u + mean^2 :=
    intervalIntegral.integral_nonneg nonneg (fun u _ => by nlinarith [sq_nonneg (g u-mean)])
  have squared : IntervalIntegrable (fun u => g u ^ 2) volume 0 t :=
    (continuous.pow 2).intervalIntegrable
  have scaled : IntervalIntegrable (fun u => 2*mean*g u) volume 0 t :=
    ((continuousOn_const (c := 2*mean)).mul continuous).intervalIntegrable
  rw [intervalIntegral.integral_add (squared.sub scaled) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_sub squared scaled, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at variance
  have total : mean * t = ∫ u in (0 : ℝ)..t, g u := div_mul_cancel₀ _ positive.ne'
  rw [← total] at variance ⊢
  nlinarith [mul_nonneg nonneg variance]
abbrev IntegralCauchyEstimate := @p128_l23

theorem p129_l05_counterexample (K : ℝ) :
    let g := fun _ : ℝ => (0 : ℝ)
    ¬ ((∫ u in (0 : ℝ)..1, (g u-g u)^2) <
      K^2 * (∫ u in (0 : ℝ)..1, (g u-g u)^2)) := by simp
abbrev IdenticalCurvesPreventStrictIntegralBound := p129_l05_counterexample

theorem p129_l06_counterexample :
    let g := fun _ : ℝ => (1 : ℝ)
    (∀ u ∈ Icc (0 : ℝ) 1, |g u| ≤ 1) ∧
      ¬ ((∫ u in (0 : ℝ)..1, (g u)^2) < 1 * 1^2) := by norm_num
abbrev ConstantGapSaturatesIntegralEstimate := p129_l06_counterexample

-- Weak estimates because of Errata Copson-044.
theorem p129_l05_corrected {g h : ℝ → ℝ} {K D : ℝ} (nonneg : 0 ≤ t)
    (regularG : ContinuousOn g (Icc 0 t)) (regularH : ContinuousOn h (Icc 0 t))
    (bound : ∀ u ∈ Icc 0 t, (g u)^2 ≤ K^2 * (h u)^2)
    (uniform : ∀ u ∈ Icc 0 t, |h u| ≤ D) :
    (∫ u in (0 : ℝ)..t, (g u)^2) ≤ K^2 * (∫ u in (0 : ℝ)..t, (h u)^2) ∧
    (∫ u in (0 : ℝ)..t, (h u)^2) ≤ t*D^2 := by
  rw [← intervalIntegral.integral_const_mul]
  have first : ContinuousOn g (uIcc 0 t) := by rwa [uIcc_of_le nonneg]
  have second : ContinuousOn h (uIcc 0 t) := by rwa [uIcc_of_le nonneg]
  refine ⟨intervalIntegral.integral_mono_on nonneg (first.pow 2).intervalIntegrable
    (continuousOn_const.mul (second.pow 2)).intervalIntegrable bound, ?_⟩
  have upper : (∫ u in (0 : ℝ)..t, (h u)^2) ≤ ∫ _ in (0 : ℝ)..t, D^2 := by
    apply intervalIntegral.integral_mono_on nonneg (second.pow 2).intervalIntegrable
      (continuous_const.intervalIntegrable _ _)
    intro u hu
    change h u ^ 2 ≤ D ^ 2
    rw [← sq_abs (h u)]
    exact pow_le_pow_left₀ (abs_nonneg _) (uniform u hu) 2
  simpa [smul_eq_mul] using upper
abbrev NonStrictIntegratedFieldEstimates := @p129_l05_corrected

theorem p127_l19 {x : ℝ → StateVector n} {t₀ : ℝ} {a : StateVector n}
    (F : ℝ → StateVector n → StateVector n) :
    let shifted := fun u => x (t₀+u) - a
    let transformed := fun u y => F (t₀+u) (a+y)
    (shifted 0 = 0 ↔ x t₀ = a) ∧
      ∀ u, HasDerivAt shifted (transformed u (shifted u)) u ↔
        HasDerivAt x (F (t₀+u) (x (t₀+u))) (t₀+u) := by
  intro shifted transformed
  refine ⟨by simp [shifted, sub_eq_zero], fun u => ?_⟩
  have value : transformed u (shifted u) = F (t₀+u) (x (t₀+u)) := by
    simp [transformed, shifted]
  rw [value]
  constructor
  · intro derivative
    have inverse := derivative.scomp_of_eq (t₀+u)
      ((hasDerivAt_id' (t₀+u)).sub_const t₀) (by simp)
    simpa [Function.comp_def, shifted, show ∀ r : ℝ, t₀+(r-t₀) = r by intro r; ring]
      using inverse.add_const a
  · intro derivative
    simpa [Function.comp_def, shifted] using
      (derivative.scomp u ((hasDerivAt_id' u).const_add t₀)).sub_const a
abbrev CenterInitialData := @p127_l19

theorem p129_l25 (last : ℝ → StateVector (n+1) → ℝ)
    {x : ℝ → StateVector (n+1)} {t : ℝ}
    (first : ∀ i : Fin n, HasDerivAt (fun s => x s i.castSucc) (x t i.succ) t)
    (final : HasDerivAt (fun s => x s (Fin.last n)) (last t (x t)) t) :
    HasDerivAt x (CompanionField last t (x t)) t := by
  apply (p126_l20 _ _ _).mpr
  intro i
  cases i using Fin.lastCases with
  | last => simpa [CompanionField, p129_l21] using final
  | cast j => simpa [CompanionField, p129_l21] using first j
abbrev DerivativeChainGivesCompanionSystem := @p129_l25

end Copson.MetricSpaces.Chapter08
