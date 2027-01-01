import Vasudeva.MetricSpaces.Chapter00.Integration
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter00
open Filter Set Topology MeasureTheory Polynomial intervalIntegral

variable {f : ℝ → ℝ} {n : ℕ}

theorem proposition_0_8_4 (continuous : ContinuousOn f (Icc 0 1)) :
    ∃ P : ℕ → ℝ[X], TendstoUniformlyOn (fun n x => (P n).eval x) f atTop (Icc 0 1) := by
  have approximate (n : ℕ) :=
    exists_polynomial_near_of_continuousOn 0 1 f continuous (1 / (n + 1 : ℝ)) (by positivity)
  choose P error using approximate
  refine ⟨P, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε positive
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds positive)] with n small
  intro x member
  rw [dist_comm, Real.dist_eq]
  exact (error n x member).trans small
abbrev WeierstrassSequence := @proposition_0_8_4

def residual (f : ℝ → ℝ) (t : ℝ) := f t - f 0 - (f 1 - f 0) * t

theorem p019_l22 (continuous : ContinuousOn f (Icc 0 1)) :
    ContinuousOn (residual f) (Icc 0 1) ∧ residual f 0 = 0 ∧ residual f 1 = 0 ∧
    ∀ Q : ℕ → ℝ[X], TendstoUniformlyOn (fun n t => (Q n).eval t) (residual f) atTop (Icc 0 1) →
    TendstoUniformlyOn (fun n t => (Q n + C (f 1 - f 0) * X + C (f 0)).eval t)
      f atTop (Icc 0 1) := by
  refine ⟨(continuous.sub continuousOn_const).sub (continuousOn_const.mul continuousOn_id),
    by simp [residual], by simp [residual], ?_⟩
  intro Q uniform
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε positive
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp uniform ε positive] with n close
  intro t member
  have estimate := close t member
  rw [Real.dist_eq] at estimate ⊢
  simp only [eval_add, eval_mul, eval_C, eval_X]
  rw [show f t - ((Q n).eval t + (f 1 - f 0) * t + f 0) =
    residual f t - (Q n).eval t by unfold residual; ring]
  exact estimate
abbrev RemoveEndpointChord := @p019_l22

def p019_l27 (f : ℝ → ℝ) (x : ℝ) := f (projIcc 0 1 zero_le_one x)
abbrev ClampedExtension := p019_l27

theorem p019_l28 (continuous : ContinuousOn f (Icc 0 1)) (left : f 0 = 0) (right : f 1 = 0) :
    EqOn (p019_l27 f) f (Icc 0 1) ∧ (∀ t ∉ Icc 0 1, p019_l27 f t = 0) ∧
    Continuous (p019_l27 f) ∧ UniformContinuous (p019_l27 f) := by
  have uniform : UniformContinuous (p019_l27 f) := by
    apply Metric.uniformContinuous_iff.mpr
    intro ε positive
    obtain ⟨δ, radius, close⟩ := Metric.uniformContinuousOn_iff.mp
      (proposition_0_7_3 continuous) ε positive
    refine ⟨δ, radius, fun x y small => close _ (projIcc _ _ zero_le_one x).property
      _ (projIcc _ _ zero_le_one y).property ?_⟩
    exact ((LipschitzWith.projIcc (zero_le_one : (0 : ℝ) ≤ 1)).dist_le_mul x y).trans_lt
      (by simpa using small)
  refine ⟨fun x member => ?_, ?_, uniform.continuous, uniform⟩
  · simp [p019_l27, projIcc_of_mem zero_le_one member]
  · intro t outside
    rcases le_total t 0 with before | after
    · simpa [p019_l27, projIcc_of_le_left zero_le_one before] using left
    · have late : 1 ≤ t := le_of_not_ge fun early => outside ⟨after, early⟩
      simpa [p019_l27, projIcc_of_right_le zero_le_one late] using right
abbrev ZeroExtensionRegularity := @p019_l28

def mass (n : ℕ) := ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n

def p019_l29 (n : ℕ) (t : ℝ) :=
  if |t| ≤ 1 then (mass n)⁻¹ * (1 - t ^ 2) ^ n else 0
abbrev CompactKernel := p019_l29

def equation_0_1 (f : ℝ → ℝ) (n : ℕ) (t : ℝ) :=
  ∫ s in (-1 : ℝ)..1, f (t - s) * CompactKernel n s
abbrev KernelAverage := equation_0_1

private theorem squareBound {t : ℝ} (inside : |t| ≤ 1) : t ^ 2 ≤ 1 := by
  nlinarith [sq_abs t, abs_nonneg t]

theorem p019_l48 (n : ℕ) (t : ℝ) :
    CompactKernel n t = CompactKernel n (-t) ∧ (|t| ≤ 1 → 1 - n * t ^ 2 ≤ (1 - t ^ 2) ^ n) := by
  refine ⟨by simp [CompactKernel, p019_l29], ?_⟩
  intro inside
  simpa only [mul_neg, ← sub_eq_add_neg] using
    one_add_mul_le_pow (a := -(t ^ 2)) (by linarith [squareBound inside]) n
abbrev EvenKernelAndBernoulli := p019_l48

theorem p019_l49 (positive : 0 < n) :
    4 / (3 * Real.sqrt n) ≤ mass n ∧ 1 / Real.sqrt n ≤ mass n := by
  let r := Real.sqrt n
  have large : (1 : ℝ) ≤ n := by exact_mod_cast positive
  have root : 1 ≤ r := by simpa [r] using Real.sqrt_le_sqrt large
  have pos : 0 < r := by linarith
  have square : r ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have small : 1 / r ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
  have ordered : -(1 / r) ≤ 1 / r := by
    have nonneg : 0 ≤ 1 / r := by positivity
    exact (neg_nonpos.mpr nonneg).trans nonneg
  have integrable : IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) ^ n) volume (-1) 1 :=
    (by fun_prop : Continuous (fun t : ℝ => (1 - t ^ 2) ^ n)).intervalIntegrable _ _
  have inner : IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) ^ n) volume (-(1/r)) (1/r) :=
    (by fun_prop : Continuous (fun t : ℝ => (1 - t ^ 2) ^ n)).intervalIntegrable _ _
  have compare : (∫ t in -(1 / r)..1 / r, 1 - n * t ^ 2) ≤ mass n := by
    refine (integral_mono_on ordered (intervalIntegrable_const.sub
      ((by fun_prop : Continuous (fun t : ℝ => (n : ℝ) * t ^ 2)).intervalIntegrable _ _))
      inner ?_).trans (integral_mono_interval (neg_le_neg small) ordered small ?_ integrable)
    · intro t member
      exact (p019_l48 n t).2 (abs_le.mpr ⟨(neg_le_neg small).trans member.1,
        member.2.trans small⟩)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t member
      exact pow_nonneg (sub_nonneg.mpr (squareBound (abs_le.mpr ⟨member.1.le, member.2⟩))) n
  have integralValue : (∫ t in -(1/r)..1/r, 1 - n * t ^ 2) = 4 / (3 * r) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous (fun t : ℝ => (n : ℝ) * t ^ 2)).intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    rw [← square]
    field_simp
    <;> ring
  rw [integralValue] at compare
  refine ⟨compare, le_trans ?_ compare⟩
  change 1 / r ≤ 4 / (3 * r)
  field_simp
  <;> linarith
abbrev KernelMassLowerBound := @p019_l49

theorem equation_0_2 (positive : 0 < n) {δ t : ℝ} (radius : 0 < δ)
    (outside : δ ≤ |t|) (inside : |t| ≤ 1) :
    (mass n)⁻¹ ≤ Real.sqrt n ∧ CompactKernel n t ≤ Real.sqrt n * (1 - δ ^ 2) ^ n := by
  have root : 0 < Real.sqrt n := by positivity
  have lower := (p019_l49 positive).2
  have pos : 0 < mass n := lt_of_lt_of_le (by positivity) lower
  have bound : (mass n)⁻¹ ≤ Real.sqrt n :=
    (inv_le_iff_one_le_mul₀ pos).mpr (by nlinarith [(div_le_iff₀ root).mp lower])
  refine ⟨bound, ?_⟩
  rw [CompactKernel, p019_l29, if_pos inside]
  have comparison : δ ^ 2 ≤ t ^ 2 := by nlinarith [sq_abs t]
  exact mul_le_mul bound (pow_le_pow_left₀ (sub_nonneg.mpr (squareBound inside))
    (sub_le_sub_left comparison _) n) (pow_nonneg (sub_nonneg.mpr (squareBound inside)) _)
    root.le
abbrev KernelTailEstimate := @equation_0_2

theorem p020_l01 (positive : 0 < n) : (∫ t in (-1 : ℝ)..1, CompactKernel n t) = 1 := by
  have pos : 0 < mass n := lt_of_lt_of_le (by positivity) (p019_l49 positive).2
  calc
    _ = ∫ t in (-1 : ℝ)..1, (mass n)⁻¹ * (1 - t ^ 2) ^ n := by
      apply integral_congr
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact fun t member => if_pos (abs_le.mpr member)
    _ = 1 := by rw [intervalIntegral.integral_const_mul]; exact inv_mul_cancel₀ pos.ne'
abbrev KernelUnitMass := @p020_l01

theorem equation_0_3_kernel (vanishes : ∀ s ∉ Ioo 0 1, f s = 0) (positive : 0 < n) (t : ℝ) :
    KernelAverage f n t = ∫ s in (0 : ℝ)..1, f s * CompactKernel n (t - s) := by
  let integrand := fun s => f s * CompactKernel n (t - s)
  have supported : Function.support integrand ⊆ Ioo 0 1 := by
    intro s nonzero
    by_contra outside
    exact nonzero (by simp [integrand, vanishes s outside])
  calc
    _ = ∫ s in (-1 : ℝ)..1, integrand (t - s) := by
      simp [KernelAverage, equation_0_1, integrand]
    _ = ∫ s in t - 1..t - (-1), integrand s := integral_comp_sub_left integrand t
    _ = ∫ s, integrand s := integral_eq_integral_of_support_subset (by
      intro s member
      have strict : |t - s| < 1 := by
        by_contra! large
        apply member
        rcases large.eq_or_lt with equal | outside
        · have square : (t - s) ^ 2 = 1 := by rw [← sq_abs, ← equal, one_pow]
          simp [integrand, CompactKernel, p019_l29, square, zero_pow positive.ne']
        · simp [integrand, CompactKernel, p019_l29, if_neg outside.not_ge]
      obtain ⟨first, last⟩ := abs_lt.mp strict
      constructor <;> linarith)
    _ = _ := (integral_eq_integral_of_support_subset
      (f := integrand) (supported.trans Ioo_subset_Ioc_self)).symm
abbrev TranslatedKernelAverage := @equation_0_3_kernel

private theorem momentPolynomial (n : ℕ) (f : ℝ → ℝ) (continuous : ContinuousOn f (Icc 0 1)) :
    ∃ P : ℝ[X], ∀ t : ℝ, P.eval t = ∫ s in (0 : ℝ)..1, f s * (1 - (t - s)^2)^n := by
  induction n generalizing f with
  | zero => exact ⟨C (∫ s in (0 : ℝ)..1, f s), fun t => by simp⟩
  | succ n previous =>
    obtain ⟨A, first⟩ := previous f continuous
    obtain ⟨B, second⟩ := previous (fun s => f s * s) (continuous.mul continuousOn_id)
    obtain ⟨D, third⟩ := previous (fun s => f s * s ^ 2) (continuous.mul (continuousOn_id.pow 2))
    refine ⟨(1 - X^2) * A + 2 * X * B - D, ?_⟩
    intro t
    let w := fun s : ℝ => (1 - (t - s)^2)^n
    have weight : ContinuousOn w (Icc 0 1) := by unfold w; fun_prop
    have base : IntervalIntegrable (fun s => f s * w s) volume 0 1 :=
      (continuous.mul weight).intervalIntegrable_of_Icc zero_le_one
    have linear : IntervalIntegrable (fun s => f s * s * w s) volume 0 1 :=
      ((continuous.mul continuousOn_id).mul weight).intervalIntegrable_of_Icc zero_le_one
    have quadratic : IntervalIntegrable (fun s => f s * s ^ 2 * w s) volume 0 1 :=
      ((continuous.mul (continuousOn_id.pow 2)).mul weight).intervalIntegrable_of_Icc zero_le_one
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat,
      first, second, third]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (base.const_mul (1 - t^2)) (linear.const_mul (2*t)),
      ← intervalIntegral.integral_sub
        ((base.const_mul (1 - t^2)).add (linear.const_mul (2*t))) quadratic]
    apply integral_congr
    intro s _
    simp only [w, pow_succ]
    ring

theorem p020_l13 (continuous : ContinuousOn f (Icc 0 1))
    (vanishes : ∀ s ∉ Ioo 0 1, f s = 0) (positive : 0 < n) :
    ∃ P : ℝ[X], ∀ t ∈ Icc (0 : ℝ) 1, KernelAverage f n t = P.eval t := by
  obtain ⟨P, formula⟩ := momentPolynomial n f continuous
  refine ⟨C (mass n)⁻¹ * P, ?_⟩
  intro t inside
  rw [equation_0_3_kernel vanishes positive t, eval_mul, eval_C, formula,
    ← intervalIntegral.integral_const_mul]
  apply integral_congr
  rw [uIcc_of_le zero_le_one]
  intro s member
  have bound : |t - s| ≤ 1 := abs_le.mpr (by
    constructor <;> linarith [inside.1, inside.2, member.1, member.2])
  simp only [CompactKernel, p019_l29, if_pos bound]
  ring
abbrev PolynomialOnUnitInterval := @p020_l13

theorem p020_l15_bound (continuous : ContinuousOn f (Icc 0 1))
    (vanishes : ∀ s ∉ Icc 0 1, f s = 0) :
    ∃ x ∈ Icc (0 : ℝ) 1, IsGreatest (range fun t => |f t|) |f x| := by
  obtain ⟨x, member, largest⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) continuous.abs
  refine ⟨x, member, mem_range_self x, ?_⟩
  rintro _ ⟨t, rfl⟩
  by_cases inside : t ∈ Icc (0 : ℝ) 1
  · exact largest inside
  · change |f t| ≤ |f x|
    rw [vanishes t inside, abs_zero]
    exact abs_nonneg _
abbrev GlobalModulusMaximum := @p020_l15_bound

theorem p020_l15 (continuous : Continuous f) (positive : 0 < n) {M δ ε : ℝ}
    (bound : ∀ x, |f x| ≤ M) (radius : 0 < δ) (small : δ < 1) (tolerance : 0 < ε)
    (close : ∀ x y, |x - y| < δ → |f x - f y| < ε / 2) (t : ℝ) :
    |KernelAverage f n t - f t| ≤ 4 * M * Real.sqrt n * (1 - δ ^ 2)^n + ε / 2 := by
  let tail := Real.sqrt n * (1 - δ ^ 2)^n
  have nonneg : 0 ≤ M := (abs_nonneg _).trans (bound 0)
  have tailPos : 0 ≤ tail := mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by nlinarith) n)
  have massPos : 0 < mass n := lt_of_lt_of_le (by positivity) (p019_l49 positive).2
  have kernel : IntervalIntegrable (CompactKernel n) volume (-1) 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact (show Continuous (fun s : ℝ => (mass n)⁻¹ * (1 - s ^ 2)^n) by
      fun_prop).continuousOn.congr fun s member => if_pos (abs_le.mpr member)
  have scaled := kernel.const_mul (ε/2)
  have majorant := scaled.add (intervalIntegrable_const (c := 2*M*tail))
  have translated : Continuous (fun s => f (t - s)) := continuous.comp (continuous_const.sub continuous_id)
  have identity : KernelAverage f n t - f t =
      ∫ s in (-1 : ℝ)..1, f (t-s) * CompactKernel n s - f t * CompactKernel n s := by
    rw [intervalIntegral.integral_sub (kernel.continuousOn_mul translated.continuousOn)
      (kernel.const_mul _), intervalIntegral.integral_const_mul, p020_l01 positive, mul_one]
    rfl
  rw [identity, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_ majorant).trans ?_
  · apply Eventually.of_forall
    intro s member
    have inside : |s| ≤ 1 := abs_le.mpr ⟨member.1.le, member.2⟩
    have weight : 0 ≤ CompactKernel n s := by
      rw [CompactKernel, p019_l29, if_pos inside]
      exact mul_nonneg (inv_nonneg.mpr massPos.le) (pow_nonneg
        (sub_nonneg.mpr (squareBound inside)) _)
    simp only [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg weight]
    by_cases near : |s| < δ
    · have error := close (t-s) t (by simpa using near)
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right error.le weight) (by positivity)
    · have error : |f (t-s) - f t| ≤ 2*M := by
        linarith [abs_sub (f (t-s)) (f t), bound (t-s), bound t]
      exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul error
        (equation_0_2 positive radius (le_of_not_gt near) inside).2 weight (by positivity))
  · rw [intervalIntegral.integral_add scaled intervalIntegrable_const,
      intervalIntegral.integral_const_mul, p020_l01 positive, intervalIntegral.integral_const,
      smul_eq_mul]
    unfold tail
    exact le_of_eq (by ring)
abbrev KernelApproximationError := @p020_l15

theorem p020_l43 {δ : ℝ} (positive : 0 < δ) (small : δ < 1) :
    Tendsto (fun n : ℕ => Real.sqrt n * (1 - δ ^ 2)^n) atTop (𝓝 0) := by
  have lower : 0 ≤ 1 - δ ^ 2 := by nlinarith
  have upper : 1 - δ ^ 2 < 1 := by nlinarith
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_self_mul_const_pow_of_lt_one lower upper)
  · intro n
    exact mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg lower n)
  · intro n
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg lower n)
    rw [Real.sqrt_le_self_iff]
    rcases Nat.eq_zero_or_pos n with zero | pos
    · exact Or.inl (by simp [zero])
    · exact Or.inr (by exact_mod_cast pos)
abbrev GeometricKernelDecay := @p020_l43

theorem p020_l43_uniform (continuous : Continuous f) (uniform : UniformContinuous f)
    {M : ℝ} (bound : ∀ x, |f x| ≤ M) :
    TendstoUniformlyOn (KernelAverage f) f atTop (Icc 0 1) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε positive
  obtain ⟨η, radius, close⟩ := Metric.uniformContinuous_iff.mp uniform (ε/2) (half_pos positive)
  let δ := min η (1/2)
  have small : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have pos : 0 < δ := lt_min radius (by norm_num)
  have decay := (p020_l43 pos small).const_mul (4*M)
  rw [mul_zero] at decay
  filter_upwards [eventually_gt_atTop 0, decay.eventually (gt_mem_nhds (half_pos positive))]
    with n later negligible
  intro t _
  rw [dist_comm, Real.dist_eq]
  refine (p020_l15 continuous later bound pos small positive ?_ t).trans_lt ?_
  · intro x y near
    rw [← Real.dist_eq] at near ⊢
    exact close (near.trans_le (min_le_left _ _))
  · rw [mul_assoc (4*M)]
    linarith
abbrev KernelUniformLimit := @p020_l43_uniform

theorem p020_l47_counterexample :
    (0 : ℝ) < 1 / 2 ∧ (1 : ℝ) / 2 < 1 ∧ 0 < (4 : ℝ) / 3 ∧
    (1 : ℝ) - (1 / 2)^2 = 1 / (4 / 3) ∧
    (1 : ℝ) - (1 / 2)^2 ≠ (1 + 4 / 3)⁻¹ := by norm_num
abbrev ReciprocalParameterMismatch := p020_l47_counterexample

-- `1 + β` in the denominator because of Errata Vasudeva-004.
theorem p020_l47_corrected {δ : ℝ} (radius : 0 < δ) (small : δ < 1) :
    ∃ β : ℝ, 0 < β ∧ 1 - δ ^ 2 = (1 + β)⁻¹ ∧ ∀ n : ℕ, 0 < n →
      Real.sqrt n * (1 - δ ^ 2)^n ≤ β⁻¹ / Real.sqrt n := by
  have denominator : 0 < 1 - δ ^ 2 := by nlinarith
  let β := (1 - δ ^ 2)⁻¹ - 1
  have positive : 0 < β := sub_pos.mpr ((one_lt_inv₀ denominator).mpr (by nlinarith))
  have identity : 1 - δ ^ 2 = (1 + β)⁻¹ := by simp [β]
  refine ⟨β, positive, identity, ?_⟩
  intro n index
  have bernoulli := one_add_mul_le_pow (a := β) (by linarith) n
  have root : 0 < Real.sqrt n := by positivity
  rw [identity, inv_pow, ← div_eq_mul_inv, inv_eq_one_div, div_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ = (Real.sqrt n)^2 * β := by ring
    _ = (n : ℝ) * β := by rw [Real.sq_sqrt (by positivity)]
    _ ≤ _ := by linarith
abbrev CorrectedReciprocalBound := @p020_l47_corrected

end Vasudeva.MetricSpaces.Chapter00
