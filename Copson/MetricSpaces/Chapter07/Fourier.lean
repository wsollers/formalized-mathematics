import Copson.MetricSpaces.Chapter07.SequenceSpaces
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section
open Filter Set MeasureTheory Topology Real
open scoped ENNReal
namespace Copson.MetricSpaces.Chapter07

abbrev p093_l18 := C(Icc (-π) π, ℂ)
abbrev ContinuousIntervalData := p093_l18

theorem p093_l21 (f g : ContinuousIntervalData) :
    dist f g = ⨆ t, ‖f t - g t‖ := by
  rw [ContinuousMap.dist_eq_iSup]
  simp only [dist_eq_norm]
abbrev IntervalSupremumMetric := p093_l21

private def frequencyIndex : ℤ → ℕ
  | .ofNat 0 => 0
  | .ofNat (n + 1) => 2 * n + 1
  | .negSucc n => 2 * n + 2

def p093_l27 : ℕ ≃ ℤ where
  toFun
    | 0 => 0
    | n + 1 => if n % 2 = 0 then Int.ofNat (n / 2 + 1) else Int.negSucc (n / 2)
  invFun := frequencyIndex
  left_inv := by
    rintro (_ | n)
    · rfl
    · change frequencyIndex (if n % 2 = 0 then Int.ofNat (n / 2 + 1) else
        Int.negSucc (n / 2)) = n + 1
      split <;> rw [frequencyIndex] <;> omega
  right_inv := by
    rintro ((_ | n) | n)
    · rfl
    · change (if (2 * n) % 2 = 0 then Int.ofNat (2 * n / 2 + 1) else
        Int.negSucc (2 * n / 2)) = Int.ofNat (n + 1)
      rw [if_pos (show (2 * n) % 2 = 0 by omega), show 2 * n / 2 = n by omega]
    · change (if (2 * n + 1) % 2 = 0 then Int.ofNat ((2 * n + 1) / 2 + 1) else
        Int.negSucc ((2 * n + 1) / 2)) = Int.negSucc n
      rw [if_neg (show (2 * n + 1) % 2 ≠ 0 by omega), show (2 * n + 1) / 2 = n by omega]
abbrev AlternatingFrequencyOrder := p093_l27

theorem p093_l27_b (n : ℕ) :
    p093_l27 0 = 0 ∧ p093_l27 (2*n+1) = n + 1 ∧
      p093_l27 (2*n+2) = -((n : ℤ) + 1) := by
  refine ⟨rfl, ?_, ?_⟩ <;> apply p093_l27.symm.injective <;>
    rw [Equiv.symm_apply_apply] <;> rfl
abbrev ZeroThenOppositeFrequencies := p093_l27_b

def p093_l23 (f : ℝ → ℂ) := (1 / (2 * π)) • ∫ x in -π..π, f x
abbrev MeanCoefficient := p093_l23

private def phase (k : ℤ) (x : ℝ) := Complex.exp (-k * (π : ℂ) * Complex.I * x)

def p093_l24 (f : ℝ → ℂ) (n : ℕ) :=
  (1 / (2 * π)) • ∫ x in -π..π, phase (n+1) x * f x
abbrev OddCoefficient := p093_l24

def p093_l25 (f : ℝ → ℂ) (n : ℕ) :=
  (1 / (2 * π)) • ∫ x in -π..π, phase (-((n : ℤ)+1)) x * f x
abbrev EvenCoefficient := p093_l25

def p093_l26 (f : ℝ → ℂ) (n : ℕ) :=
  (1 / (2 * π)) • ∫ x in -π..π, phase (p093_l27 n) x * f x
abbrev PrintedCoefficientSequence := p093_l26

theorem p093_l26_b (f : ℝ → ℂ) (n : ℕ) :
    p093_l26 f 0 = p093_l23 f ∧ p093_l26 f (2*n+1) = p093_l24 f n ∧
      p093_l26 f (2*n+2) = p093_l25 f n := by
  obtain ⟨zero, odd, even⟩ := p093_l27_b n
  simp [p093_l26, zero, odd, even, p093_l23, p093_l24, p093_l25, phase]
abbrev PrintedCoefficientCases := p093_l26_b

def p094_l02 (f : ℝ → ℂ) := MemLp f 2 (volume.restrict (Ioc (-π) π))
abbrev IntervalSquareIntegrable := p094_l02

def p094_l05 (f g : ℝ → ℂ) := Real.sqrt ((2 * π)⁻¹ * ∫ x in -π..π, ‖f x - g x‖ ^ 2)
abbrev RootMeanSquareDistance := p094_l05

private lemma paddedCoefficient (f : ℝ → ℂ) (k : ℤ) :
    (1 / (2 * π)) • (∫ x in -π..π, phase k x * f x) =
      (4 / π) • fourierCoeffOn (by norm_num : (-4 : ℝ) < 4)
        ((Ioc (-π) π).indicator f) (4*k) := by
  have kernel (x : ℝ) : fourier (-(4*k)) (x : AddCircle ((4 : ℝ) - -4)) = phase k x := by
    rw [fourier_coe_apply, phase]
    congr 1
    push_cast
    ring
  have supported (x : ℝ) :
      phase k x * (Ioc (-π) π).indicator f x =
      (Ioc (-π) π).indicator (fun t => phase k t * f t) x := by
    by_cases inside : x ∈ Ioc (-π) π <;> simp [inside]
  have contained : Ioc (-π) π ⊆ Ioc (-4 : ℝ) 4 :=
    Ioc_subset_Ioc (by linarith [pi_lt_four]) pi_lt_four.le
  rw [fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
    intervalIntegral.integral_of_le (by norm_num : (-4 : ℝ) ≤ 4)]
  simp_rw [kernel, smul_eq_mul, supported]
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right contained, smul_smul]
  congr 1
  ring

theorem p094_l06 {f : ℝ → ℂ} (square : p094_l02 f) :
    Summable (fun n => ‖p093_l26 f n‖ ^ 2) := by
  have padded : MemLp ((Ioc (-π) π).indicator f) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioc).mpr square
  have series := (hasSum_sq_fourierCoeffOn (by norm_num : (-4 : ℝ) < 4)
    (padded.restrict _)).summable
  have embedding : Function.Injective (fun n => (4 : ℤ) * p093_l27 n) :=
    fun _ _ same => p093_l27.injective (mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) same)
  apply Summable.of_nonneg_of_le (fun n => sq_nonneg _) _
    ((series.comp_injective embedding).mul_left (‖4 / π‖ ^ 2))
  intro n
  rw [p093_l26, paddedCoefficient, norm_smul, mul_pow]
  exact le_rfl
abbrev PrintedCoefficientsSquareSummable := @p094_l06

theorem p093_l28 {f : ℝ → ℂ} (regular : ContinuousOn f (Icc (-π) π)) :
    Tendsto (p093_l26 f) atTop (𝓝 0) := by
  have square : p094_l02 f := by
    obtain ⟨M, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn regular
    exact MemLp.of_bound (regular.mono Ioc_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioc)
      M ((ae_restrict_mem measurableSet_Ioc).mono fun x member => bound x (Ioc_subset_Icc_self member))
  have limit := (p094_l06 square).tendsto_atTop_zero
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa using limit.sqrt
abbrev ContinuousDataHaveNullCoefficients := @p093_l28

private def pulse (a b : ℝ) := (Ioc a b).indicator (fun _ => (1 : ℂ))

private lemma pulseCoefficient {a b : ℝ} (ordered : a ≤ b) (inside : Ioc a b ⊆ Ioc (-π) π)
    (k : ℤ) : (∫ x in -π..π, phase k x * pulse a b x) = ∫ x in a..b, phase k x := by
  have cut (x : ℝ) : phase k x * pulse a b x = (Ioc a b).indicator (phase k) x := by
    by_cases member : x ∈ Ioc a b <;> simp [pulse, member]
  simp_rw [cut]
  rw [intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
    setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right inside,
    intervalIntegral.integral_of_le ordered]

theorem p094_l12_counterexample :
    ∃ f g, p094_l02 f ∧ p094_l02 g ∧ p093_l26 f = p093_l26 g ∧ 0 < p094_l05 f g := by
  have finite (a b : ℝ) : p094_l02 (pulse a b) :=
    (memLp_indicator_const 2 measurableSet_Ioc (1 : ℂ)
      (μ := volume) (.inr measure_Ioc_lt_top.ne)).restrict _
  have left : Ioc (-2 : ℝ) 0 ⊆ Ioc (-π) π :=
    Ioc_subset_Ioc (by linarith [pi_gt_three]) pi_pos.le
  have right : Ioc (0 : ℝ) 2 ⊆ Ioc (-π) π :=
    Ioc_subset_Ioc (by linarith [pi_pos]) (by linarith [pi_gt_three])
  refine ⟨pulse (-2) 0, pulse 0 2, finite _ _, finite _ _, ?_, ?_⟩
  · funext n
    have periodic (k : ℤ) (x : ℝ) : phase k (x + 2) = phase k x := by
      unfold phase
      push_cast
      rw [show -(k : ℂ) * π * Complex.I * (x + 2 : ℂ) =
        -(k : ℂ) * π * Complex.I * x + ((-k : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have shift := intervalIntegral.integral_comp_add_right
      (a := -2) (b := 0) (phase (p093_l27 n)) 2
    simp only [periodic, neg_add_cancel, zero_add] at shift
    rw [p093_l26, p093_l26, pulseCoefficient (by norm_num) left,
      pulseCoefficient (by norm_num) right, shift]
  · have squares (x : ℝ) : ‖pulse (-2) 0 x - pulse 0 2 x‖ ^ 2 =
        (Ioc (-2 : ℝ) 2).indicator (fun _ => (1 : ℝ)) x := by
      rw [← Set.Ioc_union_Ioc_eq_Ioc (by norm_num : (-2 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 2)]
      simp only [pulse, indicator, mem_union]
      by_cases first : x ∈ Ioc (-2 : ℝ) 0
      · have second : x ∉ Ioc (0 : ℝ) 2 := fun member => first.2.not_gt member.1
        simp [first, second]
      · by_cases second : x ∈ Ioc (0 : ℝ) 2 <;> simp [first, second]
    have inside : Ioc (-2 : ℝ) 2 ⊆ Ioc (-π) π :=
      Ioc_subset_Ioc (by linarith [pi_gt_three]) (by linarith [pi_gt_three])
    unfold p094_l05
    simp_rw [squares]
    rw [intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
      setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right inside,
      ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2), intervalIntegral.integral_const]
    norm_num
    positivity
abbrev PeriodTwoLosesDistinctPulses := p094_l12_counterexample

theorem p094_l08_counterexample :
    ∃ f g, p094_l02 f ∧ p094_l02 g ∧ p093_l26 f = p093_l26 g ∧
      ¬ f =ᵐ[volume.restrict (Ioc (-π) π)] g := by
  obtain ⟨f, g, first, second, same, apart⟩ := p094_l12_counterexample
  refine ⟨f, g, first, second, same, fun equal => apart.ne' ?_⟩
  have zero : ∫ x in -π..π, ‖f x - g x‖ ^ 2 = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]
    apply integral_eq_zero_of_ae
    filter_upwards [equal] with x agree
    simp [agree]
  rw [p094_l05, zero, mul_zero, Real.sqrt_zero]
abbrev PrintedCoefficientsAreNotInjective := p094_l08_counterexample

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

theorem p093_l28_counterexample :
    ∃ f : C(AddCircle (2 * π), ℂ), ContinuousOn (fun x : ℝ => f x) (Icc (-π) π) ∧
      p093_l26 (fun x => f x) 1 ≠ fourierCoeff f 1 := by
  refine ⟨1, continuousOn_const, ?_⟩
  have ordinary : fourierCoeff (1 : C(AddCircle (2 * π), ℂ)) 1 = 0 := by
    have constant : (1 : C(AddCircle (2 * π), ℂ)) = fourier 0 := by ext x; simp
    rw [constant, fourierCoeff_fourier]
    simp
  have rate : -((1 : ℤ) : ℂ) * π * Complex.I ≠ 0 := by
    simp [pi_ne_zero, Complex.I_ne_zero]
  have integral := integral_exp_mul_complex (a := -π) (b := π) rate
  have index : p093_l27 1 = 1 := rfl
  rw [ordinary, p093_l26, index]
  simp only [ContinuousMap.one_apply, mul_one, phase]
  rw [integral]
  refine smul_ne_zero (by positivity) (div_ne_zero (sub_ne_zero.mpr ?_) rate)
  intro same
  obtain ⟨n, shift⟩ := Complex.exp_eq_exp_iff_exists_int.mp same
  have scaled : ((2 * π : ℝ) : ℂ) * Complex.I * (π + n) = 0 := by
    push_cast at shift ⊢
    linear_combination -shift
  have integer : (π : ℂ) + n = 0 := by
    rcases mul_eq_zero.mp scaled with zero | zero
    · simp [pi_ne_zero, Complex.I_ne_zero] at zero
    · exact zero
  have whole : π + n = 0 := by exact_mod_cast integer
  have low : (-4 : ℝ) < n := by linarith [pi_lt_four]
  have high : (n : ℝ) < -3 := by linarith [pi_gt_three]
  have low' : -4 < n := by exact_mod_cast low
  have high' : n < -3 := by exact_mod_cast high
  omega
abbrev ConstantHasNonzeroPrintedCoefficient := p093_l28_counterexample

abbrev p094_l10 := Lp ℂ 2 (@AddCircle.haarAddCircle (2 * π) _)
abbrev PeriodicSquareData := p094_l10

-- The kernel has no extra `π` because of Errata Copson-027.
def p093_l28_corrected (f : PeriodicSquareData) (n : ℕ) :=
  fourierCoeff f (p093_l27 n)
abbrev NormalizedFourierSequence := p093_l28_corrected

theorem p093_l28_formula (f : PeriodicSquareData) (n : ℕ) :
    p093_l28_corrected f n =
      (1 / (2 * π)) • ∫ x in -π..π,
        Complex.exp (-(p093_l27 n : ℂ) * Complex.I * x) * f x := by
  rw [p093_l28_corrected, fourierCoeff_eq_intervalIntegral _ _ (-π),
    show -π + 2 * π = π by ring]
  have kernel (x : ℝ) :
      fourier (-(p093_l27 n)) (x : AddCircle (2 * π)) =
        Complex.exp (-(p093_l27 n : ℂ) * Complex.I * x) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    have nonzero : (π : ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
    field_simp
  simp_rw [kernel, smul_eq_mul]
abbrev PeriodNormalizedKernel := p093_l28_formula

-- The usual kernel is used because of Errata Copson-027.
theorem p094_l08_corrected (target : ℕ → ℂ) (square : Summable (fun n => ‖target n‖ ^ 2)) :
    ∃! f : PeriodicSquareData, p093_l28_corrected f = target := by
  have reordered : Memℓp (target ∘ p093_l27.symm) 2 := by
    apply memℓp_gen
    simpa [Function.comp_def] using square.comp_injective p093_l27.symm.injective
  let coordinates : lp (fun _ : ℤ => ℂ) 2 := ⟨_, reordered⟩
  let transform := (@fourierBasis (2 * π) _).repr
  refine ⟨transform.symm coordinates, ?_, ?_⟩
  · funext n
    rw [p093_l28_corrected, ← fourierBasis_repr]
    change transform (transform.symm coordinates) (p093_l27 n) = _
    rw [transform.apply_symm_apply]
    change target (p093_l27.symm (p093_l27 n)) = _
    rw [Equiv.symm_apply_apply]
  · intro g same
    apply transform.injective
    rw [transform.apply_symm_apply]
    apply lp.ext
    funext k
    change fourierBasis.repr g k = target (p093_l27.symm k)
    rw [fourierBasis_repr, ← same, p093_l28_corrected, Equiv.apply_symm_apply]
abbrev UniqueReconstructionModuloNullSets := p094_l08_corrected

-- The usual kernel is used because of Errata Copson-027.
theorem p094_l12_corrected (f g : PeriodicSquareData) :
    HasSum (fun n => ‖p093_l28_corrected f n - p093_l28_corrected g n‖ ^ 2)
      ((2 * π)⁻¹ * ∫ t in -π..π, ‖f t - g t‖ ^ 2) := by
  have sum := hasSum_sq_fourierCoeff (f - g)
  have integral :
      (∫ t, ‖(f - g) t‖ ^ 2 ∂AddCircle.haarAddCircle) =
        (2 * π)⁻¹ * ∫ t in -π..π, ‖f t - g t‖ ^ 2 := by
    calc
      _ = ∫ t, ‖f t - g t‖ ^ 2 ∂AddCircle.haarAddCircle := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_sub f g] with t same
        rw [same, Pi.sub_apply]
      _ = _ := by
        rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage _ (-π),
          show -π + 2 * π = π by ring, smul_eq_mul]
  rw [integral] at sum
  have reordered := (p093_l27.hasSum_iff).mpr sum
  simpa only [Function.comp_def, p093_l28_corrected, ← fourierBasis_repr, map_sub,
    lp.coeFn_sub, Pi.sub_apply] using reordered
abbrev ParsevalForDifferences := p094_l12_corrected

theorem p094_l05_b (f g : PeriodicSquareData) :
    p094_l05 (fun x => f x) (fun x => g x) = dist f g := by
  have energy : HasSum (fun k : ℤ => ‖fourierBasis.repr (f - g) k‖ ^ 2)
      (‖fourierBasis.repr (f - g)‖ ^ 2) := by
    apply_mod_cast lp.hasSum_norm ?_ (fourierBasis.repr (f - g))
    simp
  rw [LinearIsometryEquiv.norm_map] at energy
  have reordered : HasSum (fun n => ‖p093_l28_corrected f n - p093_l28_corrected g n‖ ^ 2)
      (‖f - g‖ ^ 2) := by
    simpa only [Function.comp_def, map_sub, lp.coeFn_sub, Pi.sub_apply, fourierBasis_repr,
      p093_l28_corrected] using (p093_l27.hasSum_iff).mpr energy
  rw [p094_l05, (p094_l12_corrected f g).unique reordered, Real.sqrt_sq (norm_nonneg _),
    dist_eq_norm]
abbrev IntervalRmsEqualsQuotientDistance := p094_l05_b

theorem p094_l06_corrected (f : PeriodicSquareData) :
    Summable (fun n => ‖p093_l28_corrected f n‖ ^ 2) :=
  (hasSum_sq_fourierCoeff f).summable.comp_injective p093_l27.injective
abbrev NormalizedCoefficientsSquareSummable := p094_l06_corrected

end Copson.MetricSpaces.Chapter07
