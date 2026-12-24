import Tao.Analysis2.Chapter03.ConvolutionArea
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Remark 3.8.12, PDF 74. Mere differentiability allows a derivative
that is unbounded even where the other factor equals one. -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Set Filter Topology

def rapidWave (x : ℝ) := x^2 * Real.sin ((x^2)⁻¹)

def rapidWaveSlope (x : ℝ) :=
  2*x * Real.sin ((x^2)⁻¹) - (2/x) * Real.cos ((x^2)⁻¹)

lemma rapidWaveDerivative (x : ℝ) : HasDerivAt rapidWave (rapidWaveSlope x) x := by
  by_cases zero : x = 0
  · subst x
    apply hasDerivAt_iff_tendsto_slope.mpr
    apply Metric.tendsto_nhdsWithin_nhds.mpr
    intro ε positive
    refine ⟨ε, positive, fun y hy near => ?_⟩
    have nonzero : y ≠ 0 := hy
    have quotient : slope rapidWave 0 y = y * Real.sin ((y^2)⁻¹) := by
      rw [slope_def_field]
      simp only [rapidWave, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero]
      field_simp
    rw [quotient, Real.dist_eq, show rapidWaveSlope 0 = 0 by simp [rapidWaveSlope],
      sub_zero, abs_mul]
    rw [Real.dist_eq, sub_zero] at near
    exact (mul_le_of_le_one_right (abs_nonneg y) (Real.abs_sin_le_one _)).trans_lt near
  · have square := hasDerivAt_pow 2 x
    apply (square.mul (square.inv (pow_ne_zero 2 zero)).sin).congr_deriv
    norm_num [rapidWaveSlope]
    field_simp
    ring

lemma rapidWaveLargeSlope (M : ℝ) : ∃ x ∈ Icc (-1 : ℝ) 1, M < |rapidWaveSlope x| := by
  have circle : 0 < 2 * Real.pi := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((|M| + 1)^2 / (2*Real.pi))
  have big := (div_lt_iff₀ circle).mp hn
  let u := Real.sqrt (n * (2*Real.pi))
  have square : u^2 = n * (2*Real.pi) := Real.sq_sqrt (by positivity)
  have nonnegative : 0 ≤ u := Real.sqrt_nonneg _
  have large : |M| + 1 < u := by nlinarith [abs_nonneg M]
  have unit : 1 < u := by linarith [abs_nonneg M]
  have positive : 0 < u := zero_lt_one.trans unit
  have small : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ unit.le
  have phase : ((u⁻¹)^2)⁻¹ = n * (2*Real.pi) := by rw [inv_pow, inv_inv, square]
  have sine : Real.sin (n * (2*Real.pi)) = 0 := by simpa using Real.sin_nat_mul_two_pi_sub 0 n
  refine ⟨u⁻¹, ⟨by linarith [inv_pos.mpr positive], small⟩, ?_⟩
  rw [rapidWaveSlope, phase, sine, Real.cos_nat_mul_two_pi, mul_zero, zero_sub,
    abs_neg, div_inv_eq_mul, mul_one, abs_of_pos (by positivity : 0 < 2*u)]
  linarith [le_abs_self M]

private lemma boundFromSupportArea {f : ℝ → ℝ} {A : ℝ} (integral : CompactArea f A) :
    ∃ M, ∀ x, |f x| ≤ M := by
  obtain ⟨_, a, b, support, area⟩ := integral
  by_cases ordered : a ≤ b
  · rw [ClosedIntervalArea, if_pos ordered] at area
    obtain ⟨B, bound⟩ := area.bounded
    refine ⟨|B|, fun x => ?_⟩
    by_cases inside : x ∈ Icc a b
    · exact (bound x inside).trans (le_abs_self B)
    · rw [support x inside, abs_zero]
      exact abs_nonneg _
  · refine ⟨0, fun x => ?_⟩
    rw [support x (fun hx => ordered (hx.1.trans hx.2)), abs_zero]

theorem remark_3_8_12_derivative_counterexample :
    ∃ f g : ℝ → ℝ, Differentiable ℝ f ∧ Differentiable ℝ g ∧
      CompactlySupported f ∧ CompactlySupported g ∧
      ¬ ∃ t, CompactArea (integrand (deriv f) g 0) t := by
  let g : ContDiffBump (0:ℝ) := ⟨2,3,by norm_num,by norm_num⟩
  let f (x : ℝ) := rapidWave x * g x
  have hg : Differentiable ℝ g := (g.contDiff (n := 1)).differentiable one_ne_zero
  have hf : Differentiable ℝ f := fun x =>
    (rapidWaveDerivative x).differentiableAt.mul (hg x)
  have hs : SupportedOn (-3) 3 g := by
    intro x hx
    apply g.zero_of_le_dist
    rw [Real.dist_eq,sub_zero]
    exact le_of_not_gt (fun h => hx (abs_le.mp h.le))
  refine ⟨f,g,hf,hg,⟨-3,3,fun x hx => by simp [f,hs x hx]⟩,⟨-3,3,hs⟩,?_⟩
  rintro ⟨t,hI⟩
  obtain ⟨M, bound⟩ := boundFromSupportArea hI
  obtain ⟨x, hx, large⟩ := rapidWaveLargeSlope M
  have small := bound x
  have hb : x ∈ Metric.ball (0:ℝ) g.rIn := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact (abs_le.mpr hx).trans_lt (by norm_num [g])
  have he : f =ᶠ[𝓝 x] rapidWave := (g.eventuallyEq_one_of_mem_ball hb).mono
    (fun z hz => by change g z = 1 at hz; simp [f,hz])
  have hd : deriv f x = rapidWaveSlope x :=
    ((rapidWaveDerivative x).congr_of_eventuallyEq he).deriv
  have hm : 0-x ∈ Metric.closedBall (0:ℝ) g.rIn := by
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,zero_sub,abs_neg]
    exact (abs_le.mpr hx).trans (by norm_num [g])
  rw [integrand,hd,g.one_of_mem_closedBall hm,mul_one] at small
  exact large.not_ge small

abbrev UnboundedDerivativeConvolutionInput := remark_3_8_12_derivative_counterexample

end
end Tao.Analysis2.Chapter03
