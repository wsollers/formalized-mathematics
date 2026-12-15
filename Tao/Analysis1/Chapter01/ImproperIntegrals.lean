import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! §1.2, Examples 1.2.6 and 1.2.9 (PDF 23–25). Integrate on compact
intervals by the fundamental theorem, then let the cutoffs escape.
The two cutoffs of a whole-line integral vary independently. -/

namespace Tao.Analysis1.Chapter01

noncomputable section

open Filter Real MeasureTheory Set
open scoped Topology

theorem p023_l97 (f : ℝ × ℝ → ℝ) (hf : Integrable f (volume.prod volume)) :
    (∫ z, f z ∂(volume.prod volume)) = (∫ y, ∫ x, f (x, y)) ∧
    (∫ z, f z ∂(volume.prod volume)) = (∫ x, ∫ y, f (x, y)) :=
  ⟨integral_prod_symm f hf, integral_prod f hf⟩

abbrev TwoSlicingsOfAnIntegrableSurface := p023_l97

def example_1_2_6_kernel (x y : ℝ) := exp (-(x * y)) - x * y * exp (-(x * y))

abbrev ExponentialKernel := example_1_2_6_kernel

theorem example_1_2_6_y (x b : ℝ) :
    (∫ y in (0 : ℝ)..b, example_1_2_6_kernel x y) = b * exp (-(x * b)) := by
  have hd (y : ℝ) :
      HasDerivAt (fun t : ℝ => t * exp (-(x * t))) (example_1_2_6_kernel x y) y := by
    apply ((hasDerivAt_id' y).fun_mul ((hasDerivAt_id' y).const_mul x).neg.exp).congr_deriv
    simp only [example_1_2_6_kernel, Pi.neg_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => t * exp (-(x * t))) (fun y _ => hd y)
    ((show Continuous (example_1_2_6_kernel x) by
      unfold example_1_2_6_kernel; fun_prop).intervalIntegrable _ _)]
  simp

abbrev IntegrateExponentialKernelInY := example_1_2_6_y

theorem example_1_2_6_x (y b : ℝ) :
    (∫ x in (0 : ℝ)..b, example_1_2_6_kernel x y) = b * exp (-(b * y)) := by
  simpa [example_1_2_6_kernel, mul_comm y] using example_1_2_6_y y b

abbrev IntegrateExponentialKernelInX := example_1_2_6_x

theorem example_1_2_6_positive (y : ℝ) (hy : 0 < y) :
    Tendsto (fun b => ∫ x in (0 : ℝ)..b, example_1_2_6_kernel x y) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.atTop_mul_const hy)).div_const y
  rw [zero_div] at h
  apply h.congr
  intro b
  rw [example_1_2_6_x]
  simp only [Function.comp_apply, id_eq, pow_one]
  field_simp <;> ring

abbrev PositiveSliceLimit := example_1_2_6_positive

theorem p024_l49_counterexample :
    Tendsto (fun b => ∫ x in (0 : ℝ)..b, example_1_2_6_kernel x 0) atTop atTop ∧
    ¬ Tendsto (fun b => ∫ x in (0 : ℝ)..b, example_1_2_6_kernel x 0) atTop (𝓝 0) := by
  have h : Tendsto (fun b => ∫ x in (0 : ℝ)..b, example_1_2_6_kernel x 0) atTop atTop := by
    simp only [example_1_2_6_x, mul_zero, neg_zero, exp_zero, mul_one]
    exact tendsto_id
  exact ⟨h, not_tendsto_nhds_of_tendsto_atTop h 0⟩

abbrev DivergenceAtTheZeroSlice := p024_l49_counterexample

theorem example_1_2_6_left (b : ℝ) :
    (∫ x in (0 : ℝ)..b, ∫ y in (0 : ℝ)..1, example_1_2_6_kernel x y) = 1 - exp (-b) := by
  simp only [example_1_2_6_y, mul_one, one_mul]
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => -exp (-t)) (exp (-x)) x := by
    apply ((hasDerivAt_id' x).neg.exp.neg).congr_deriv
    simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => -exp (-t)) (fun x _ => hd x)
    ((show Continuous (fun x : ℝ => exp (-x)) by fun_prop).intervalIntegrable _ _)]
  simp only [neg_zero, exp_zero]
  ring

abbrev ExponentialOuterTruncation := example_1_2_6_left

theorem example_1_2_6 :
    Tendsto (fun b => ∫ x in (0 : ℝ)..b, ∫ y in (0 : ℝ)..1, example_1_2_6_kernel x y)
      atTop (𝓝 1) ∧
    (∀ y ∈ Ioc (0 : ℝ) 1,
      Tendsto (fun b => ∫ x in (0 : ℝ)..b, example_1_2_6_kernel x y) atTop (𝓝 0)) ∧
    (∀ g : ℝ → ℝ, (∀ y ∈ Ioc (0 : ℝ) 1,
      Tendsto (fun b => ∫ x in (0 : ℝ)..b, example_1_2_6_kernel x y) atTop (𝓝 (g y))) →
      (∫ y in (0 : ℝ)..1, g y) = 0) ∧ (1 : ℝ) ≠ 0 := by
  refine ⟨?_, fun y hy => example_1_2_6_positive y hy.1, ?_, one_ne_zero⟩
  · simp only [example_1_2_6_left]
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_sub 1
  · intro g hg
    rw [intervalIntegral.integral_of_le zero_le_one]
    calc
      _ = ∫ _y in Ioc (0 : ℝ) 1, (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro y hy
        exact tendsto_nhds_unique (hg y hy) (example_1_2_6_positive y hy.1)
      _ = 0 := by simp

abbrev ReversingImproperIntegralsChangesValue := example_1_2_6

def example_1_2_9_kernel (x y : ℝ) := 1 / (1 + (x - y) ^ 2)

abbrev TranslatedCauchyKernel := example_1_2_9_kernel

theorem example_1_2_9_primitive (a b y : ℝ) :
    (∫ x in a..b, example_1_2_9_kernel x y) = arctan (b - y) - arctan (a - y) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => arctan (x - y))
  · intro x _
    simpa [example_1_2_9_kernel] using ((hasDerivAt_id' x).sub_const y).arctan
  · apply Continuous.intervalIntegrable
    unfold example_1_2_9_kernel
    refine Continuous.div₀ continuous_const ?_ ?_
    · fun_prop
    · intro x
      positivity

abbrev ArctangentPrimitive := example_1_2_9_primitive

theorem example_1_2_9_mass (y : ℝ) :
    Tendsto (fun p : ℝ × ℝ => ∫ x in p.1..p.2, example_1_2_9_kernel x y)
      (atBot ×ˢ atTop) (𝓝 π) := by
  have ht : Tendsto (fun p : ℝ × ℝ => p.2 - y) (atBot ×ˢ atTop) atTop := by
    simpa only [sub_eq_add_neg] using
      (tendsto_atTop_add_const_right (atBot ×ˢ atTop) (-y)
        (tendsto_snd : Tendsto (@Prod.snd ℝ ℝ) (atBot ×ˢ atTop) atTop))
  have hb : Tendsto (fun p : ℝ × ℝ => p.1 - y) (atBot ×ˢ atTop) atBot := by
    simpa only [sub_eq_add_neg] using
      (tendsto_atBot_add_const_right (atBot ×ˢ atTop) (-y)
        (tendsto_fst : Tendsto (@Prod.fst ℝ ℝ) (atBot ×ˢ atTop) atBot))
  have h := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ht).sub
    ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hb)
  rw [show π / 2 - -(π / 2) = π by ring] at h
  simpa only [example_1_2_9_primitive, Function.comp_def] using h

abbrev TranslatesHaveMassPi := example_1_2_9_mass

theorem example_1_2_9_pointwise (x : ℝ) :
    Tendsto (fun y => example_1_2_9_kernel x y) atTop (𝓝 0) := by
  have h : Tendsto (fun y : ℝ => y - x) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-x) tendsto_id
  have hd := tendsto_atTop_add_const_left atTop (1 : ℝ)
    ((tendsto_pow_atTop (n := 2) (by decide)).comp h)
  apply (tendsto_inv_atTop_zero.comp hd).congr
  intro y
  simp only [Function.comp_apply, example_1_2_9_kernel, one_div, sub_sq_comm y x]

abbrev TranslatesVanishPointwise := example_1_2_9_pointwise

theorem example_1_2_9 :
    Tendsto (fun y => limUnder (atBot ×ˢ atTop)
      (fun p : ℝ × ℝ => ∫ x in p.1..p.2, example_1_2_9_kernel x y)) atTop (𝓝 π) ∧
    Tendsto (fun p : ℝ × ℝ => ∫ x in p.1..p.2, limUnder atTop (example_1_2_9_kernel x))
      (atBot ×ˢ atTop) (𝓝 0) ∧ π ≠ 0 := by
  refine ⟨?_, ?_, Real.pi_pos.ne'⟩
  · simp_rw [fun y => (example_1_2_9_mass y).limUnder_eq]
    exact tendsto_const_nhds
  · simp_rw [fun x => (example_1_2_9_pointwise x).limUnder_eq]
    simpa using (tendsto_const_nhds :
      Tendsto (fun _ : ℝ × ℝ => (0 : ℝ)) (atBot ×ˢ atTop) (𝓝 0))

abbrev IntegratingTheLimitLosesMass := example_1_2_9

end

end Tao.Analysis1.Chapter01
