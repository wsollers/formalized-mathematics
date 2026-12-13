import Bruckner.ElementaryRealAnalysis.Chapter12.Parameter
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! §12.3, Example 12.11 and Exercise 4. The denominator in the
printed derivative is missing the square of the radical. The strict
integral comparison below rules out equality for every stated modulus. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter08 Real Set

abbrev p728_l04 (y : ℝ) := ∫ x in (0 : ℝ)..π / 2, 1 / √(1 - y ^ 2 * sin x ^ 2)

abbrev CompleteEllipticIntegralFirstKind := p728_l04

private theorem radicalPositive {y : ℝ} (hy : 0 ≤ y) (hy' : y < 1) (x : ℝ) :
    0 < 1 - y ^ 2 * sin x ^ 2 := by
  have h : y ^ 2 < 1 := by nlinarith
  exact sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_right (sq_nonneg _) (sin_sq_le_one x)) h)

private theorem ellipticSliceDerivative {y : ℝ} (hy : 0 ≤ y) (hy' : y < 1) (x : ℝ) :
    HasDerivAt (fun t => 1 / √(1 - t ^ 2 * sin x ^ 2))
      (y * sin x ^ 2 / (√(1 - y ^ 2 * sin x ^ 2)) ^ 3) y := by
  have hr := radicalPositive hy hy' x
  have hs := Real.sqrt_pos.mpr hr
  have h := (((hasDerivAt_pow 2 y).mul_const (sin x ^ 2)).const_sub 1).sqrt hr.ne'
  apply ((hasDerivAt_const y (1 : ℝ)).fun_div h hs.ne').congr_deriv
  norm_num
  <;> field_simp
  <;> ring

theorem example_12_11_corrected {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasRiemannIntegral (fun x => 1 / √(1 - y ^ 2 * sin x ^ 2)) 0 (π / 2)
      (CompleteEllipticIntegralFirstKind y) ∧
    HasRiemannIntegral (fun x => y * sin x ^ 2 / (√(1 - y ^ 2 * sin x ^ 2)) ^ 3) 0 (π / 2)
      (∫ x in (0 : ℝ)..π / 2, y * sin x ^ 2 / (√(1 - y ^ 2 * sin x ^ 2)) ^ 3) ∧
    HasDerivAt CompleteEllipticIntegralFirstKind
      (∫ x in (0 : ℝ)..π / 2, y * sin x ^ 2 / (√(1 - y ^ 2 * sin x ^ 2)) ^ 3) y := by
  obtain ⟨d, hyd, hd⟩ := exists_between hy.2
  let R := uIcc (0 : ℝ) (π / 2) ×ˢ Icc 0 d
  let f := fun x t : ℝ => 1 / √(1 - t ^ 2 * sin x ^ 2)
  let g := fun x t : ℝ => t * sin x ^ 2 / (√(1 - t ^ 2 * sin x ^ 2)) ^ 3
  have hs : ContinuousOn (fun p : ℝ × ℝ => √(1 - p.2 ^ 2 * sin p.1 ^ 2)) R := by
    fun_prop
  have hn : ∀ p ∈ R, √(1 - p.2 ^ 2 * sin p.1 ^ 2) ≠ 0 :=
    fun p hp => (Real.sqrt_pos.mpr (radicalPositive hp.2.1 (hp.2.2.trans_lt hd) p.1)).ne'
  have hf : ContinuousOn (Function.uncurry f) R :=
    (continuousOn_const (c := (1 : ℝ))).div hs hn
  have hc : ContinuousOn (fun p : ℝ × ℝ => p.2 * sin p.1 ^ 2) R := by fun_prop
  have hg : ContinuousOn (Function.uncurry g) R :=
    hc.div (hs.pow 3) (fun p hp => pow_ne_zero 3 (hn p hp))
  have hmem : y ∈ Icc 0 d := ⟨hy.1.le, hyd.le⟩
  have h₁ := (p724_l22 hf hmem).1
  have h₂ := (p724_l22 hg hmem).1
  rw [uIcc_of_le pi_div_two_pos.le] at h₁ h₂
  refine ⟨continuous_hasRiemannIntegral pi_div_two_pos h₁,
    continuous_hasRiemannIntegral pi_div_two_pos h₂, ?_⟩
  exact (theorem_12_9 hf hg (fun x _ t ht =>
    (ellipticSliceDerivative ht.1 (ht.2.trans_lt hd) x).hasDerivWithinAt) hmem).hasDerivAt
      (Icc_mem_nhds hy.1 hyd)

abbrev CorrectDerivativeOfTheCompleteEllipticIntegral := @example_12_11_corrected

theorem example_12_11_counterexample {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasRiemannIntegral (fun x => y * sin x ^ 2 / √(1 - y ^ 2 * sin x ^ 2)) 0 (π / 2)
      (∫ x in (0 : ℝ)..π / 2, y * sin x ^ 2 / √(1 - y ^ 2 * sin x ^ 2)) ∧
    (∫ x in (0 : ℝ)..π / 2, y * sin x ^ 2 / √(1 - y ^ 2 * sin x ^ 2)) <
      deriv CompleteEllipticIntegralFirstKind y ∧
    ¬ HasDerivAt CompleteEllipticIntegralFirstKind
      (∫ x in (0 : ℝ)..π / 2, y * sin x ^ 2 / √(1 - y ^ 2 * sin x ^ 2)) y := by
  have hp (x : ℝ) := radicalPositive hy.1.le hy.2 x
  have hs (x : ℝ) := Real.sqrt_pos.mpr (hp x)
  have hnum : Continuous (fun x : ℝ => y * sin x ^ 2) := by fun_prop
  have hden : Continuous (fun x : ℝ => √(1 - y ^ 2 * sin x ^ 2)) := by fun_prop
  have hf := hnum.div hden (fun x => (hs x).ne')
  have hg := hnum.div (hden.pow 3) (fun x => pow_ne_zero 3 (hs x).ne')
  have hlt : (∫ x in (0 : ℝ)..π / 2, y * sin x ^ 2 / √(1 - y ^ 2 * sin x ^ 2)) <
      deriv CompleteEllipticIntegralFirstKind y := by
    rw [(example_12_11_corrected hy).2.2.deriv]
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      pi_div_two_pos hf.continuousOn hg.continuousOn
    · intro x _
      apply div_le_div_of_nonneg_left (mul_nonneg hy.1.le (sq_nonneg _)) (pow_pos (hs x) 3)
      change (√(1 - y ^ 2 * sin x ^ 2)) ^ 3 ≤ √(1 - y ^ 2 * sin x ^ 2)
      rw [pow_succ, Real.sq_sqrt (hp x).le]
      exact mul_le_of_le_one_left (hs x).le (sub_le_self _ (by positivity))
    · refine ⟨π / 2, right_mem_Icc.mpr pi_div_two_pos.le, ?_⟩
      have hn : 0 < y * sin (π / 2) ^ 2 := by simpa using hy.1
      apply div_lt_div_of_pos_left hn (pow_pos (hs (π / 2)) 3)
      change (√(1 - y ^ 2 * sin (π / 2) ^ 2)) ^ 3 < √(1 - y ^ 2 * sin (π / 2) ^ 2)
      rw [pow_succ, Real.sq_sqrt (hp (π / 2)).le]
      apply mul_lt_of_lt_one_left (hs _)
      exact sub_lt_self _ (mul_pos (sq_pos_of_pos hy.1) (by rw [sin_pi_div_two]; norm_num))
  exact ⟨continuous_hasRiemannIntegral pi_div_two_pos hf.continuousOn,
    hlt, fun h => hlt.ne h.deriv.symm⟩

abbrev PrintedEllipticDerivativeIsStrictlyTooSmall := @example_12_11_counterexample

abbrev p730_l04 (k y : ℝ) := ∫ t in (0 : ℝ)..y, √(1 - k ^ 2 * sin t ^ 2)

abbrev IncompleteEllipticIntegralSecondKind := p730_l04

theorem exercise_12_3_4 (k y : ℝ)
    (hreal : ∀ t ∈ uIcc (0 : ℝ) y, 0 ≤ 1 - k ^ 2 * sin t ^ 2) :
    OrientedRiemannIntegral (fun t => √(1 - k ^ 2 * sin t ^ 2)) 0 y (p730_l04 k y) ∧
    HasDerivWithinAt (p730_l04 k) (√(1 - k ^ 2 * sin y ^ 2))
      {z | ∀ t ∈ uIcc (0 : ℝ) z, 0 ≤ 1 - k ^ 2 * sin t ^ 2} y ∧
    HasDerivAt (p730_l04 k) (√(1 - k ^ 2 * sin y ^ 2)) y ∧
    (deriv (p730_l04 k) y) ^ 2 = 1 - k ^ 2 * sin y ^ 2 := by
  have hc : Continuous (fun t : ℝ => √(1 - k ^ 2 * sin t ^ 2)) := by fun_prop
  have hd : HasDerivAt (p730_l04 k) (√(1 - k ^ 2 * sin y ^ 2)) y :=
    (hc.integral_hasStrictDerivAt 0 y).hasDerivAt
  refine ⟨(Parameter.oriented (a := 0) (b := y) hc.continuousOn).2,
    hd.hasDerivWithinAt, hd, ?_⟩
  rw [hd.deriv, Real.sq_sqrt (hreal _ right_mem_uIcc)]

abbrev DifferentiateTheSecondKindIntegral := exercise_12_3_4

end Bruckner.ElementaryRealAnalysis.Chapter12
