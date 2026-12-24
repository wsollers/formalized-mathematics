import Tao.Analysis2.Chapter03.SupportIntervals
import Tao.Analysis2.Chapter03.IntervalPolynomials
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Indicator

/-! Exercises 3.8.2 and 3.8.9. Estimate the integral of powers of 1−x² (PDF 76–78). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Set Filter Topology Polynomial
open scoped Classical

variable {a b ε δ : ℝ} {f : ℝ → ℝ}

def remark_3_8_17 (a b : ℝ) (f : ℝ → ℝ) := (Icc a b).indicator f
abbrev ExtendByZero := remark_3_8_17

theorem continuousExtensionByZero (hab : a ≤ b) (h : ContinuousOn f (Icc a b))
    (ha : f a = 0) (hb : f b = 0) : Continuous (ExtendByZero a b f) := by
  apply continuous_indicator
  · intro x hx
    rw [frontier_Icc hab] at hx
    rcases hx with rfl|hx
    · exact ha
    · rw [mem_singleton_iff] at hx
      rwa [hx]
  · rwa [isClosed_Icc.closure_eq]

theorem lemma_3_8_16 (h : ContinuousOn f (Icc 0 1)) (ha : f 0 = 0) (hb : f 1 = 0) :
    Continuous (ExtendByZero 0 1 f) :=
  continuousExtensionByZero zero_le_one h ha hb

abbrev ContinuousZeroExtension := @lemma_3_8_16
abbrev exercise_3_8_9 := @lemma_3_8_16
abbrev VerifyContinuousZeroExtension := @exercise_3_8_9

theorem exercise_3_8_2_a (y : ℝ) (hy : 0 ≤ y) (h : y ≤ 1) (n : ℕ) :
    1 - n*y ≤ (1-y)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr h))
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (pow_nonneg hy 2)]

abbrev PowerLowerBound := exercise_3_8_2_a

def kernelPower (n : ℕ) (x : ℝ) := (1-x^2)^n

theorem kernelNonneg (n : ℕ) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : 0 ≤ kernelPower n x :=
  pow_nonneg (sub_nonneg.mpr (by nlinarith [hx.1,hx.2])) _

def quadraticPrimitive (n : ℕ) (x : ℝ) := x - n*x^3/3

lemma quadraticPrimitiveSlope (n : ℕ) (x : ℝ) :
    HasDerivAt (quadraticPrimitive n) (1 - n*x^2) x := by
  apply ((hasDerivAt_id' x).sub (((hasDerivAt_pow 3 x).const_mul (n : ℝ)).div_const 3)).congr_deriv
  norm_num
  ring

lemma quadraticPrimitiveIncrement (n : ℕ) (hn : 0 < n) :
    let u := 1 / Real.sqrt n
    quadraticPrimitive n u - quadraticPrimitive n (-u) = 4*u/3 := by
  intro u
  have radius : (n : ℝ) * u^2 = 1 := by
    unfold u
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  unfold quadraticPrimitive
  linarith [congrArg (· * u) radius]

lemma quadraticMinorantArea (n : ℕ) (hn : 0 < n) :
    let u := 1 / Real.sqrt n
    RiemannArea (fun x => 1 - n*x^2) (-u) u (4*u/3) := by
  intro u
  have positive : 0 < u := by unfold u; positivity
  rw [← quadraticPrimitiveIncrement n hn]
  exact RiemannArea.ofDerivativeOn (by linarith) (by fun_prop) fun x _ => quadraticPrimitiveSlope n x

theorem exercise_3_8_2_b (n : ℕ) (hn : 0 < n) :
    ∃ A, RiemannArea (kernelPower n) (-1) 1 A ∧ 1 / Real.sqrt n ≤ A := by
  let u := 1 / Real.sqrt n
  have positive : 0 < u := by unfold u; positivity
  have inside : u ≤ 1 := by
    have root : (1 : ℝ) ≤ Real.sqrt n := by
      simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by exact_mod_cast hn)
    exact (one_div_le_one_div_of_le zero_lt_one root).trans (by norm_num)
  have continuous : ContinuousOn (kernelPower n) (Icc (-1) 1) := by
    unfold kernelPower
    fun_prop
  obtain ⟨A, area⟩ := continuousIntervalArea continuous
  rw [ClosedIntervalArea, if_pos (by norm_num : (-1 : ℝ) ≤ 1)] at area
  refine ⟨A, area, le_trans (b := 4*u/3) (by change u ≤ _; linarith) ?_⟩
  apply (quadraticMinorantArea n hn).lower.2
  rintro s ⟨g, step, below⟩
  apply area.lower.1
  refine ⟨_, step.extendByZero (neg_le_neg inside) inside, fun x hx => ?_⟩
  by_cases central : x ∈ Icc (-u) u
  · rw [indicator_of_mem central]
    exact (below x central).trans
      (exercise_3_8_2_a (x^2) (sq_nonneg x) (by nlinarith [hx.1, hx.2]) n)
  · rw [indicator_of_notMem central]
    exact kernelNonneg n x hx

abbrev KernelIntegralLowerBound := exercise_3_8_2_b

end
end Tao.Analysis2.Chapter03
