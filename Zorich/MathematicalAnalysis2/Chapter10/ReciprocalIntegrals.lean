import Zorich.MathematicalAnalysis2.Chapter10.ContinuousProducts
import Zorich.MathematicalAnalysis2.Chapter10.CauchyBunyakovskii
import Mathlib.Topology.Order.IntermediateValue

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

variable {a b : ℝ}

-- PDF 65:35–39. Both integrals use only the restriction to [a,b].
def reciprocalIntegralProduct (a b : ℝ) (f : ℝ → ℝ) :=
  (∫ t in a..b, f t) * (∫ t in a..b, 1 / f t)

-- For f positive apply (10.16) to the two continuous functions
-- √f and 1/√f. Their pointwise product is identically one.
private theorem positiveReciprocalBound (ab : a < b) (f : ℝ → ℝ)
    (continuous : ContinuousOn f (Icc a b)) (positive : ∀ t ∈ Icc a b, 0 < f t) :
    (b - a)^2 ≤ reciprocalIntegralProduct a b f := by
  let root : ScalarCurve ℝ a b :=
    ⟨fun t => √(f t), (continuousOn_iff_continuous_restrict.mp continuous).sqrt⟩
  have nonzero (t : Icc a b) : root t ≠ 0 :=
    (Real.sqrt_pos.mpr (positive t t.property)).ne'
  let reciprocal : ScalarCurve ℝ a b :=
    ⟨fun t => (root t)⁻¹, root.continuous.inv₀ nonzero⟩
  have square (t : Icc a b) : root t * root t = f t :=
    Real.mul_self_sqrt (positive t t.property).le
  have mixed : formula_10_15 root reciprocal = b - a := by
    calc
      _ = ∫ _ in a..b, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le ab.le] at ht
        rw [productAt _ _ ht, RCLike.conj_to_real]
        exact mul_inv_cancel₀ (nonzero ⟨t,ht⟩)
      _ = b - a := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have left : formula_10_15 root root = ∫ t in a..b, f t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le ab.le] at ht
    rw [productAt _ _ ht, RCLike.conj_to_real]
    exact square ⟨t,ht⟩
  have right : formula_10_15 reciprocal reciprocal = ∫ t in a..b, 1 / f t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le ab.le] at ht
    rw [productAt _ _ ht, RCLike.conj_to_real]
    change (root ⟨t,ht⟩)⁻¹ * (root ⟨t,ht⟩)⁻¹ = 1 / f t
    rw [← mul_inv, square, one_div]
  have bound := formula_10_16 (example_10_1_12 ℝ ab) root reciprocal
  unfold diagonal at bound
  rw [mixed, Real.norm_eq_abs, sq_abs, left, right] at bound
  exact bound

-- The intermediate value property forces a constant sign. Changing
-- both signs leaves the product unchanged.
private theorem reciprocalBound (ab : a < b) (f : ℝ → ℝ)
    (continuous : ContinuousOn f (Icc a b)) (nonzero : ∀ t ∈ Icc a b, f t ≠ 0) :
    (b - a)^2 ≤ reciprocalIntegralProduct a b f := by
  by_cases positive : ∀ t ∈ Icc a b, 0 < f t
  · exact positiveReciprocalBound ab f continuous positive
  push Not at positive
  obtain ⟨x,hx,negative⟩ := positive
  have opposite : ∀ t ∈ Icc a b, 0 < -f t := by
    intro y hy
    apply neg_pos.mpr
    by_contra! nonnegative
    obtain ⟨z,hz,zero⟩ := isPreconnected_Icc.intermediate_value hx hy continuous
      (show 0 ∈ Icc (f x) (f y) from ⟨negative,nonnegative⟩)
    exact nonzero z hz zero
  have bound := positiveReciprocalBound ab (fun t => -f t) continuous.neg opposite
  simpa only [reciprocalIntegralProduct, div_neg, intervalIntegral.integral_neg,
    neg_mul_neg] using bound

-- The constant function one attains the lower bound.
theorem exercise_10_1_6 (ab : a ≤ b) :
    IsGLB {r : ℝ | ∃ f : ℝ → ℝ, ContinuousOn f (Icc a b) ∧
      (∀ t ∈ Icc a b, f t ≠ 0) ∧ reciprocalIntegralProduct a b f = r} ((b - a)^2) := by
  apply IsLeast.isGLB
  constructor
  · refine ⟨fun _ => 1, continuousOn_const, fun _ _ => one_ne_zero, ?_⟩
    simp [reciprocalIntegralProduct, intervalIntegral.integral_const, sq]
  rintro _ ⟨f,continuous,nonzero,rfl⟩
  rcases ab.eq_or_lt with rfl | strict
  · simp [reciprocalIntegralProduct]
  exact reciprocalBound strict f continuous nonzero

abbrev ReciprocalIntegralGreatestLowerBound := @exercise_10_1_6

end
end Zorich.MathematicalAnalysis2.Chapter10
