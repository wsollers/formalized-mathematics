import Zorich.MathematicalAnalysis1.Chapter05.Rules
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Artanh

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Real Set Topology
variable {x : ℝ}

-- 220:26-47 example HyperbolicPair | Example 14: exponential definitions, parity and hyperbola identity.
theorem example_5_2_14 (x : ℝ) : sinh x = (exp x-exp (-x))/2 ∧ cosh x = (exp x+exp (-x))/2 ∧
    sinh (-x) = -sinh x ∧ cosh (-x) = cosh x ∧ cosh x^2-sinh x^2 = 1 :=
  ⟨sinh_eq x,cosh_eq x,sinh_neg x,cosh_neg x,cosh_sq_sub_sinh_sq x⟩

-- 220:48-221:25 figure HyperbolicGraphs | Fig. 5.7: sinh and arsinh are mutually inverse increasing homeomorphisms, cosh has minimum one.
theorem figure_5_7 : StrictMono sinh ∧ Continuous sinh ∧ Function.Bijective sinh ∧
    StrictMono arsinh ∧ Continuous arsinh ∧ (∀ x, sinh (arsinh x) = x) ∧
    (∀ x, arsinh x = log (x+√(1+x^2))) ∧ cosh 0 = 1 ∧ ∀ x, 1 ≤ cosh x :=
  ⟨sinhOrderIso.strictMono,sinhHomeomorph.continuous,sinhEquiv.bijective,
    arsinh_strictMono,continuous_arsinh,sinh_arsinh,fun _ => rfl,cosh_zero,one_le_cosh⟩

-- 221:26-44 claim CoshBranches | Both inverse branches, including their common endpoint and the negative-root logarithm.
theorem p221_l26 (h : 1 ≤ x) : cosh (arcosh x) = x ∧ cosh (-arcosh x) = x ∧
    log (x-√(x^2-1)) = -arcosh x ∧
    (∀ t, t ≤ 0 → -arcosh (cosh t) = t) ∧ ∀ t, 0 ≤ t → arcosh (cosh t) = t := by
  refine ⟨cosh_arcosh h,by rw [cosh_neg,cosh_arcosh h],?_,?_,fun _ => arcosh_cosh⟩
  · have e : x-√(x^2-1) = exp (-arcosh x) := by
      rw [exp_neg,exp_arcosh h,eq_comm,inv_eq_of_mul_eq_one_right]
      nlinarith [Real.sq_sqrt (by nlinarith : 0 ≤ x^2-1)]
    rw [e,log_exp]
  intro t ht
  rw [← cosh_neg,arcosh_cosh (neg_nonneg.mpr ht),neg_neg]

-- 221:45-55 claim HyperbolicRates | Each of the basic pair differentiates to the other.
theorem p221_l45 (x : ℝ) : HasDerivAt sinh (cosh x) x ∧ HasDerivAt cosh (sinh x) x :=
  ⟨hasDerivAt_sinh x,hasDerivAt_cosh x⟩

-- 221:56-222:47 claim AreaRates | Inverse sine on the whole line; opposite inverse cosh branch slopes only above one.
theorem p221_l56 (x : ℝ) : HasDerivAt arsinh (√(1+x^2))⁻¹ x ∧
    (1 < x → HasDerivAt arcosh (√(x^2-1))⁻¹ x ∧
    HasDerivAt (fun y => -arcosh y) (-(√(x^2-1))⁻¹) x) :=
  ⟨hasDerivAt_arsinh x,fun h => ⟨hasDerivAt_arcosh h,(hasDerivAt_arcosh h).neg⟩⟩

-- 222:48-65 definition HyperbolicQuotients | Cotangent off zero; inverse on the two exterior rays.
def p222_l48 (x : ℝ) := cosh x/sinh x

-- 222:56-65 definition AreaCotangent | Use the positive logarithm argument on both exterior components.
def p222_l56 (x : ℝ) := log ((x+1)/(x-1))/2

-- 222:56-65 claim AreaInverses | Inverse formulas by the half-log expression and reciprocal substitution.
theorem p222_l57 (x : ℝ) :
    (|x| < 1 → tanh (log ((1+x)/(1-x))/2) = x) ∧
    (1 < |x| → p222_l48 (p222_l56 x) = x) := by
  have h (y : ℝ) (hy : |y| < 1) : tanh (log ((1+y)/(1-y))/2) = y := by
    have k := abs_lt.mp hy
    rw [← log_sqrt (div_nonneg (by linarith : 0 ≤ 1+y) (by linarith : 0 ≤ 1-y))]
    exact tanh_artanh k
  refine ⟨h x,fun k => ?_⟩
  have hn : x ≠ 0 := by intro e; norm_num [e] at k
  have k' : |x⁻¹| < 1 := by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ k
  have e : (1+x⁻¹)/(1-x⁻¹) = (x+1)/(x-1) := by
    rw [← div_div_div_cancel_right₀ hn (x+1) (x-1)]
    congr 1 <;> field_simp <;> ring
  have v := h _ k'
  rw [e,tanh_eq_sinh_div_cosh] at v
  simpa [p222_l48,p222_l56,inv_div] using congrArg Inv.inv v

-- 222:66-84 claim HyperbolicQuotientRates | Tangent everywhere, cotangent off zero.
theorem p222_l66 (x : ℝ) : HasDerivAt tanh (1/cosh x^2) x ∧
    (x ≠ 0 → HasDerivAt p222_l48 (-(1/sinh x^2)) x) := by
  constructor
  · simp_rw [show tanh = fun x => sinh x/cosh x by ext; rw [tanh_eq_sinh_div_cosh]]
    convert! (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne' using 1
    rw [← sq,← sq,cosh_sq_sub_sinh_sq]
  intro h
  convert! (hasDerivAt_cosh x).div (hasDerivAt_sinh x) (by simpa using h : sinh x ≠ 0) using 1
  rw [← sq,← sq,← neg_sub,cosh_sq_sub_sinh_sq,neg_div]

-- 222:85-100 claim AreaTangentRate | Differentiate the half logarithm directly on the open unit interval.
theorem p222_l85 (h : |x| < 1) :
    HasDerivAt (fun t => log ((1+t)/(1-t))/2) (1/(1-x^2)) x := by
  obtain ⟨a,b⟩ := abs_lt.mp h
  have l : 0 < 1+x := by linarith
  have r : 0 < 1-x := by linarith
  convert! ((((hasDerivAt_id' x).const_add 1).div ((hasDerivAt_id' x).const_sub 1)
    r.ne').log (div_pos l r).ne').div_const 2 using 1
  simp only [Pi.div_apply]
  rw [show 1-x^2 = (1+x)*(1-x) by ring]; field_simp <;> ring

-- 223:4-20 claim AreaCotangentRate | The derivative is negative, not positive, on the exterior rays.
theorem p223_l04 (h : 1 < |x|) : HasDerivAt p222_l56 (-(1/(x^2-1))) x := by
  have l : x+1 ≠ 0 := by rcases lt_abs.mp h with p|p <;> linarith
  have r : x-1 ≠ 0 := by rcases lt_abs.mp h with p|p <;> linarith
  convert! ((((hasDerivAt_id' x).add_const 1).div ((hasDerivAt_id' x).sub_const 1)
    r).log (div_ne_zero l r)).div_const 2 using 1
  simp only [Pi.div_apply]
  rw [show x^2-1 = (x+1)*(x-1) by ring]; field_simp <;> ring

-- 223:21-224:13 table ElementaryDerivativeTable | Table 5.1, rows 1 and 2 (natural exponent); remaining rules indexed to their preceding proofs.
theorem table_5_1 (n : ℕ) (x c : ℝ) :
    HasDerivAt (fun _ : ℝ => c) 0 x ∧ HasDerivAt (fun z => z^n) (n*x^(n-1)) x :=
  ⟨hasDerivAt_const _ _,hasDerivAt_pow _ _⟩

-- 224:10-13 table TabulatedPower | Row 2, arbitrary real exponent on the positive ray.
abbrev table_5_1_2 := @example_5_2_5

-- 224:14-16 table TabulatedExponential | Row 3, positive nonunit base; the derivative formula extends to base one.
abbrev table_5_1_3 := @example_5_1_10_corrected

-- 224:17-20 table TabulatedLogarithm | Row 4, logarithm of the modulus on both rays.
abbrev table_5_1_4 := @example_5_1_12

-- 224:21-22 table TabulatedSine | Row 5.
abbrev table_5_1_5 := @example_5_1_1

-- 224:23-24 table TabulatedCosine | Row 6.
abbrev table_5_1_6 := @example_5_1_2

-- 224:25-29 table TabulatedTangent | Row 7, away from odd multiples of π/2.
abbrev table_5_1_7 := @example_5_2_2

-- 224:30-34 table TabulatedCotangent | Row 8, away from multiples of π.
abbrev table_5_1_8 := @example_5_2_3

-- 224:35-39 table TabulatedArcsine | Row 9, open unit interval.
abbrev table_5_1_9 := @example_5_2_9

-- 224:40-45 table TabulatedArccosine | Row 10, open unit interval.
abbrev table_5_1_10 := @example_5_2_10

-- 224:46-48 table TabulatedArctangent | Row 11.
abbrev table_5_1_11 := @example_5_2_11

-- 224:49-52 table TabulatedArccotangent | Row 12, decreasing branch.
abbrev table_5_1_12 := @example_5_2_12

-- 224:53-54 table TabulatedSinh | Row 13.
abbrev table_5_1_13 (x : ℝ) := (p221_l45 x).1

-- 224:55-56 table TabulatedCosh | Row 14.
abbrev table_5_1_14 (x : ℝ) := (p221_l45 x).2

-- 224:57-59 table TabulatedTanh | Row 15.
abbrev table_5_1_15 (x : ℝ) := (p222_l66 x).1

-- 224:60-64 table TabulatedCoth | Row 16, zero excluded.
abbrev table_5_1_16 (x : ℝ) := (p222_l66 x).2

-- 224:65-70 table TabulatedArsinh | Row 17, whole line.
abbrev table_5_1_17 (x : ℝ) := (p221_l56 x).1

-- 224:71-78 open table table_5_1_18 | The condition |x| > 1 includes negative numbers not attained by either real cosh branch. Use x > 1 as on PDF 221–222.
-- 224:71-78 counterexample NegativeCoshInput | Minus two satisfies the table test but has no real preimage.
theorem table_5_1_18_obstruction : 1 < |(-2:ℝ)| ∧ ¬ ∃ x : ℝ, cosh x = -2 := by
  refine ⟨by norm_num,?_⟩; rintro ⟨x,h⟩; linarith [cosh_pos x]

-- 224:79-84 table TabulatedArtanh | Row 19, open unit interval.
abbrev table_5_1_19 := @p222_l85

-- 224:85-90 open table table_5_1_20 | The table drops the negative sign from the inverse cotangent of hyperbolic type. The calculation on PDF 223 gives the opposite sign.
-- 224:85-90 counterexample AreaCotangentSign | At two uniqueness rules out the tabular value.
theorem table_5_1_20_obstruction : 1 < |(2:ℝ)| ∧ ¬ HasDerivAt p222_l56 (1/3) 2 := by
  refine ⟨by norm_num,fun h => ?_⟩
  have e := h.unique (p223_l04 (by norm_num)); norm_num at e

abbrev HyperbolicPair := @example_5_2_14
abbrev HyperbolicGraphs := @figure_5_7
abbrev CoshBranches := @p221_l26
abbrev HyperbolicRates := @p221_l45
abbrev AreaRates := @p221_l56
abbrev HyperbolicQuotients := @p222_l48
abbrev AreaCotangent := @p222_l56
abbrev AreaInverses := @p222_l57
abbrev HyperbolicQuotientRates := @p222_l66
abbrev AreaTangentRate := @p222_l85
abbrev AreaCotangentRate := @p223_l04
abbrev ElementaryDerivativeTable := @table_5_1
abbrev TabulatedPower := @table_5_1_2
abbrev TabulatedExponential := @table_5_1_3
abbrev TabulatedLogarithm := @table_5_1_4
abbrev TabulatedSine := @table_5_1_5
abbrev TabulatedCosine := @table_5_1_6
abbrev TabulatedTangent := @table_5_1_7
abbrev TabulatedCotangent := @table_5_1_8
abbrev TabulatedArcsine := @table_5_1_9
abbrev TabulatedArccosine := @table_5_1_10
abbrev TabulatedArctangent := @table_5_1_11
abbrev TabulatedArccotangent := @table_5_1_12
abbrev TabulatedSinh := @table_5_1_13
abbrev TabulatedCosh := @table_5_1_14
abbrev TabulatedTanh := @table_5_1_15
abbrev TabulatedCoth := @table_5_1_16
abbrev TabulatedArsinh := @table_5_1_17
abbrev TabulatedArtanh := @table_5_1_19
abbrev NegativeCoshInput := @table_5_1_18_obstruction
abbrev AreaCotangentSign := @table_5_1_20_obstruction

end
end Zorich.MathematicalAnalysis1.Chapter05
