import Zorich.MathematicalAnalysis1.Chapter05.NaturalProblems
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Set Filter Topology Real MeasureTheory
variable {S T : Set ℝ} {F G f g : ℝ → ℝ} {x y a b : ℝ}

-- 327:13-15 definition PrimitiveOn | Use the domain-relative derivative, in particular at included endpoints.
def definition_5_7_1 (S : Set ℝ) (F f : ℝ → ℝ) :=
  ∀ x ∈ S, HasDerivWithinAt F (f x) S x

-- 327:16-21 example ArctanPrimitive | The basic rational primitive on the entire real line.
theorem example_5_7_1 : definition_5_7_1 univ arctan (fun x => 1/(1+x^2)) :=
  fun x _ => (example_5_2_11 x).hasDerivWithinAt

-- 327:22-35 example ReciprocalArccotPrimitive | Valid separately on the two half-lines.
theorem example_5_7_2 (h : x ≠ 0) :
    HasDerivAt (fun y : ℝ => Chapter04.arccot (1/y)) (1/(1+x^2)) x := by
  convert! (example_5_2_12 (1/x)).comp x ((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) h) using 1
  field_simp <;> ring

-- 327:36-46 claim ContinuousPrimitive | Interval FTC with an arbitrary base point, including one-sided derivatives at included endpoints.
theorem p327_l36 (hs : OrdConnected S) (ha : a ∈ S) (hf : ContinuousOn f S) :
    definition_5_7_1 S (fun x => ∫ u in a..x, f u) f := by
  intro x hx
  letI : TendstoIxxClass Ioc (principal S) (principal S) :=
    tendstoIxxClass_principal.2 fun _ hx _ hy => Ioc_subset_Icc_self.trans (hs.out hx hy)
  letI := hs.measurableSet.nhdsWithin_isMeasurablyGenerated x
  letI : intervalIntegral.FTCFilter x (𝓝[S] x) (𝓝[S] x) :=
    { pure_le := pure_le_nhdsWithin hx, le_nhds := inf_le_left }
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hf.mono (hs.uIcc_subset ha hx)).intervalIntegrable)
    (hf.stronglyMeasurableAtFilter_nhdsWithin hs.measurableSet x) (hf x hx)

-- 327:47-48 proposition PrimitiveDifference | On any connected interval compare the two functions on the closed segment joining the evaluation points.
theorem proposition_5_7_1 (hs : OrdConnected S) (hF : definition_5_7_1 S F f)
    (hG : definition_5_7_1 S G f) (hx : x ∈ S) (hy : y ∈ S) : F x-G x = F y-G y := by
  have u := hs.uIcc_subset hx hy
  refine p237_l20 (a := min x y) (b := max x y)
    (fun z hz => ((hF z (u hz)).mono u).continuousWithinAt)
    (fun z hz => ((hG z (u hz)).mono u).continuousWithinAt) ?_
    x left_mem_uIcc y right_mem_uIcc
  intro z hz
  have k := mem_of_superset (Icc_mem_nhds hz.1 hz.2) u
  exact ⟨f z,(hF z (mem_of_mem_nhds k)).hasDerivAt k,(hG z (mem_of_mem_nhds k)).hasDerivAt k⟩

-- 327:49-328:6 counterexample TwoPrimitiveConstants | The same integrand gives different constants across the missing origin.
theorem p327_l49 (x : ℝ) (h : x ≠ 0) :
    arctan x-Chapter04.arccot (1/x) = if 0 < x then 0 else -π := by
  unfold Chapter04.arccot
  rw [one_div]
  split_ifs with k
  · rw [arctan_inv_of_pos k]; ring
  rw [arctan_inv_of_neg (lt_of_le_of_ne (not_lt.mp k) h)]; ring

-- 328:7-19 definition IndefiniteIntegral | Family of primitives, not a distinguished choice of additive constant.
def p328_l07 (S : Set ℝ) (f : ℝ → ℝ) := {F | definition_5_7_1 S F f}

-- 328:20-42 claim IntegralConstants | (5.167–169) Reciprocal operations modulo one arbitrary constant per connected interval.
theorem p328_l20 (hs : OrdConnected S) (ha : a ∈ S) (h : definition_5_7_1 S F f) :
    G ∈ p328_l07 S f ↔ ∃ C : ℝ, EqOn G (fun x => F x+C) S := by
  constructor
  · intro k
    refine ⟨G a-F a,fun t ht => ?_⟩
    change G t = F t+(G a-F a)
    linarith [proposition_5_7_1 hs k h ht ha]
  rintro ⟨C,e⟩ t ht
  exact ((h t ht).add_const C).congr_of_mem e ht

-- 328:43-329:11 claim PositionFromVelocity | Known velocity plus one position determines the trajectory, not just displacement.
theorem p328_l43 (hs : OrdConnected S) (h : definition_5_7_1 S F f) (k : definition_5_7_1 S G f)
    (ha : a ∈ S) (hx : x ∈ S) : G x = G a+(F x-F a) := by
  linarith [proposition_5_7_1 hs h k ha hx]

-- 329:13-26 claim IntegralLinearity | (5.170) Linear combinations, including zero coefficients.
theorem p329_l13 (h : definition_5_7_1 S F f) (k : definition_5_7_1 S G g) (a b : ℝ) :
    definition_5_7_1 S (fun x => a*F x+b*G x) (fun x => a*f x+b*g x) :=
  fun t ht => ((h t ht).const_mul a).add ((k t ht).const_mul b)

-- 329:27-34 claim IntegratedProduct | (5.171) Product rule on the same domain.
theorem p329_l27 (h : definition_5_7_1 S F f) (k : definition_5_7_1 S G g) :
    definition_5_7_1 S (fun x => F x*G x) (fun x => f x*G x+F x*g x) :=
  fun t ht => (h t ht).mul (k t ht)

-- 329:35-46 claim IntegralSubstitution | (5.172) A smooth map into the primitive domain; no injectivity required.
theorem p329_l35 (h : definition_5_7_1 S F f) (k : definition_5_7_1 T G g) (m : MapsTo G T S) :
    definition_5_7_1 T (F ∘ G) (fun t => f (G t)*g t) :=
  fun t ht => (h _ (m ht)).comp t (k t ht) m

-- 330:5-9 claim PrimitivePower | Real powers on the positive half-line, α≠−1.
theorem p330_l05 (h : 0 < x) (p : a ≠ -1) :
    HasDerivAt (fun t : ℝ => t^(a+1)/(a+1)) (x^a) x := by
  have k : a+1 ≠ 0 := by intro e; apply p; linarith
  convert! (example_5_2_5 (a+1) h).div_const (a+1) using 1
  rw [add_sub_cancel_right]; field_simp

-- 330:10-11 claim PrimitiveReciprocal | Either sign, zero excluded.
abbrev p330_l10 := @example_5_1_11

-- 330:12-16 claim PrimitiveExponentialBase | Positive nonunit base.
theorem p330_l12 (ha : 0 < a) (p : a ≠ 1) (x : ℝ) :
    HasDerivAt (fun t : ℝ => a^t/log a) (a^x) x := by
  simpa [log_ne_zero_of_pos_of_ne_one ha p] using (example_5_1_10_corrected x ha).div_const (log a)

-- 330:17-18 claim PrimitiveExp | Natural exponential.
abbrev p330_l17 := @Real.hasDerivAt_exp

-- 330:19-20 claim PrimitiveSin | Negative cosine.
theorem p330_l19 (x : ℝ) : HasDerivAt (fun t => -cos t) (sin x) x := by simpa [Pi.neg_def] using (hasDerivAt_cos x).neg

-- 330:21-22 claim PrimitiveCos | Sine.
abbrev p330_l21 := @Real.hasDerivAt_sin

-- 330:23-25 claim PrimitiveSecSquared | Tangent away from cosine zeros.
abbrev p330_l23 := @example_5_2_2

-- 330:26-29 claim PrimitiveCscSquared | Negative cotangent away from sine zeros.
theorem p330_l26 (hx : sin x ≠ 0) :
    HasDerivAt (fun t => -Chapter04.cotangent t) (1/sin x^2) x := by simpa [Pi.neg_def] using (example_5_2_3 hx).neg

-- 330:30-35 claim PrimitiveCircle | Two primitives in the open unit interval.
theorem p330_l30 (hx : |x| < 1) : HasDerivAt arcsin (1/√(1-x^2)) x ∧
    HasDerivAt (fun t => -arccos t) (1/√(1-x^2)) x :=
  ⟨example_5_2_9 hx,by simpa [Pi.neg_def] using (example_5_2_10 hx).neg⟩

-- 330:36-40 claim PrimitiveQuadratic | Two primitives of the positive reciprocal quadratic.
theorem p330_l36 (x : ℝ) : HasDerivAt arctan (1/(1+x^2)) x ∧
    HasDerivAt (fun t => -Chapter04.arccot t) (1/(1+x^2)) x :=
  ⟨example_5_2_11 x,by simpa [Pi.neg_def] using (example_5_2_12 x).neg⟩

-- 330:41-42 claim PrimitiveSinh | Hyperbolic cosine.
abbrev p330_l41 := @Real.hasDerivAt_cosh

-- 330:43-44 claim PrimitiveCosh | Hyperbolic sine.
abbrev p330_l43 := @Real.hasDerivAt_sinh

-- 330:45-48 claim PrimitiveSechSquared | Hyperbolic tangent.
theorem p330_l45 (x : ℝ) : HasDerivAt tanh (1/cosh x^2) x := (p222_l66 x).1

-- 330:49-52 claim PrimitiveCschSquared | Negative hyperbolic cotangent off zero.
theorem p330_l49 (hx : x ≠ 0) : HasDerivAt (fun t => -p222_l48 t) (1/sinh x^2) x := by
  simpa [Pi.neg_def] using ((p222_l66 x).2 hx).neg

-- 330:53-61 claim PrimitiveSignedRadical | Both ±1 choices and both components for the negative choice.
theorem p330_l53 (hx : 0 < x^2+a) (ha : a ≠ 0) :
    HasDerivAt (fun t => log |t+√(t^2+a)|) (1/√(x^2+a)) x := by
  have p : x+√(x^2+a) ≠ 0 := by
    intro k
    have u := sq_sqrt hx.le
    rw [show √(x^2+a) = -x by linarith] at u
    apply ha; linarith
  have u := sqrt_pos.mpr hx
  convert! example_5_2_6 ((hasDerivAt_id' x).add (((hasDerivAt_pow 2 x).add_const a).sqrt hx.ne')) p using 1
  norm_num; field_simp <;> ring

-- 330:62-69 claim PrimitiveDifferenceSquares | Half-log ratio on every interval avoiding ±1.
theorem p330_l62 (l : x ≠ -1) (r : x ≠ 1) :
    HasDerivAt (fun t : ℝ => log |(1+t)/(1-t)|/2) (1/(1-x^2)) x := by
  have p : 1+x ≠ 0 := by intro e; apply l; linarith
  have q : 1-x ≠ 0 := by intro e; apply r; linarith
  have d := hasDerivAt_id' x
  convert! (example_5_2_6 ((d.const_add 1).div (d.const_sub 1) q) (div_ne_zero p q)).div_const 2 using 1
  simp only [Pi.div_apply]
  rw [show 1-x^2 = (1-x)*(1+x) by ring]; field_simp <;> ring

-- 330:70-331:9 claim ComponentConstant | A single free constant describes the family on each connected interval, not necessarily on its union with another interval.
abbrev p330_l70 := @p328_l20

-- 331:10-13 claim LinearPrimitiveMethod | Apply linearity to the chosen representatives before adding the constant.
abbrev p331_l10 := @p329_l13

-- 331:14-28 example PolynomialPrimitive | Coefficients divided by the new positive exponent.
theorem example_5_7_3 (c : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => ∑ i ∈ Finset.range (n+1), c i*y^(i+1)/(i+1:ℝ))
      (∑ i ∈ Finset.range (n+1), c i*x^i) x := by
  apply HasDerivAt.fun_sum
  intro i _
  convert! ((hasDerivAt_pow (i+1) x).const_mul (c i)).div_const (i+1:ℝ) using 1
  push_cast; field_simp <;> ring

-- 331:29-51 example MixedPowerPrimitive | Positive branch; use x√x for x^(3/2).
theorem example_5_7_4 (hx : 0 < x) :
    HasDerivAt (fun t => t^3/3+4/3*(t*√t)+log |t|) ((x+1/√x)^2) x := by
  have k := sqrt_pos.mpr hx
  convert! (((hasDerivAt_pow 3 x).div_const 3).add (((hasDerivAt_id' x).mul
    (hasDerivAt_sqrt hx.ne')).const_mul (4/3))).add (example_5_1_11 x hx.ne') using 1
  norm_num; field_simp; linear_combination -(6 + 8*x*√x)*(sq_sqrt hx.le)

-- 331:52-69 example CosineSquarePrimitive | Half-angle reduction.
theorem example_5_7_5 (x : ℝ) :
    HasDerivAt (fun t => t/2+sin t/2) (cos (x/2)^2) x := by
  convert! ((hasDerivAt_id' x).div_const 2).add ((hasDerivAt_sin x).div_const 2) using 1
  linarith [show cos x = 2*cos (x/2)^2-1 by simpa [show 2*(x/2) = x by ring] using cos_two_mul (x/2)]

-- 331:70-332:14 claim IntegralByParts | (5.171′) Transfer the differential between factors.
theorem p331_l70 (h : definition_5_7_1 S F f) (k : definition_5_7_1 S G g)
    {A : ℝ → ℝ} (p : definition_5_7_1 S A (fun t => G t*f t)) :
    definition_5_7_1 S (fun t => F t*G t-A t) (fun t => F t*g t) := by
  intro t ht; convert! (p329_l27 h k t ht).sub (p t ht) using 1; ring

-- 332:15-25 example LogPrimitive | Positive inputs.
theorem example_5_7_6 (h : 0 < x) : HasDerivAt (fun t => t*log t-t) (log x) x := by
  simpa [Pi.mul_def,Pi.sub_def,h.ne'] using ((hasDerivAt_id' x).mul (hasDerivAt_log h.ne')).sub (hasDerivAt_id' x)

-- 332:26-49 example QuadraticExponential | Two successive integrations by parts.
theorem example_5_7_7 (x : ℝ) :
    HasDerivAt (fun t => (t^2-2*t+2)*exp t) (x^2*exp x) x := by
  convert! (((hasDerivAt_pow 2 x).sub ((hasDerivAt_id' x).const_mul 2)).add_const 2).mul
    (hasDerivAt_exp x) using 1; norm_num; ring

-- 332:50-70 claim ReturnSubstitution | Back-substitution is composition with the original change of variable.
abbrev p332_l50 := @p329_l35

-- 332:71-87 example LogQuadraticPrimitive | Substitution by 1+t².
theorem example_5_7_8 (x : ℝ) : HasDerivAt (fun t => log (1+t^2)/2) (x/(1+x^2)) x := by
  convert! (((hasDerivAt_pow 2 x).const_add 1).log (by positivity)).div_const 2 using 1
  norm_num; ring

-- 333:4-36 example CosecantPrimitive | Half-angle logarithm on every interval avoiding the zeros of sine.
theorem example_5_7_9 (h : sin x ≠ 0) :
    HasDerivAt (fun t => log |tan (t/2)|) (1/sin x) x := by
  have e : sin x = 2*sin (x/2)*cos (x/2) := by simpa [show 2*(x/2) = x by ring] using sin_two_mul (x/2)
  have p : sin (x/2) ≠ 0 := by intro k; apply h; rw [e,k]; ring
  have q : cos (x/2) ≠ 0 := by intro k; apply h; rw [e,k]; ring
  convert! example_5_2_6 ((example_5_2_2 q).comp x ((hasDerivAt_id' x).div_const 2))
    (by rw [Function.comp_apply,tan_eq_sin_div_cos]; exact div_ne_zero p q) using 1
  rw [Function.comp_apply,tan_eq_sin_div_cos,e]; field_simp <;> ring

-- 333:37-72 example MixedFrequencies | Resolve the product into difference and sum frequencies.
theorem example_5_7_10 (x : ℝ) :
    HasDerivAt (fun t => cos t/2-cos (5*t)/10) (sin (2*x)*cos (3*x)) x := by
  convert! ((hasDerivAt_cos x).div_const 2).sub
    ((((hasDerivAt_id' x).const_mul 5).cos).div_const 10) using 1
  have l := sin_add (2*x) (3*x)
  have r := sin_sub (2*x) (3*x)
  rw [show 2*x+3*x = 5*x by ring] at l
  rw [show 2*x-3*x = -x by ring,sin_neg] at r
  linarith

-- 333:73-93 example ArcsinePrimitive | In the interior, integration by parts cancels the radical derivative.
theorem example_5_7_11 (h : |x| < 1) :
    HasDerivAt (fun t => t*arcsin t+√(1-t^2)) (arcsin x) x := by
  have k : 0 < 1-x^2 := by nlinarith [(abs_lt.mp h).1,(abs_lt.mp h).2]
  convert! ((hasDerivAt_id' x).mul (example_5_2_9 h)).add
    (((hasDerivAt_pow 2 x).const_sub 1).sqrt k.ne') using 1
  norm_num; ring

-- 333:94-334:55 example OscillatoryExponential | Final cosine and sine primitives for (a,b)≠(0,0), even when the intermediate division by a fails.
theorem example_5_7_12 (x a b : ℝ) (h : a^2+b^2 ≠ 0) :
    HasDerivAt (fun t => (a*cos (b*t)+b*sin (b*t))*exp (a*t)/(a^2+b^2)) (exp (a*x)*cos (b*x)) x ∧
    HasDerivAt (fun t => (a*sin (b*t)-b*cos (b*t))*exp (a*t)/(a^2+b^2)) (exp (a*x)*sin (b*x)) x := by
  have d := (hasDerivAt_id' x).const_mul b
  have e := ((hasDerivAt_id' x).const_mul a).exp
  constructor
  · convert! (((d.cos.const_mul a).add (d.sin.const_mul b)).mul e).div_const (a^2+b^2) using 1
    simp only [Pi.add_apply]; field_simp <;> ring
  convert! (((d.sin.const_mul a).sub (d.cos.const_mul b)).mul e).div_const (a^2+b^2) using 1
  simp only [Pi.sub_apply]; field_simp <;> ring

-- 334:19-48 open claim p334_l19 | Intermediate recurrence drops exp(ax) and the complex expression uses sin x for sin(bx); only the final paired formulas are generally valid.
-- 334:56-335:23 open claim p334_l56 | Non-elementarity of the primitives of sinc, cos x/x and 1/log x needs an elementary-function class and obstruction beyond existence of a primitive.
-- 335:4-23 definition SpecialPrimitiveNormalizations | Si vanishes at zero, Ci at infinity, li on the zero side of the pole at one.
def p335_l04 (Si Ci li : ℝ → ℝ) :=
  definition_5_7_1 (Ioi 0) Si (fun x => sin x/x) ∧ Tendsto Si (𝓝[>] 0) (𝓝 0) ∧
  definition_5_7_1 (Ioi 0) Ci (fun x => cos x/x) ∧ Tendsto Ci atTop (𝓝 0) ∧
  definition_5_7_1 (Ioo 0 1) li (fun x => 1/log x) ∧ Tendsto li (𝓝[>] 0) (𝓝 0)

abbrev PrimitiveOn := @definition_5_7_1
abbrev ArctanPrimitive := @example_5_7_1
abbrev ReciprocalArccotPrimitive := @example_5_7_2
abbrev ContinuousPrimitive := @p327_l36
abbrev PrimitiveDifference := @proposition_5_7_1
abbrev TwoPrimitiveConstants := @p327_l49
abbrev IndefiniteIntegral := @p328_l07
abbrev IntegralConstants := @p328_l20
abbrev PositionFromVelocity := @p328_l43
abbrev IntegralLinearity := @p329_l13
abbrev IntegratedProduct := @p329_l27
abbrev IntegralSubstitution := @p329_l35
abbrev PrimitivePower := @p330_l05
abbrev PrimitiveReciprocal := @p330_l10
abbrev ComponentConstant := @p330_l70
abbrev LinearPrimitiveMethod := @p331_l10
abbrev ReturnSubstitution := @p332_l50
abbrev PrimitiveExponentialBase := @p330_l12
abbrev PrimitiveExp := @p330_l17
abbrev PrimitiveSin := @p330_l19
abbrev PrimitiveCos := @p330_l21
abbrev PrimitiveSecSquared := @p330_l23
abbrev PrimitiveCscSquared := @p330_l26
abbrev PrimitiveCircle := @p330_l30
abbrev PrimitiveQuadratic := @p330_l36
abbrev PrimitiveSinh := @p330_l41
abbrev PrimitiveCosh := @p330_l43
abbrev PrimitiveSechSquared := @p330_l45
abbrev PrimitiveCschSquared := @p330_l49
abbrev PrimitiveSignedRadical := @p330_l53
abbrev PrimitiveDifferenceSquares := @p330_l62
abbrev PolynomialPrimitive := @example_5_7_3
abbrev MixedPowerPrimitive := @example_5_7_4
abbrev CosineSquarePrimitive := @example_5_7_5
abbrev IntegralByParts := @p331_l70
abbrev LogPrimitive := @example_5_7_6
abbrev QuadraticExponential := @example_5_7_7
abbrev LogQuadraticPrimitive := @example_5_7_8
abbrev CosecantPrimitive := @example_5_7_9
abbrev MixedFrequencies := @example_5_7_10
abbrev ArcsinePrimitive := @example_5_7_11
abbrev OscillatoryExponential := @example_5_7_12
abbrev SpecialPrimitiveNormalizations := @p335_l04

end
end Zorich.MathematicalAnalysis1.Chapter05
