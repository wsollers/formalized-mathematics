import Zorich.MathematicalAnalysis1.Chapter05.Analytic
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Complex Set Filter Topology FormalMultilinearSeries
open scoped Real ENNReal ComplexConjugate

-- 306:50-52 exercise PolygonBound | A broken line is at least as long as the chord, for two or finitely many edges.
theorem exercise_5_5_1_a (z w : ℂ) (n : ℕ) (u : Fin n → ℂ) :
    ‖z+w‖ ≤ ‖z‖+‖w‖ ∧ ‖∑ i, u i‖ ≤ ∑ i, ‖u i‖ :=
  ⟨norm_add_le _ _,norm_sum_le _ _⟩

-- 306:53-54 exercise FocalLocus | Closed focal ellipse centered at zero with major semiaxis 3/2 and focal half-distance one.
theorem exercise_5_5_1_b (z : ℂ) :
    ‖z-1‖+‖z+1‖ ≤ 3 ↔ dist z 1+dist z (-1) ≤ 2*(3/2) := by
  norm_num [dist_eq_norm,sub_neg_eq_add]

-- 306:56-57 exercise PlaneReflection | Conjugation fixes the horizontal coordinate and negates the vertical.
theorem exercise_5_5_1_d (z : ℂ) : (conj z).re = z.re ∧ (conj z).im = -z.im := by simp

def geometricPrefix (q : ℂ) (n : ℕ) := if q = 1 then (n+1 : ℂ) else (q^(n+1)-1)/(q-1)

-- 306:58-59 exercise FiniteGeometric | Include q=1.
theorem exercise_5_5_2_a (q : ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), q^k = geometricPrefix q n := by
  unfold geometricPrefix
  split_ifs with h
  · simp [h]
  exact geom_sum_eq h _

-- 306:55-55 exercise SumOfRootPowers | Powers of a nontrivial nth root sum to zero. The exceptional first-root list sums to one.
theorem exercise_5_5_1_c {n : ℕ} {z : ℂ} (h : z^n = 1) (ne : z ≠ 1) :
    (∑ k ∈ Finset.range n, z^k) = 0 ∧ (∑ k ∈ Finset.range 1, (1:ℂ)^k) = 1 := by
  simp [geom_sum_eq ne,h]

-- 306:60-60 exercise InfiniteGeometric | Geometric series, |q|<1.
theorem exercise_5_5_2_b (q : ℂ) (h : ‖q‖ < 1) :
    HasSum (fun k : ℕ => q^k) (1-q)⁻¹ := hasSum_geometric_of_norm_lt_one h

def phasor (r t : ℝ) := r*exp (t*I)

lemma phasorPow (r t : ℝ) (k : ℕ) :
    phasor r t^k = r^k*exp (↑(k*t)*I) := by
  unfold phasor; push_cast; rw [mul_pow,mul_assoc (k:ℂ),exp_nat_mul]

-- 306:61-61 exercise RotatingPrefix | Finite sum of unit phasors, including resonances.
theorem exercise_5_5_2_c (t : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), exp (↑(k*t)*I) = geometricPrefix (exp (t*I)) n := by
  rw [← exercise_5_5_2_a]; apply Finset.sum_congr rfl; intro k _
  push_cast; rw [mul_assoc,exp_nat_mul]

-- 307:4-4 exercise DampedPrefix | Finite weighted phasor sum.
theorem exercise_5_5_2_d (r t : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), (r:ℂ)^k*exp (↑(k*t)*I) = geometricPrefix (phasor r t) n := by
  rw [← exercise_5_5_2_a]; simp_rw [phasorPow]

-- 307:5-5 exercise DampedSeries | Complex geometric series for real |r|<1.
theorem exercise_5_5_2_e (r t : ℝ) (h : |r| < 1) :
    HasSum (fun k : ℕ => (r:ℂ)^k*exp (↑(k*t)*I)) (1-phasor r t)⁻¹ := by
  simp_rw [← phasorPow]; exact exercise_5_5_2_b _ (by simpa [phasor,norm_mul,norm_exp] using h)

-- 307:6-6 exercise CosinePrefix | Real part of the closed geometric expression.
theorem exercise_5_5_2_f (r t : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), r^k*Real.cos (k*t) = (geometricPrefix (phasor r t) n).re := by
  simpa [re_sum,mul_re,exp_re,← ofReal_pow] using congrArg re (exercise_5_5_2_d r t n)

-- 307:7-7 exercise CosineSeriesSum | Real part of the limiting expression.
theorem exercise_5_5_2_g (r t : ℝ) (h : |r| < 1) :
    HasSum (fun k : ℕ => r^k*Real.cos (k*t)) ((1-phasor r t)⁻¹).re := by
  simpa [mul_re,exp_re,← ofReal_pow] using Complex.hasSum_re (exercise_5_5_2_e r t h)

-- 307:8-8 exercise SinePrefix | The displayed extra leading one is not the k=0 sine.
theorem exercise_5_5_2_h (r t : ℝ) (n : ℕ) :
    1+∑ k ∈ Finset.range (n+1), r^k*Real.sin (k*t) = 1+(geometricPrefix (phasor r t) n).im := by
  congr 1
  simpa [im_sum,mul_im,exp_im,← ofReal_pow] using congrArg im (exercise_5_5_2_d r t n)

-- 307:9-9 exercise SineInfinite | Preserve leading one in the limit.
theorem exercise_5_5_2_i (r t : ℝ) (h : |r| < 1) :
    Tendsto (fun n => 1+∑ k ∈ Finset.range n, r^k*Real.sin (k*t)) atTop
      (𝓝 (1+((1-phasor r t)⁻¹).im)) := by
  simpa [mul_im,exp_im,← ofReal_pow] using (Complex.hasSum_im (exercise_5_5_2_e r t h)).tendsto_sum_nat.const_add 1

-- 307:10-12 exercise EulerLimit | Limit, modulus, and principal argument of the complex Euler sequence.
theorem exercise_5_5_3 (z : ℂ) :
    Tendsto (fun n : ℕ => (1+z/n)^n) atTop (𝓝 (exp z)) ∧
    ‖exp z‖ = Real.exp z.re ∧ arg (exp z) = toIocMod Real.two_pi_pos (-π) z.im :=
  ⟨tendsto_one_add_div_pow_exp z,norm_exp z,arg_exp z⟩

-- 307:13-15 exercise LogarithmFiber | Every logarithm is a principal value plus a full imaginary period.
theorem exercise_5_5_4_a (w z : ℂ) (h : z ≠ 0) :
    exp w = z ↔ ∃ k : ℤ, w = Real.log ‖z‖ + z.arg*I + k*(2*π*I) := by
  have e : exp w = z ↔ exp w = exp (log z) := by rw [exp_log h]
  rw [e,exp_eq_exp_iff_exists_int]; rfl

-- 307:16-16 exercise UnitLogarithms | All logarithms of one and i.
theorem exercise_5_5_4_b (w : ℂ) :
    (exp w = 1 ↔ ∃ k : ℤ, w = k*(2*π*I)) ∧
    (exp w = I ↔ ∃ k : ℤ, w = π/2*I+k*(2*π*I)) :=
  ⟨exp_eq_one_iff,by simpa only [exp_pi_div_two_mul_I] using
    (exp_eq_exp_iff_exists_int (x := w) (y := π/2*I))⟩

-- 307:17-17 exercise ManyValuedPowers | Parametrize 1^π and i^i by the logarithm branch index.
theorem exercise_5_5_4_c (k : ℤ) :
    exp (π*(k*(2*π*I))) = exp ((2*k*π^2)*I) ∧
    exp (I*(π/2*I+k*(2*π*I))) = exp (-(π/2+2*k*π)) := by
  constructor
  · congr 1; ring
  congr 1
  linear_combination (π/2+2*k*π)*I_sq

-- 307:18-20 exercise InverseSineBranches | Reduce to square roots of 1−w² and logarithms of iw plus the chosen square root.
theorem exercise_5_5_4_d (w z : ℂ) :
    sin z = w ↔ ∃ s : ℂ, s^2 = 1-w^2 ∧ exp (z*I) = I*w+s := by
  rw [(p293_l44 z).2,neg_mul,exp_neg,div_eq_iff (by simp)]
  have ne := exp_ne_zero (z*I)
  constructor
  · intro h; refine ⟨exp (z*I)-I*w,?_,by ring⟩
    field_simp at h
    linear_combination h + w^2*I_sq
  rintro ⟨s,k,h⟩
  field_simp
  rw [h]
  linear_combination k - w^2*I_sq

-- 307:21-21 exercise LargeComplexSine | A purely imaginary witness has sine of norm two.
theorem exercise_5_5_4_e : ∃ z : ℂ, ‖sin z‖ = 2 := by
  refine ⟨Real.arsinh 2*I,?_⟩
  rw [sin_mul_I,← ofReal_sinh,Real.sinh_arsinh]; norm_num

-- 307:22-25 exercise RationalPoles | The denominator vanishes at exactly ±i and the function is continuous elsewhere.
theorem exercise_5_5_5_a (z : ℂ) :
    (1+z^2 = 0 ↔ z = I ∨ z = -I) ∧ (1+z^2 ≠ 0 → ContinuousAt (fun w : ℂ => 1/(1+w^2)) z) := by
  rw [← example_5_5_14 I z,I_sq]
  exact ⟨by constructor <;> intro h <;> linear_combination h,fun h => by fun_prop⟩

-- 307:26-29 exercise RationalSeriesRadius | Even geometric series: modulus strictly below one is necessary and sufficient.
theorem exercise_5_5_5_b (z : ℂ) :
    (‖z‖ < 1 → HasSum (fun n : ℕ => (-z^2)^n) (1/(1+z^2))) ∧
    (1 ≤ ‖z‖ → ¬ p288_l39 (fun n => (-z^2)^n)) := by
  have h := example_5_5_4 (-z^2)
  rw [norm_neg,norm_pow,sub_neg_eq_add] at h
  exact ⟨fun k => by simpa [one_div] using (h.1 (by nlinarith [norm_nonneg z])).2,
    fun k => h.2 (by nlinarith)⟩

-- 307:30-37 exercise ScaledRationalSeries | Scaled poles at λz=±i; radius 1/|λ| or infinite for λ=0. Real denominators stay positive.
theorem exercise_5_5_5_c (a : ℝ) (z : ℂ) :
    (1+(a:ℂ)^2*z^2 = 0 ↔ a*z = I ∨ a*z = -I) ∧
    (|a| * ‖z‖ < 1 → HasSum (fun n : ℕ => (-(a:ℂ)^2*z^2)^n) (1/(1+(a:ℂ)^2*z^2))) ∧
    (1 ≤ |a| * ‖z‖ → ¬ p288_l39 (fun n => (-(a:ℂ)^2*z^2)^n)) ∧
    (∀ x : ℝ, 0 < 1+a^2*x^2) := by
  have k := exercise_5_5_5_b (a*z)
  rw [mul_pow,norm_mul,norm_real,Real.norm_eq_abs,← neg_mul] at k
  exact ⟨by simpa [mul_pow] using (exercise_5_5_5_a (a*z)).1,k.1,k.2,fun x => by positivity⟩

def flatComplex (z : ℂ) := if z = 0 then 0 else exp (-1/z^2)

-- 307:38-45 exercise ImaginaryBlowup | Along every punctured imaginary approach the norm is at least one, excluding continuity.
theorem exercise_5_5_6_a : ¬ ContinuousAt flatComplex 0 := by
  intro h
  have t : Tendsto (fun x : ℝ => (x:ℂ)*I) (𝓝[≠] 0) (𝓝 0) := by
    simpa [Pi.mul_def] using ((continuous_ofReal.mul (continuous_const (y := I))).continuousWithinAt
      (s := ({0} : Set ℝ)ᶜ) (x := 0)).tendsto
  have u := (h.tendsto.comp t).norm
  simp only [flatComplex,if_true,norm_zero,Function.comp_def] at u
  have l : (1:ℝ) ≤ 0 := ge_of_tendsto u (by
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
    rw [if_neg (by simp [hx]),norm_exp,mul_pow,I_sq,mul_neg_one,neg_div_neg_eq]
    rw [← ofReal_pow,← ofReal_one,← ofReal_div,ofReal_re]
    exact Real.one_le_exp_iff.mpr (by positivity))
  norm_num at l

-- 307:46-46 exercise RealFlatRestriction | Restriction to the real line agrees with the continuous real flat germ.
theorem exercise_5_5_6_b : Continuous (fun x : ℝ => flatComplex x) := by
  have e : (fun x : ℝ => flatComplex x) = fun x : ℝ => (expNegInvGlue (x^2) : ℂ) := by
    ext1 x
    by_cases h : x = 0
    · simp [h,flatComplex,expNegInvGlue]
    simp [flatComplex,h,expNegInvGlue,not_le.mpr (sq_pos_of_ne_zero h),ofReal_exp,div_eq_mul_inv]
  rw [e]; exact continuous_ofReal.comp ((expNegInvGlue.contDiff (n := 1)).continuous.comp (continuous_id.pow 2))

-- 307:47-47 exercise NoComplexTaylor | The first complex derivative already fails.
theorem exercise_5_5_6_c : ¬ DifferentiableAt ℂ flatComplex 0 :=
  fun h => exercise_5_5_6_a h.continuousAt

-- 307:48-49 exercise NonisolatedTaylor | Analyticity implies convergence on a neighborhood, hence not just at the center.
theorem exercise_5_5_6_d {z : ℂ} {f : ℂ → ℂ} (h : AnalyticAt ℂ f z) :
    ∃ w ≠ z, HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • (w-z)^n • iteratedDeriv n f z) (f w) := by
  have k : ∀ᶠ w in 𝓝[≠] z, w ≠ z := self_mem_nhdsWithin
  exact (k.and ((corollary_5_5_1_a h).2.filter_mono nhdsWithin_le_nhds)).exists

-- 307:50-53 exercise FactorialRadius | The factorial series has radius zero by its successive ratios.
theorem exercise_5_5_6_e (z w : ℂ) :
    p288_l39 (p289_l47 (fun n => (n.factorial:ℂ)) w z) ↔ z = w := by
  apply p290_l48
  apply ofScalars_radius_eq_zero_of_tendsto
  have h : (fun n : ℕ => ‖((n+1).factorial:ℂ)‖/‖(n.factorial:ℂ)‖) = fun n : ℕ => (n:ℝ)+1 := by
    ext n; simp [Nat.factorial_succ,Nat.factorial_ne_zero]
    rw [← Nat.cast_one (R := ℂ), ← Nat.cast_add, Complex.norm_natCast]; norm_num
  rw [h]; exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop

-- 307:54-60 definition RecenteredCoefficients | Binomial coefficient of the nth power after translation.
def exercise_5_5_7_a (A : ℕ → ℂ) (a z : ℂ) (n : ℕ) :=
  ∑' k : ℕ, A (k+n)*↑((k+n).choose n)*(z-a)^k

-- 307:61-65 exercise RecenteredRadius | Abstract translated expansion has radius at least R minus center displacement.
abbrev exercise_5_5_7_b := @FormalMultilinearSeries.changeOrigin_radius

-- 308:5-11 exercise RecenteredSum | In the remaining disk the abstract recentered series still represents the original function.
abbrev exercise_5_5_7_c := @HasFPowerSeriesOnBall.changeOrigin

private lemma orderedOnDisk {A : ℕ → ℂ} {a : ℂ} {f : ℂ → ℂ} {R : ℝ≥0∞}
    (positive : 0 < R) (ordered : ∀ w : ℂ, (‖w-a‖₊ : ℝ≥0∞) < R →
      Tendsto (fun N => ∑ n ∈ Finset.range N, p289_l47 A a w n) atTop (𝓝 (f w))) :
    HasFPowerSeriesOnBall f (ofScalars ℂ A) a R := by
  have radius : R ≤ (ofScalars ℂ A).radius := by
    apply ENNReal.le_of_forall_nnreal_lt
    intro r inside
    let sample := a + (↑(r : ℝ) : ℂ)
    have distance : ‖sample-a‖₊ = r := by
      apply NNReal.eq
      change ‖sample-a‖ = (r : ℝ)
      rw [show sample-a = (↑(r : ℝ) : ℂ) by unfold sample; ring, Complex.norm_real,
        Real.norm_eq_abs]
      exact abs_of_nonneg (show 0 ≤ (r : ℝ) from r.property)
    have converges : p288_l39 (p289_l47 A a sample) :=
      ⟨f sample, ordered sample (by rwa [distance])⟩
    simpa only [distance] using p290_l24 converges
  refine ⟨radius, positive, ?_⟩
  intro offset inside
  have near : (‖a+offset-a‖₊ : ℝ≥0∞) < R := by
    rw [add_sub_cancel_left]
    exact mem_eball_zero_iff.mp inside
  have absolute : p289_l12 (p289_l47 A a (a+offset)) := p290_l23 (near.trans_le radius)
  have series := (Summable.of_norm absolute).hasSum
  have value := tendsto_nhds_unique series.tendsto_sum_nat (ordered (a+offset) near)
  rw [value] at series
  change HasSum (fun n => A n * (a+offset-a)^n) (f (a+offset)) at series
  simpa only [add_sub_cancel_left, ofScalars_apply_eq, smul_eq_mul] using series

private lemma binomialBlock (A : ℕ → ℂ) (d : ℂ) (n k : ℕ) :
    ((ofScalars ℂ A).changeOriginSeries n k (fun _ => d)) (fun _ => 1) =
      A (k+n) * ↑((k+n).choose n) * d^k := by
  -- Choose the k slots that supply the displacement; the other n supply ones.
  have contribution (s : {s : Finset (Fin (n+k)) // s.card = k}) :
      ((ofScalars ℂ A).changeOriginSeriesTerm n k s.1 s.2 (fun _ => d)) (fun _ => 1) =
        d^k * A (n+k) := by
    rw [changeOriginSeriesTerm_apply, apply_eq_prod_smul_coeff, coeff_ofScalars,
      smul_eq_mul, Finset.prod_piecewise]
    simp [s.2]
  simp only [changeOriginSeries, sum_apply, contribution,
    Finset.sum_const, Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.add_comm n k, Nat.choose_symm_add]
  ring

-- 307:54-308:11 claim BinomialTranslation | The absolutely convergent binomial sums are precisely the coefficients of the expansion at the new center.
theorem p307_l54 {A : ℕ → ℂ} {a z : ℂ} {f : ℂ → ℂ} {R : ℝ≥0∞}
    (ordered : ∀ w : ℂ, (‖w-a‖₊ : ℝ≥0∞) < R →
      Tendsto (fun N => ∑ n ∈ Finset.range N, p289_l47 A a w n) atTop (𝓝 (f w)))
    (inside : (‖z-a‖₊ : ℝ≥0∞) < R) :
    (∀ n : ℕ, p289_l12 (fun k : ℕ => A (k+n) * ↑((k+n).choose n) * (z-a)^k) ∧
      ((ofScalars ℂ A).changeOrigin (z-a)).coeff n = exercise_5_5_7_a A a z n) ∧
    HasFPowerSeriesOnBall f (ofScalars ℂ (exercise_5_5_7_a A a z)) z (R - ‖z-a‖₊) := by
  have original := orderedOnDisk (lt_of_le_of_lt bot_le inside) ordered
  have withinRadius := inside.trans_le original.r_le
  have coefficient (n : ℕ) : HasSum
      (fun k : ℕ => A (k+n) * ↑((k+n).choose n) * (z-a)^k)
      (((ofScalars ℂ A).changeOrigin (z-a)).coeff n) := by
    have displacementInDisk : z-a ∈ Metric.eball (0 : ℂ) (ofScalars ℂ A).radius :=
      mem_eball_zero_iff.mpr withinRadius
    have translated := ((ofScalars ℂ A).hasFPowerSeriesOnBall_changeOrigin n
      (lt_of_le_of_lt bot_le withinRadius)).hasSum displacementInDisk
    rw [zero_add] at translated
    have evaluated := ContinuousMultilinearMap.hasSum_eval translated (fun _ => (1 : ℂ))
    simp only [binomialBlock] at evaluated
    exact evaluated
  have identify (n : ℕ) : ((ofScalars ℂ A).changeOrigin (z-a)).coeff n =
      exercise_5_5_7_a A a z n := (coefficient n).tsum_eq.symm
  refine ⟨fun n => ⟨(coefficient n).summable.norm, identify n⟩, ?_⟩
  have sameSeries : (ofScalars ℂ A).changeOrigin (z-a) =
      ofScalars ℂ (exercise_5_5_7_a A a z) := by
    funext n
    apply ContinuousMultilinearMap.ext
    intro input
    rw [apply_eq_prod_smul_coeff, apply_eq_prod_smul_coeff, identify, coeff_ofScalars]
  have expansion := original.changeOrigin inside
  rwa [add_sub_cancel, sameSeries] at expansion

private lemma joukowskiFocalSum (z : ℂ) (nonzero : z ≠ 0) :
    ‖z+z⁻¹-2‖+‖z+z⁻¹+2‖ = 2*(‖z‖+‖z‖⁻¹) := by
  rw [show z+z⁻¹-2 = (z-1)^2/z by field_simp <;> ring,
      show z+z⁻¹+2 = (z+1)^2/z by field_simp <;> ring,norm_div,norm_div,norm_pow,norm_pow]
  have sumOfSquares : ‖z-1‖^2+‖z+1‖^2 = 2*(‖z‖^2+1) := by
    simp only [← normSq_eq_norm_sq,normSq_apply,sub_re,sub_im,add_re,add_im,one_re,one_im]; ring
  rw [← add_div,sumOfSquares]; field_simp <;> ring

-- 308:13-14 exercise JoukowskiFoci | For z on a circle of radius >1 the sum of distances of z+1/z to ±2 is constant.
theorem exercise_5_5_8_a (z : ℂ) (outside : 1 < ‖z‖) :
    ‖z+z⁻¹-2‖+‖z+z⁻¹+2‖ = 2*(‖z‖+‖z‖⁻¹) :=
  joukowskiFocalSum z (norm_pos_iff.mp (by linarith))

-- 308:15-16 exercise SquaredJoukowski | The new foci are zero and four and opposite inputs are identified.
theorem exercise_5_5_8_b (z : ℂ) :
    (z+z⁻¹)^2 = z^2+(z^2)⁻¹+2 ∨ z = 0 := by
  by_cases h : z = 0
  · exact Or.inr h
  left; field_simp <;> ring

-- 308:17-18 exercise SquaredCenteredEllipse | Squaring a focal ellipse with foci ±a carries the focal sum to the foci 0,a².
theorem exercise_5_5_8_c (z a : ℂ) :
    ‖z^2‖+‖z^2-a^2‖ = (‖z-a‖+‖z+a‖)^2/2-‖a‖^2 := by
  rw [sq_sub_sq,norm_mul,norm_pow]
  have u : ‖z-a‖^2+‖z+a‖^2 = 2*(‖z‖^2+‖a‖^2) := by
    simp only [← normSq_eq_norm_sq,normSq_apply,sub_re,sub_im,add_re,add_im]; ring
  linarith

private lemma complexSquareRoot (w : ℂ) : ∃ z : ℂ, z^2 = w := by
  by_cases zero : w = 0
  · exact ⟨0, by simp [zero]⟩
  exact ⟨_, p287_l29 2 (by decide) zero 0⟩

private lemma joukowskiPreimage (w : ℂ) : ∃ z : ℂ, z ≠ 0 ∧ z + z⁻¹ = w := by
  obtain ⟨root, discriminant⟩ := complexSquareRoot (w^2 - 4)
  let z := (w + root) / 2
  have quadratic : z^2 + 1 = w * z := by
    unfold z
    linear_combination discriminant / 4
  have nonzero : z ≠ 0 := by
    intro zero
    simp [zero] at quadratic
  refine ⟨z, nonzero, mul_right_cancel₀ nonzero ?_⟩
  rw [add_mul, inv_mul_cancel₀ nonzero, ← sq, quadratic]

private lemma uniqueCirclePreimage (r : ℝ) (outside : 1 < r) (w : ℂ)
    (onEllipse : ‖w-2‖ + ‖w+2‖ = 2*(r+r⁻¹)) :
    ∃! z : ℂ, ‖z‖ = r ∧ z + z⁻¹ = w := by
  obtain ⟨z, nonzero, image⟩ := joukowskiPreimage w
  have positive : 0 < r := by linarith
  have radiusPositive := norm_pos_iff.mpr nonzero
  rw [← image, joukowskiFocalSum z nonzero] at onEllipse
  have radii : ‖z‖ + ‖z‖⁻¹ = r + r⁻¹ := by linarith
  -- The two roots are reciprocal. Only one can lie on the outer circle.
  have alternatives : (‖z‖ - r) * (‖z‖ * r - 1) = 0 := by
    calc
      _ = ‖z‖ * r * ((‖z‖ + ‖z‖⁻¹) - (r + r⁻¹)) := by field_simp <;> ring
      _ = 0 := by rw [radii, sub_self, mul_zero]
  have preimage : ∃ x : ℂ, ‖x‖ = r ∧ x + x⁻¹ = w := by
    rcases mul_eq_zero.mp alternatives with outer | inner
    · exact ⟨z, sub_eq_zero.mp outer, image⟩
    refine ⟨z⁻¹, ?_, by rw [inv_inv, add_comm, image]⟩
    rw [norm_inv, ← one_div, div_eq_iff radiusPositive.ne', mul_comm]
    exact (sub_eq_zero.mp inner).symm
  obtain ⟨x, radius, value⟩ := preimage
  refine ⟨x, ⟨radius, value⟩, ?_⟩
  rintro y ⟨otherRadius, otherValue⟩
  have xNonzero : x ≠ 0 := norm_pos_iff.mp (by rwa [radius])
  have yNonzero : y ≠ 0 := norm_pos_iff.mp (by rwa [otherRadius])
  have roots : (y - x) * (y*x - 1) = 0 := by
    calc
      _ = y*x*((y+y⁻¹) - (x+x⁻¹)) := by field_simp <;> ring
      _ = 0 := by rw [value, otherValue, sub_self, mul_zero]
  rcases mul_eq_zero.mp roots with same | reciprocal
  · exact sub_eq_zero.mp same
  have product := congrArg (fun u : ℂ => ‖u‖) (sub_eq_zero.mp reciprocal)
  simp only [norm_mul, otherRadius, radius, norm_one] at product
  nlinarith

-- 308:13-18 claim EllipseTraversal | The outer circle covers the first ellipse once; squaring pairs exactly opposite points on each centered ellipse.
theorem p308_l13 (r : ℝ) (outside : 1 < r) :
    (∀ w : ℂ, ‖w-2‖ + ‖w+2‖ = 2*(r+r⁻¹) ↔
      ∃! z : ℂ, ‖z‖ = r ∧ z + z⁻¹ = w) ∧
    2*‖(2 : ℂ)‖ < 2*(r+r⁻¹) ∧
    (∀ (a : ℂ) (length : ℝ), 2*‖a‖ < length → ∀ w : ℂ,
      ‖w‖ + ‖w-a^2‖ = length^2/2 - ‖a‖^2 ↔
        ∃ z : ℂ, z ≠ -z ∧ ∀ u : ℂ,
          (‖u-a‖ + ‖u+a‖ = length ∧ u^2 = w) ↔ u = z ∨ u = -z) := by
  constructor
  · intro w
    refine ⟨uniqueCirclePreimage r outside w, ?_⟩
    rintro ⟨z, ⟨radius, rfl⟩, _⟩
    rw [exercise_5_5_8_a z (by rwa [radius]), radius]
  constructor
  · have positive : 0 < r := by linarith
    have gap : 0 < (r-1)^2/r := div_pos (sq_pos_of_pos (by linarith)) positive
    rw [show (r-1)^2/r = r+r⁻¹-2 by field_simp <;> ring] at gap
    norm_num
    linarith
  intro a length nondegenerate w
  constructor
  · intro focalSum
    obtain ⟨z, square⟩ := complexSquareRoot w
    rw [← square, exercise_5_5_8_c] at focalSum
    have onEllipse : ‖z-a‖ + ‖z+a‖ = length := by
      have positive : 0 < length := by linarith [norm_nonneg a]
      have equalSquares : (‖z-a‖ + ‖z+a‖)^2 = length^2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp equalSquares with same | negative
      · exact same
      linarith [norm_nonneg (z-a), norm_nonneg (z+a)]
    have distinct : z ≠ -z := by
      intro equal
      have zero : z = 0 := by linear_combination equal / 2
      simp only [zero, zero_sub, norm_neg, zero_add] at onEllipse
      linarith
    refine ⟨z, distinct, fun u => ⟨fun point =>
      sq_eq_sq_iff_eq_or_eq_neg.mp (point.2.trans square.symm), ?_⟩⟩
    rintro (same | opposite)
    · subst u
      exact ⟨onEllipse, square⟩
    rw [opposite, neg_sq, show -z-a = -(z+a) by ring, show -z+a = -(z-a) by ring,
      norm_neg, norm_neg, add_comm ‖z+a‖]
    exact ⟨onEllipse, square⟩
  rintro ⟨z, _, fiber⟩
  obtain ⟨onEllipse, square⟩ := (fiber z).mpr (Or.inl rfl)
  rw [← square, exercise_5_5_8_c, onEllipse]

abbrev PolygonBound := @exercise_5_5_1_a
abbrev FocalLocus := @exercise_5_5_1_b
abbrev PlaneReflection := @exercise_5_5_1_d
abbrev FiniteGeometric := @exercise_5_5_2_a
abbrev SumOfRootPowers := @exercise_5_5_1_c
abbrev InfiniteGeometric := @exercise_5_5_2_b
abbrev RotatingPrefix := @exercise_5_5_2_c
abbrev DampedPrefix := @exercise_5_5_2_d
abbrev DampedSeries := @exercise_5_5_2_e
abbrev CosinePrefix := @exercise_5_5_2_f
abbrev CosineSeriesSum := @exercise_5_5_2_g
abbrev SinePrefix := @exercise_5_5_2_h
abbrev SineInfinite := @exercise_5_5_2_i
abbrev EulerLimit := @exercise_5_5_3
abbrev LogarithmFiber := @exercise_5_5_4_a
abbrev UnitLogarithms := @exercise_5_5_4_b
abbrev ManyValuedPowers := @exercise_5_5_4_c
abbrev InverseSineBranches := @exercise_5_5_4_d
abbrev LargeComplexSine := @exercise_5_5_4_e
abbrev RationalPoles := @exercise_5_5_5_a
abbrev RationalSeriesRadius := @exercise_5_5_5_b
abbrev ScaledRationalSeries := @exercise_5_5_5_c
abbrev ImaginaryBlowup := @exercise_5_5_6_a
abbrev RealFlatRestriction := @exercise_5_5_6_b
abbrev NoComplexTaylor := @exercise_5_5_6_c
abbrev NonisolatedTaylor := @exercise_5_5_6_d
abbrev FactorialRadius := @exercise_5_5_6_e
abbrev RecenteredCoefficients := @exercise_5_5_7_a
abbrev RecenteredRadius := @exercise_5_5_7_b
abbrev RecenteredSum := @exercise_5_5_7_c
abbrev BinomialTranslation := @p307_l54
abbrev JoukowskiFoci := @exercise_5_5_8_a
abbrev SquaredJoukowski := @exercise_5_5_8_b
abbrev SquaredCenteredEllipse := @exercise_5_5_8_c
abbrev EllipseTraversal := @p308_l13

end
end Zorich.MathematicalAnalysis1.Chapter05
