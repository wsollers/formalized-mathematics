import Lebl.BasicAnalysis2.Chapter11.Exponential
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter11
open Complex Set Filter Lebl.BasicAnalysis1.Chapter05
open scoped Real Topology

abbrev exercise_11_4_1 := proposition_11_4_2_iv
abbrev ExpandSineCosine := exercise_11_4_1 -- 168:5-5 Split the complex exponential into odd and even terms.

theorem exercise_11_4_2 (x : ℝ) :
    HasDerivAt Real.sin (Real.cos x) x ∧ HasDerivAt Real.cos (-Real.sin x) x := by
  let c := fun n : ℕ => I^n/(n.factorial : ℂ)
  have t (y : ℝ) : HasSum (fun n => c n*(y : ℂ)^n) (phase y) := by
    convert! p163_l08 (y*I) using 1; funext n; unfold c; rw [mul_pow]; ring
  have h (y : ℝ) (_ : |y| < |x|+1) :
      OrderedSum (fun n => c n*(y : ℂ)^n) (phase (0+y)) := by
    rw [zero_add]; exact (t y).tendsto_sum_nat
  have d := p156_l18 (by positivity) h x (lt_add_one _)
  have l : deriv phase x = I*phase x := by
    rw [zero_add] at d
    apply d.unique
    convert! (t x).mul_left I using 1
    funext n; unfold dc c; rw [Nat.factorial_succ,pow_succ]; push_cast; field_simp <;> ring
  have b := (realOnDisk (by positivity) h).analyticAt_of_mem (y := x)
    (by simp [Metric.eball_ofReal,Metric.mem_ball,Real.dist_eq])
  have w := p142_l55.mp (b.differentiableAt.hasDerivAt.hasDerivWithinAt (s := univ))
  rw [l] at w
  simpa [phase,exp_re,exp_im] using w.symm
abbrev TrigDerivativesViaSeries := exercise_11_4_2 -- 168:6-17 Differentiate the full phase power series then take its imaginary and real coordinates.

theorem p167_l14_counterexample :
    (0 < (1:ℝ) ∧ (0:ℝ) ≤ 0 ∧ (1:ℝ)^2+0^2 = 1) ∧
    ¬ ∃ x ∈ Ico (-(π/2)) 0, Real.cos x = 1 ∧ Real.sin x = 0 := by
  refine ⟨by norm_num,?_⟩
  rintro ⟨x,hx,_,e⟩
  exact (Real.sin_neg_of_neg_of_neg_pi_lt hx.2 (by linarith [hx.1,Real.pi_pos])).ne e
abbrev MissingZeroAngle := p167_l14_counterexample -- 167:13-16 The unit point on the positive real axis has no strictly negative fourth-quadrant argument.

theorem p167_l14_corrected (a b : ℝ) (u : a^2+b^2 = 1) (p : 0 ≤ a) :
    ∃ x ∈ Icc (-(π/2)) (π/2), Real.cos x = a ∧ Real.sin x = b ∧
      (b < 0 → x < 0 ∧ x+2*π ∈ Ico (3*π/2) (2*π)) ∧ (0 ≤ b → 0 ≤ x) := by
  have s : Real.sin (Real.arcsin b) = b :=
    Real.sin_arcsin (by nlinarith [sq_nonneg a]) (by nlinarith [sq_nonneg a])
  have r := Real.arcsin_mem_Icc b
  have z : (0:ℝ) ∈ Icc (-(π/2)) (π/2) := by constructor <;> linarith [Real.pi_pos]
  refine ⟨_,r,by rw [Real.cos_arcsin,show 1-b^2 = a^2 by linarith,Real.sqrt_sq p],s,?_,?_⟩
  · intro h
    have e := (Real.strictMonoOn_sin.lt_iff_lt r z).mp (by rwa [s,Real.sin_zero])
    exact ⟨e,by constructor <;> linarith [r.1]⟩
  exact fun h => (Real.strictMonoOn_sin.le_iff_le z r).mp (by rwa [s,Real.sin_zero])
abbrev RightHalfAngles := p167_l14_corrected -- 167:10-16 Include zero for the axis, and use the last quarter of a full turn only for strictly negative imaginary parts.

theorem exercise_11_4_3 (h : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re →
    ∃ x ∈ Ico 0 (2*π), phase x = z) (z : ℂ) (k : ‖z‖ = 1) :
    ∃ x ∈ Ico 0 (2*π), phase x = z := by
  rcases le_total 0 z.re with e|e
  · exact h z k e
  obtain ⟨x,⟨l,r⟩,v⟩ := h (-z) (by simpa) (by simpa)
  rcases lt_or_ge x π with b|b
  · exact ⟨x+π,⟨by linarith [Real.pi_pos],by linarith⟩,by rw [phaseAdd,v,p166_l44.2.1]; ring⟩
  · refine ⟨x-π,⟨by linarith,by linarith [Real.pi_pos]⟩,?_⟩
    have u := phaseAdd (x-π) π
    rw [sub_add_cancel,v,p166_l44.2.1,mul_neg_one,neg_inj] at u
    exact u.symm
abbrev CompleteTurnByHalfRotation := exercise_11_4_3 -- 168:18-20 Move the right semicircle by plus or minus pi to obtain the left semicircle.

def liftLog (w : ℂ) (n : ℕ) := log w+n*(2*π*I)
theorem exercise_11_4_4 (w : ℂ) (p : w ≠ 0) :
    (∀ n, exp (liftLog w n) = w) ∧ {z | exp z = w}.Infinite := by
  have t (n : ℕ) : exp (liftLog w n) = w := by simp [liftLog,exp_add,exp_nat_mul,exp_two_pi_mul_I,exp_log p]
  have i : Function.Injective (liftLog w) := by
    intro n m e
    have j : 2*(π : ℂ)*I ≠ 0 := by exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    exact_mod_cast mul_right_cancel₀ j (add_left_cancel e)
  exact ⟨t,(infinite_range_of_injective i).mono (range_subset_iff.mpr t)⟩
abbrev InfinitelyManyLogarithms := exercise_11_4_4 -- 168:21-22 Each nonzero value has infinitely many distinct logarithms.
theorem exercise_11_4_5 (w : ℂ) (p : w ≠ 0) (ε : ℝ) (e : 0 < ε) :
    ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ < ε ∧ exp (1/z) = w := by
  obtain ⟨n,h⟩ := exists_nat_gt ((ε⁻¹-(log w).im)/(2*π))
  rw [div_lt_iff₀ (by positivity)] at h
  have t : ε⁻¹ < ‖liftLog w n‖ := lt_of_lt_of_le (by simp [liftLog]; linarith)
    (im_le_norm (liftLog w n))
  have k := norm_pos_iff.mp (lt_trans (inv_pos.mpr e) t)
  exact ⟨_,inv_ne_zero k,by rw [norm_inv]; exact (inv_lt_comm₀ (norm_pos_iff.mpr k) e).mpr t,
    by rw [one_div,inv_inv]; exact (exercise_11_4_4 w p).1 n⟩
abbrev SmallReciprocalLog := exercise_11_4_5 -- 168:23-24 Invert a logarithm with sufficiently large imaginary part.
abbrev exercise_11_4_6 := proposition_11_4_2_vi
abbrev ComplexSquareSum := exercise_11_4_6 -- 168:25-26 The complex square sum equals one.
theorem exercise_11_4_7 (z w : ℂ) : sin (z+w) = sin z*cos w + cos z*sin w ∧
    cos (z+w) = cos z*cos w-sin z*sin w := ⟨sin_add ..,cos_add ..⟩
abbrev TrigAddition := exercise_11_4_7 -- 168:27-28 Both complex addition formulas.

def p168_l29 (z : ℂ) := if z = 0 then 1 else sin z/z
abbrev CardinalSine := p168_l29 -- 168:29-31 Remove the singularity of sine divided by its argument.
theorem exercise_11_4_8 : AnalyticOnNhd ℂ CardinalSine univ ∧
    ∀ z : ℂ, HasSum (fun n : ℕ => (-1)^n*z^(2*n)/(2*n+1).factorial) (CardinalSine z) := by
  constructor
  · have e : CardinalSine = dslope sin 0 := by
      funext z
      by_cases h : z = 0
      · simp [h,CardinalSine,p168_l29]
      · simp [CardinalSine,p168_l29,h,dslope_of_ne,slope_def_field]
    rw [e]
    exact (Complex.differentiableOn_dslope (s := univ) univ_mem |>.mpr
      (by fun_prop)).analyticOnNhd isOpen_univ
  intro z
  by_cases h : z = 0
  · subst z
    convert! hasSum_single (f := fun n : ℕ => (-1 : ℂ)^n*0^(2*n)/(2*n+1).factorial) 0
      (fun n hn => by simp [hn]) using 1
    simp [CardinalSine,p168_l29]
  · rw [CardinalSine,p168_l29,if_neg h]
    convert! (hasSum_sin z).div_const z using 1
    funext n; rw [pow_succ]; field_simp
abbrev EntireCardinalSine := exercise_11_4_8 -- 168:29-32 The removable quotient has an even factorial expansion.

theorem p168_l33 (z : ℂ) : sinh z = (exp z-exp (-z))/2 ∧ cosh z = (exp z+exp (-z))/2 :=
  ⟨rfl,rfl⟩
abbrev HyperbolicFunctions := p168_l33 -- 168:33-39 Odd and even parts of the exponential.
theorem exercise_11_4_9 (z : ℂ) : HasSum (fun n : ℕ => z^(2*n+1)/(2*n+1).factorial) (sinh z) ∧
    HasSum (fun n : ℕ => z^(2*n)/(2*n).factorial) (cosh z) := ⟨hasSum_sinh z,hasSum_cosh z⟩
abbrev HyperbolicSeries := exercise_11_4_9 -- 168:40-40 Odd and even exponential series without alternating signs.
theorem exercise_11_4_10_a : sinh 0 = 0 ∧ cosh 0 = 1 := ⟨sinh_zero,cosh_zero⟩
abbrev HyperbolicInitialValues := exercise_11_4_10_a -- 168:41-42 Hyperbolic sine and cosine at zero.
theorem exercise_11_4_10_b (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x ∧
    HasDerivAt Real.cosh (Real.sinh x) x := ⟨Real.hasDerivAt_sinh _,Real.hasDerivAt_cosh _⟩
abbrev HyperbolicDerivatives := exercise_11_4_10_b -- 168:43-53 Derivatives exchange the two hyperbolic functions.
theorem exercise_11_4_10_c : (∀ x, 0 < Real.cosh x) ∧ StrictMono Real.sinh ∧ Function.Bijective Real.sinh :=
  ⟨Real.cosh_pos,Real.sinh_strictMono,Real.sinh_bijective⟩
abbrev HyperbolicBijection := exercise_11_4_10_c -- 168:54-54 Positive cosh and order-preserving bijectivity of sinh.
theorem exercise_11_4_10_d (z : ℂ) : cosh z^2 = 1+sinh z^2 := by
  rw [← sub_eq_iff_eq_add,cosh_sq_sub_sinh_sq]
abbrev HyperbolicSquares := exercise_11_4_10_d -- 168:55-55 Hyperbolic square difference.

abbrev p168_l56 := Real.tan
abbrev Tangent := p168_l56 -- 168:56-57 Quotient of real sine by cosine away from its poles.
theorem exercise_11_4_11_a :
    StrictMonoOn Real.sin (Ioo (-(π/2)) (π/2)) ∧ StrictMonoOn Real.tan (Ioo (-(π/2)) (π/2)) ∧
    ∀ x ∈ Ioo (-(π/2)) (π/2), Real.arcsin (Real.sin x) = x ∧ Real.arctan (Real.tan x) = x :=
  ⟨Real.strictMonoOn_sin.mono Ioo_subset_Icc_self,Real.strictMonoOn_tan,fun _ hx =>
    ⟨Real.arcsin_sin hx.1.le hx.2.le,Real.arctan_tan hx.1 hx.2⟩⟩
abbrev InverseTrigBranches := exercise_11_4_11_a -- 168:58-59 Both branch restrictions increase strictly and have the stated left inverses.
theorem exercise_11_4_11_b : (∀ x ∈ Ioo (-1 : ℝ) 1,
    HasDerivAt Real.arcsin (1/√(1-x^2)) x) ∧ ∀ x, HasDerivAt Real.arctan (1/(1+x^2)) x :=
  ⟨fun _ hx => Real.hasDerivAt_arcsin hx.1.ne' hx.2.ne,Real.hasDerivAt_arctan⟩
abbrev InverseTrigDerivatives := exercise_11_4_11_b -- 168:60-67 Derivatives on the open inverse domains.

theorem p168_l80 (x : ℝ) (h : |x| ≤ 1) (n : ℕ) :
    |Real.arctan x - ∑ i ∈ Finset.range n, (-1 : ℝ)^i/(2*i+1 : ℕ)*x^(2*i+1)| ≤
      1/(2*n+1 : ℝ) := by
  let g := fun t : ℝ => 1/(1+t^2)
  let S := fun t : ℝ => ∑ i ∈ Finset.range n, (-t^2)^i
  have e (t : ℝ) : g t-S t = (-t^2)^n/(1+t^2) := by
    unfold g S
    rw [geom_sum_eq (by nlinarith : -t^2 ≠ 1)]
    rw [show -t^2-1 = -(1+t^2) by ring]
    field_simp; ring
  have i : (∫ t in (0 : ℝ)..x, g t - S t) =
      Real.arctan x - ∑ j ∈ Finset.range n, (-1 : ℝ)^j/(2*j+1 : ℕ)*x^(2*j+1) := by
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable
      (by unfold g; fun_prop (disch := first | intro t; positivity | positivity)) _ _) (Continuous.intervalIntegrable
      (by unfold S; fun_prop) _ _),intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => Real.hasDerivAt_arctan t) (Continuous.intervalIntegrable
          (by fun_prop (disch := first | intro t; positivity | positivity)) _ _),Real.arctan_zero,sub_zero]
    unfold S
    rw [intervalIntegral.integral_finsetSum fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [show ∀ y : ℝ, (-y^2)^j = (-1:ℝ)^j*y^(2*j) from fun y => by rw [neg_pow (y^2),pow_mul]]
    rw [intervalIntegral.integral_const_mul,integral_pow]
    simp; ring
  rw [← i,← Real.norm_eq_abs]
  apply le_trans (intervalIntegral.norm_integral_le_abs_of_norm_le (g := fun t => t^(2*n))
    (Filter.Eventually.of_forall fun t => by
      rw [e,Real.norm_eq_abs,abs_div,abs_pow,abs_neg,abs_of_nonneg (sq_nonneg _),
        abs_of_pos (by positivity : 0 < 1+t^2),pow_mul]
      exact div_le_self (by positivity) (by nlinarith [sq_nonneg t]))
    (Continuous.intervalIntegrable (by fun_prop) _ _))
  rw [integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero _),sub_zero,abs_div,abs_pow]
  push_cast
  rw [abs_of_pos (by positivity : 0 < 2*(n:ℝ)+1)]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg _) h) (by positivity)
abbrev IntegratedGeometricError := p168_l80 -- 168:68-80 Integrate a finite geometric polynomial; the remainder is bounded by the integral of the next even power.

theorem exercise_11_4_11_c (x : ℝ) (h : |x| ≤ 1) :
    area (fun t => 1/(1+t^2)) 0 x = Real.arctan x ∧
    Tendsto (fun n => ∑ i ∈ Finset.range n, (-1 : ℝ)^i/(2*i+1 : ℕ)*x^(2*i+1)) atTop
      (𝓝 (Real.arctan x)) := by
  refine ⟨by simpa using everywhere (by fun_prop (disch := first | intro t; positivity | positivity)) Real.hasDerivAt_arctan 0 x,
    Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds he)] with n hn
  rw [dist_comm,Real.dist_eq]
  exact (p168_l80 x h n).trans_lt ((one_div_le_one_div_of_le (by positivity)
    (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans_lt hn)
abbrev ClosedArctangentSeries := exercise_11_4_11_c -- 168:68-80 The ordered series includes both endpoints.
theorem exercise_11_4_11_d : Tendsto (fun n =>
    ∑ i ∈ Finset.range n, (-1 : ℝ)^i/(2*i+1 : ℕ)) atTop (𝓝 (π/4)) := by
  simpa [Real.arctan_one] using (exercise_11_4_11_c 1 (by norm_num)).2
abbrev LeibnizPiSeries := exercise_11_4_11_d -- 168:81-90 The upper endpoint gives the alternating odd reciprocals.

end Lebl.BasicAnalysis2.Chapter11
