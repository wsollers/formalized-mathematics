import Zorich.MathematicalAnalysis1.Chapter05.StudyProblems
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Real Set Filter Topology

-- PDF 281:34–36. Real powers alone do not give the real cube root
-- on the negative ray. Take the difference of two nonnegative roots.
def realCubeRoot (t : ℝ) :=
  (max t 0) ^ ((3 : ℝ)⁻¹) - (max (-t) 0) ^ ((3 : ℝ)⁻¹)

private theorem cubeIdentity (t : ℝ) : realCubeRoot t ^ 3 = t := by
  have power (s : ℝ) (hs : 0 ≤ s) : (s ^ ((3 : ℝ)⁻¹)) ^ 3 = s := by
    simpa using Real.rpow_inv_natCast_pow hs (show (3 : ℕ) ≠ 0 by decide)
  unfold realCubeRoot
  rcases le_total 0 t with positive | negative
  · rw [max_eq_left positive, max_eq_right (neg_nonpos.mpr positive),
      Real.zero_rpow (by norm_num), sub_zero, power _ positive]
  · rw [max_eq_right negative, max_eq_left (neg_nonneg.mpr negative),
      Real.zero_rpow (by norm_num), zero_sub, neg_pow, power _ (neg_nonneg.mpr negative)]
    norm_num

private theorem rootContinuous : Continuous realCubeRoot := by
  unfold realCubeRoot
  exact ((continuous_id.max continuous_const).rpow_const fun _ => Or.inr (by norm_num)).sub
    ((continuous_id.neg.max continuous_const).rpow_const fun _ => Or.inr (by norm_num))

private theorem cubeOdd : Odd (3 : ℕ) := by exact ⟨1, rfl⟩

def cubicGraph (x : ℝ) := realCubeRoot (x * (x + 3)^2)

private theorem graphCube (x : ℝ) : cubicGraph x ^ 3 = x * (x + 3)^2 := cubeIdentity _

private theorem graphZeros (x : ℝ) : cubicGraph x = 0 ↔ x = 0 ∨ x = -3 := by
  rw [← cubeOdd.pow_inj, graphCube, zero_pow (by decide)]
  exact (exercise_5_4_4_c x).2

private theorem graphRate {x : ℝ} (regular : cubicGraph x ≠ 0) :
    HasDerivAt cubicGraph ((x + 1) * (x + 3) / cubicGraph x ^ 2) x := by
  have derivative : HasDerivAt (fun t : ℝ => t ^ 3)
      (3 * cubicGraph x ^ 2) (cubicGraph x) := by
    simpa using! (hasDerivAt_id' (cubicGraph x)).pow 3
  have inverse := HasDerivAt.of_local_left_inverse
    (rootContinuous.continuousAt (x := x * (x + 3)^2)) derivative
    (by positivity) (Eventually.of_forall cubeIdentity)
  convert! inverse.comp x (exercise_5_4_4_c x).1 using 1
  field_simp

private theorem graphCurvature {x : ℝ} (regular : cubicGraph x ≠ 0) :
    HasDerivAt (deriv cubicGraph) (-2 * (x + 3)^2 / cubicGraph x ^ 5) x := by
  have continuous : Continuous cubicGraph :=
    rootContinuous.comp (by fun_prop : Continuous (fun t : ℝ => t * (t + 3)^2))
  have near : deriv cubicGraph =ᶠ[𝓝 x]
      (fun t => (t + 1) * (t + 3) / cubicGraph t ^ 2) := by
    filter_upwards [continuous.continuousAt.eventually_ne regular] with t ht
    exact (graphRate ht).deriv
  have numerator := ((hasDerivAt_id' x).add_const 1).mul ((hasDerivAt_id' x).add_const 3)
  apply HasDerivAt.congr_of_eventuallyEq _ near
  convert! numerator.div ((graphRate regular).pow 2) (pow_ne_zero _ regular) using 1
  norm_num
  field_simp
  linear_combination -(2*x + 4) * graphCube x

-- For the vertical tangents cube each secant slope. This keeps its
-- sign and cancels both the root and one factor of the displacement.
private theorem verticalAtCusp :
    Tendsto (slope cubicGraph (-3)) (𝓝[<] (-3 : ℝ)) atTop ∧
    Tendsto (slope cubicGraph (-3)) (𝓝[>] (-3 : ℝ)) atBot := by
  have zero : cubicGraph (-3) = 0 := (graphZeros _).mpr (.inr rfl)
  have ratio (x : ℝ) (different : x ≠ -3) : slope cubicGraph (-3) x ^ 3 = x / (x + 3) := by
    have gap : x + 3 ≠ 0 := by exact mt (add_eq_zero_iff_eq_neg.mp) different
    rw [slope_def_field, zero, sub_zero, sub_neg_eq_add, div_pow, graphCube]
    field_simp
  have near (r : ℝ) : ∀ᶠ x in 𝓝 (-3 : ℝ), x < r^3 * (x + 3) := by
    have continuous : Continuous (fun x : ℝ => r^3 * (x + 3) - x) := by fun_prop
    exact (continuous.continuousAt.eventually (lt_mem_nhds
      (show 0 < r^3 * ((-3 : ℝ) + 3) - -3 by norm_num))).mono fun x hx => sub_pos.mp hx
  constructor
  · apply tendsto_atTop.2
    intro r
    filter_upwards [self_mem_nhdsWithin, (near r).filter_mono nhdsWithin_le_nhds] with x hx h
    have left : x < -3 := hx
    rw [← cubeOdd.pow_le_pow, ratio _ left.ne, le_div_iff_of_neg (by linarith : x + 3 < 0)]
    exact h.le
  · apply tendsto_atBot.2
    intro r
    filter_upwards [self_mem_nhdsWithin, (near r).filter_mono nhdsWithin_le_nhds] with x hx h
    have right : -3 < x := hx
    rw [← cubeOdd.pow_le_pow, ratio _ right.ne', div_le_iff₀ (by linarith : 0 < x + 3)]
    exact h.le

private theorem verticalAtZero : Tendsto (slope cubicGraph 0) (𝓝[≠] (0 : ℝ)) atTop := by
  have zero : cubicGraph 0 = 0 := (graphZeros _).mpr (.inl rfl)
  apply tendsto_atTop.2
  intro r
  have continuous : Continuous (fun x : ℝ => (x + 3)^2 - r^3 * x^2) := by fun_prop
  have near : ∀ᶠ x in 𝓝 (0 : ℝ), r^3 * x^2 < (x + 3)^2 :=
    (continuous.continuousAt.eventually (lt_mem_nhds
      (show 0 < ((0 : ℝ) + 3)^2 - r^3 * 0^2 by norm_num))).mono fun x hx => sub_pos.mp hx
  filter_upwards [self_mem_nhdsWithin, near.filter_mono nhdsWithin_le_nhds] with x hx h
  have different : x ≠ 0 := hx
  rw [← cubeOdd.pow_le_pow, slope_def_field, zero, sub_zero, sub_zero, div_pow, graphCube,
    show x * (x + 3)^2 / x^3 = (x + 3)^2 / x^2 by field_simp,
    le_div_iff₀ (sq_pos_of_ne_zero different)]
  exact h.le

-- Divide by x before rationalizing the difference. This works at
-- both ends of the line and gives the additive error, not only a ratio.
private theorem cubicAsymptote {l : Filter ℝ} (away : ∀ᶠ x in l, x ≠ 0)
    (small : Tendsto (fun x : ℝ => x⁻¹) l (𝓝 0)) :
    Tendsto (fun x => cubicGraph x - (x + 2)) l (𝓝 0) := by
  let ratio := fun x : ℝ => realCubeRoot ((1 + 3 * x⁻¹)^2)
  have one : realCubeRoot 1 = 1 := cubeOdd.pow_inj.mp (by rw [cubeIdentity, one_pow])
  have unit : Tendsto ratio l (𝓝 1) := by
    have limit := rootContinuous.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := (1 : ℝ))).add (small.const_mul 3) |>.pow 2)
    simpa [ratio, Function.comp_def, one] using limit
  have limit : Tendsto (fun x => (6 + 9 * x⁻¹) / (ratio x ^ 2 + ratio x + 1) - 2) l (𝓝 0) := by
    have raw := (((tendsto_const_nhds (x := (6 : ℝ))).add (small.const_mul 9)).div
      (((unit.pow 2).add unit).add_const 1) (by norm_num)).sub_const 2
    convert! raw using 2
    norm_num
  apply limit.congr'
  filter_upwards [away] with x hx
  have identity : ratio x ^ 3 = (1 + 3 * x⁻¹)^2 := cubeIdentity _
  have product : cubicGraph x = x * ratio x := by
    rw [← cubeOdd.pow_inj, graphCube, mul_pow, identity]
    field_simp
  have positive : 0 < ratio x ^ 2 + ratio x + 1 := by nlinarith [sq_nonneg (ratio x + 1/2)]
  rw [product]
  have difference : (6 + 9 * x⁻¹) / (ratio x ^ 2 + ratio x + 1) = x * ratio x - x := by
    rw [div_eq_iff positive.ne']
    calc
      _ = x * ((1 + 3 * x⁻¹)^2 - 1) := by field_simp; ring
      _ = _ := by rw [← identity]; ring
  rw [difference]
  ring

structure CubicGraphStudy : Prop where
  continuous : Continuous cubicGraph
  identity : ∀ x, cubicGraph x ^ 3 = x * (x + 3)^2
  zeros : ∀ x, cubicGraph x = 0 ↔ x = 0 ∨ x = -3
  risingLeft : StrictMonoOn cubicGraph (Iic (-3))
  falling : StrictAntiOn cubicGraph (Icc (-3) (-1))
  risingRight : StrictMonoOn cubicGraph (Ici (-1))
  bottom : cubicGraph (-1) ^ 3 = -4
  rate : ∀ x, cubicGraph x ≠ 0 →
    HasDerivAt cubicGraph ((x + 1) * (x + 3) / cubicGraph x ^ 2) x
  curvature : ∀ x, cubicGraph x ≠ 0 →
    HasDerivAt (deriv cubicGraph) (-2 * (x + 3)^2 / cubicGraph x ^ 5) x ∧
    (0 < deriv (deriv cubicGraph) x ↔ x < 0) ∧ (deriv (deriv cubicGraph) x < 0 ↔ 0 < x)
  cusp : Tendsto (slope cubicGraph (-3)) (𝓝[<] (-3 : ℝ)) atTop ∧
    Tendsto (slope cubicGraph (-3)) (𝓝[>] (-3 : ℝ)) atBot
  crossing : Tendsto (slope cubicGraph 0) (𝓝[≠] (0 : ℝ)) atTop
  leftLine : Tendsto (fun x => cubicGraph x - (x + 2)) atBot (𝓝 0)
  rightLine : Tendsto (fun x => cubicGraph x - (x + 2)) atTop (𝓝 0)

private theorem cubicStudy : CubicGraphStudy := by
  let radicand := fun x : ℝ => x * (x + 3)^2
  have continuous : Continuous radicand := by unfold radicand; fun_prop
  have rate (x) : deriv radicand x = 3 * (x + 1) * (x + 3) := (exercise_5_4_4_c x).1.deriv
  have preserves (x y) : cubicGraph x < cubicGraph y ↔ radicand x < radicand y := by
    rw [← cubeOdd.pow_lt_pow, graphCube, graphCube]
  refine ⟨rootContinuous.comp continuous, graphCube, graphZeros, ?_, ?_, ?_,
    by rw [graphCube]; norm_num, fun _ => graphRate, ?_, verticalAtCusp, verticalAtZero,
    cubicAsymptote ((eventually_lt_atBot 0).mono fun _ h => h.ne) tendsto_inv_atBot_zero,
    cubicAsymptote ((eventually_gt_atTop 0).mono fun _ h => h.ne') tendsto_inv_atTop_zero⟩
  · have up : StrictMonoOn radicand (Iic (-3)) := by
      apply strictMonoOn_of_deriv_pos (convex_Iic _) continuous.continuousOn
      intro x hx
      rw [interior_Iic, mem_Iio] at hx
      rw [rate]
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    exact fun x hx y hy xy => (preserves x y).mpr (up hx hy xy)
  · have down : StrictAntiOn radicand (Icc (-3) (-1)) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous.continuousOn
      intro x hx
      rw [interior_Icc, mem_Ioo] at hx
      rw [rate]
      exact mul_neg_of_neg_of_pos (by linarith [hx.2]) (by linarith [hx.1])
    exact fun x hx y hy xy => (preserves y x).mpr (down hx hy xy)
  · have up : StrictMonoOn radicand (Ici (-1)) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici _) continuous.continuousOn
      intro x hx
      rw [interior_Ici, mem_Ioi] at hx
      rw [rate]
      exact mul_pos (by linarith) (by linarith)
    exact fun x hx y hy xy => (preserves x y).mpr (up hx hy xy)
  · intro x regular
    have off := mt (graphZeros x).mpr regular
    have gap : x + 3 ≠ 0 := fun h => off (.inr (by linarith))
    have negative : -2 * (x + 3)^2 < 0 :=
      mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero gap)
    have fifth : Odd (5 : ℕ) := ⟨2, rfl⟩
    refine ⟨graphCurvature regular, ?_⟩
    rw [(graphCurvature regular).deriv, div_pos_iff, div_neg_iff,
      fifth.pow_pos_iff, fifth.pow_neg_iff, ← cubeOdd.pow_pos_iff (a := cubicGraph x),
      ← cubeOdd.pow_neg_iff (a := cubicGraph x), graphCube]
    have negativeProduct : x * (x + 3)^2 < 0 ↔ x < 0 := by
      rw [mul_neg_iff]
      simp [(sq_pos_of_ne_zero gap), (sq_pos_of_ne_zero gap).not_gt]
    simp only [negative, negative.not_gt, mul_pos_iff_of_pos_right (sq_pos_of_ne_zero gap),
      negativeProduct]
    tauto

-- PDF 281:29–31. Write t = −log(cos u), with u measured from
-- the center of a period. The second derivative has sign opposite
-- to F(t) below. Its derivative has the sign of G(t).
def curvatureFactor (t : ℝ) := t^2 + (log 2)^2 - 2*t + 2*t*exp (-(2*t))

private def factorRate (t : ℝ) := (t - 1) * exp (2*t) + 1 - 2*t

private theorem rateConvex : StrictConvexOn ℝ (Ici 0) factorRate := by
  have derivative (t : ℝ) : deriv factorRate t = (2*t - 1) * exp (2*t) - 2 := by
    apply HasDerivAt.deriv
    have term := (hasDerivAt_id' t).const_mul 2
    convert! ((((hasDerivAt_id' t).sub_const 1).mul term.exp).add_const 1).sub term using 1
    ring
  apply strictConvexOn_of_deriv2_pos (convex_Ici _) (by unfold factorRate; fun_prop)
  intro t ht
  rw [interior_Ici, mem_Ioi] at ht
  have double : HasDerivAt (deriv factorRate) (4*t*exp (2*t)) t := by
    rw [funext derivative]
    have term := (hasDerivAt_id' t).const_mul 2
    convert! (((term.sub_const 1).mul term.exp).sub_const 2) using 1
    ring
  change 0 < deriv (deriv factorRate) t
  rw [double.deriv]
  positivity

private theorem factorDerivative (t : ℝ) :
    deriv curvatureFactor t = 2 * exp (-(2*t)) * factorRate t := by
  apply HasDerivAt.deriv
  have term := (hasDerivAt_id' t).const_mul 2
  convert! ((((hasDerivAt_pow 2 t).add_const ((log 2)^2)).sub term).add
    (term.mul term.neg.exp)) using 1
  unfold factorRate
  simp only [Pi.neg_apply, exp_neg]
  field_simp
  ring

-- A strictly convex G with G(0)=0 has just one further zero here.
-- Its two successive secant slopes give the signs on either side.
private theorem uniqueMinimum :
    ∃ s ∈ Ioo (1 : ℝ) 2, StrictAntiOn curvatureFactor (Icc 0 s) ∧
      StrictMonoOn curvatureFactor (Ici s) := by
  have zero : factorRate 0 = 0 := by norm_num [factorRate]
  have low : factorRate 1 < 0 := by norm_num [factorRate]
  have high : 0 < factorRate 2 := by
    norm_num [factorRate]
    linarith [Real.add_one_le_exp 4]
  obtain ⟨s, hs, root⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2)
    (show ContinuousOn factorRate _ by unfold factorRate; fun_prop) ⟨low, high⟩
  have pos := zero_lt_one.trans hs.1
  have continuous : Continuous curvatureFactor := by unfold curvatureFactor; fun_prop
  refine ⟨s, hs, strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous.continuousOn ?_,
    strictMonoOn_of_deriv_pos (convex_Ici _) continuous.continuousOn ?_⟩
  · intro t ht
    rw [interior_Icc, mem_Ioo] at ht
    have slope := rateConvex.slope_strict_mono_adjacent self_mem_Ici
      (mem_Ici.mpr pos.le) ht.1 ht.2
    rw [zero, root, div_lt_div_iff₀ (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)] at slope
    rw [factorDerivative]
    apply mul_neg_of_pos_of_neg (by positivity)
    by_contra! h
    linarith [mul_nonneg pos.le h]
  · intro t ht
    rw [interior_Ici, mem_Ioi] at ht
    have slope := rateConvex.slope_strict_mono_adjacent self_mem_Ici
      (mem_Ici.mpr (pos.trans ht).le) pos ht
    rw [zero, root, sub_self, zero_div, sub_zero] at slope
    rw [factorDerivative]
    exact mul_pos (by positivity) ((div_pos_iff_of_pos_right (sub_pos.mpr ht)).mp slope)

-- The two roots are specified without numerical guesses. There is one
-- on each side of the unique minimum and F(1) is strictly negative.
private theorem factorSigns :
    ∃ r s : ℝ, r ∈ Ioo (0 : ℝ) 1 ∧ s ∈ Ioo (1 : ℝ) 2 ∧
      ∀ t : ℝ, 0 ≤ t →
        (0 < curvatureFactor t ↔ t < r ∨ s < t) ∧
        (curvatureFactor t = 0 ↔ t = r ∨ t = s) ∧
        (curvatureFactor t < 0 ↔ r < t ∧ t < s) := by
  have logPositive : 0 < log 2 := log_pos (by norm_num)
  have left : 0 < curvatureFactor 0 := by
    simpa [curvatureFactor] using pow_pos logPositive 2
  have middle : curvatureFactor 1 < 0 := by
    have lower : 4 < exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
      nlinarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have bound : (exp 2)⁻¹ < 1/4 := by rw [← one_div]; exact one_div_lt_one_div_of_lt (by norm_num) lower
    norm_num [curvatureFactor, exp_neg]
    nlinarith [Real.log_two_lt_d9]
  have right : 0 < curvatureFactor 2 := by
    unfold curvatureFactor
    nlinarith [exp_pos (-(2*2))]
  have continuous : Continuous curvatureFactor := by unfold curvatureFactor; fun_prop
  obtain ⟨r, hr, first⟩ := intermediate_value_Ioo' zero_le_one continuous.continuousOn ⟨middle, left⟩
  obtain ⟨m, hm, down, up⟩ := uniqueMinimum
  have bottom : curvatureFactor m < 0 :=
    (down ⟨zero_le_one, hm.1.le⟩ ⟨(zero_lt_one.trans hm.1).le, le_rfl⟩ hm.1).trans middle
  obtain ⟨s, hs, second⟩ := intermediate_value_Ioo hm.2.le continuous.continuousOn ⟨bottom, right⟩
  have rm := hr.2.trans hm.1
  refine ⟨r, s, hr, ⟨hm.1.trans hs.1, hs.2⟩, ?_⟩
  intro t ht
  rcases le_total t m with before | after
  · have R : r ∈ Icc 0 m := ⟨hr.1.le, rm.le⟩
    have T : t ∈ Icc 0 m := ⟨ht, before⟩
    have p := down.lt_iff_gt R T
    have q := down.lt_iff_gt T R
    have e := down.injOn.eq_iff T R
    rw [first] at p q e
    have ts := before.trans_lt hs.1
    exact ⟨by simpa [ts.not_gt] using p, by simpa [ts.ne] using e, by simpa [ts] using q⟩
  · have S : s ∈ Ici m := hs.1.le
    have T : t ∈ Ici m := after
    have p := up.lt_iff_lt S T
    have q := up.lt_iff_lt T S
    have e := up.injOn.eq_iff T S
    rw [second] at p q e
    have rt := rm.trans_le after
    exact ⟨by simpa [rt.not_gt] using p, by simpa [rt.ne'] using e, by simpa [rt] using q⟩

-- On a single period take the displacement u from the maximum.
-- All remaining arcs are translates, with no values in the gaps.
private theorem phaseCover (t : ℝ) :
    ∃ (u : ℝ) (k : ℤ), |u| ≤ π ∧ t = u + k * (2 * π) := by
  obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico (by positivity : 0 < 2 * π) t (-π)
  rw [mem_Ico, zsmul_eq_mul] at hk
  exact ⟨t - k*(2*π), k, abs_le.mpr ⟨hk.1, by linarith [hk.2]⟩, by ring⟩

def arccosArc (u : ℝ) := arccos (3/2 - cos u)

private def arcHeight (u : ℝ) := 3/2 - cos u
private def arcDenominator (u : ℝ) := √(1 - arcHeight u ^ 2)

private theorem arcPositive {u : ℝ} (inside : |u| < π/3) :
    0 < cos u ∧ 0 < arcHeight u ∧ arcHeight u < 1 ∧ 0 < arcDenominator u := by
  have greater : 1/2 < cos u := by
    rw [← cos_pi_div_three, ← cos_abs u]
    exact strictAntiOn_cos ⟨abs_nonneg _, by linarith [pi_pos]⟩
      ⟨by positivity, by linarith [pi_pos]⟩ inside
  have positive : 0 < arcHeight u := by unfold arcHeight; linarith [cos_le_one u]
  have small : arcHeight u < 1 := by unfold arcHeight; linarith
  exact ⟨by linarith, positive, small, sqrt_pos.mpr (by nlinarith)⟩

private theorem arcDerivative (u : ℝ) : HasDerivAt arcHeight (sin u) u := by
  simpa using! (hasDerivAt_cos u).const_sub (3/2)

private theorem arccosRate {u : ℝ} (inside : |u| < π/3) :
    HasDerivAt arccosArc (-sin u / arcDenominator u) u := by
  obtain ⟨_, positive, small, _⟩ := arcPositive inside
  convert! (hasDerivAt_arccos (by linarith : arcHeight u ≠ -1) small.ne).comp u
    (arcDerivative u) using 1
  unfold arcDenominator
  ring

private theorem arccosCurvature {u : ℝ} (inside : |u| < π/3) :
    deriv (deriv arccosArc) u < 0 := by
  obtain ⟨cosPos, positive, small, rootPos⟩ := arcPositive inside
  have near : deriv arccosArc =ᶠ[𝓝 u] (fun t => -sin t / arcDenominator t) := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds inside)] with t ht
    exact (arccosRate ht).deriv
  have root : HasDerivAt arcDenominator (- (2 * arcHeight u * sin u) /
      (2 * arcDenominator u)) u := by
    simpa using! (((arcDerivative u).pow 2).const_sub 1).sqrt
      (by change 1 - arcHeight u ^ 2 ≠ 0; nlinarith)
  rw [near.deriv_eq]
  change deriv (-sin / arcDenominator) u < 0
  rw [((hasDerivAt_sin u).neg.div root rootPos.ne').deriv]
  apply div_neg_of_neg_of_pos _ (by positivity)
  have nonneg : 0 ≤ -sin u * (-(2 * arcHeight u * sin u) / (2 * arcDenominator u)) := by
    rw [← mul_div_assoc]
    apply div_nonneg _ (by positivity)
    nlinarith [mul_nonneg positive.le (sq_nonneg (sin u))]
  exact sub_neg.mpr ((mul_neg_of_neg_of_pos (neg_neg_of_pos cosPos) rootPos).trans_le nonneg)

-- Near either endpoint, the denominator tends to zero through
-- positive values. Compare the numerator with an arbitrary multiple.
private theorem arccosEnds :
    Tendsto (deriv arccosArc) (𝓝[>] (-(π/3))) atTop ∧
    Tendsto (deriv arccosArc) (𝓝[<] (π/3)) atBot := by
  have continuous : Continuous arcDenominator := by unfold arcDenominator arcHeight; fun_prop
  have zero : arcDenominator (π/3) = 0 := by
    norm_num [arcDenominator, arcHeight, cos_pi_div_three]
  have other : arcDenominator (-(π/3)) = 0 := by
    simpa [arcDenominator, arcHeight] using zero
  have gap : -(π/3) < π/3 := by linarith [pi_pos]
  constructor
  · apply tendsto_atTop.2
    intro r
    have comparison : ∀ᶠ t in 𝓝 (-(π/3)), r * arcDenominator t < -sin t :=
      (continuous_const.mul continuous).continuousAt.eventually_lt
        continuous_sin.neg.continuousAt (by simp [other])
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds gap).filter_mono nhdsWithin_le_nhds,
      comparison.filter_mono nhdsWithin_le_nhds] with t lower upper h
    have inside := abs_lt.mpr (show -(π/3) < t ∧ t < π/3 from ⟨lower, upper⟩)
    rw [(arccosRate inside).deriv, le_div_iff₀ (arcPositive inside).2.2.2]
    exact h.le
  · apply tendsto_atBot.2
    intro r
    have comparison : ∀ᶠ t in 𝓝 (π/3), -sin t < r * arcDenominator t :=
      continuous_sin.neg.continuousAt.eventually_lt
        (continuous_const.mul continuous).continuousAt (by simp [zero])
    filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds gap).filter_mono nhdsWithin_le_nhds,
      comparison.filter_mono nhdsWithin_le_nhds] with t upper lower h
    have inside := abs_lt.mpr (show -(π/3) < t ∧ t < π/3 from ⟨lower, upper⟩)
    rw [(arccosRate inside).deriv, div_le_iff₀ (arcPositive inside).2.2.2]
    exact h.le

structure ArccosStudy : Prop where
  intervals : ∀ (u : ℝ) (k : ℤ), |u| ≤ π →
    let x := π/2 + (u + k * (2 * π))
    (3/2 - sin x ∈ Icc (-1 : ℝ) 1 ↔ |u| ≤ π/3) ∧ arccos (3/2 - sin x) = arccosArc u
  symmetry : ∀ u, arccosArc (-u) = arccosArc u
  center : arccosArc 0 = π/3
  endpoint : arccosArc (π/3) = 0
  interiorPositive : ∀ u, |u| < π/3 → 0 < arccosArc u
  rate : ∀ u, |u| < π/3 →
    HasDerivAt arccosArc (-sin u / √(1 - (3/2 - cos u)^2)) u
  left : StrictMonoOn arccosArc (Icc (-(π/3)) 0)
  right : StrictAntiOn arccosArc (Icc 0 (π/3))
  curvature : ∀ u, |u| < π/3 → deriv (deriv arccosArc) u < 0
  ends : Tendsto (deriv arccosArc) (𝓝[>] (-(π/3))) atTop ∧
    Tendsto (deriv arccosArc) (𝓝[<] (π/3)) atBot

private theorem arccosStudy : ArccosStudy := by
  have continuous : Continuous arccosArc := by unfold arccosArc; fun_prop
  refine ⟨?_, fun u => by simp [arccosArc], ?_, ?_, fun _ h => arccos_pos.mpr
    (arcPositive h).2.2.1, fun _ h => arccosRate h, ?_, ?_,
    fun _ h => arccosCurvature h, arccosEnds⟩
  · intro u k hu x
    have phase : sin x = cos u := by
      simp [x, sin_add, cos_add_int_mul_two_pi]
    rw [exercise_5_4_4_b, phase]
    refine ⟨?_, rfl⟩
    rw [← cos_pi_div_three, ← cos_abs u]
    exact strictAntiOn_cos.le_iff_ge ⟨by positivity, by linarith [pi_pos]⟩ ⟨abs_nonneg _, hu⟩
  · rw [arccosArc, cos_zero, show (3 : ℝ)/2 - 1 = 1/2 by norm_num, ← cos_pi_div_three]
    exact arccos_cos (by positivity) (by linarith [pi_pos])
  · norm_num [arccosArc, cos_pi_div_three]
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous.continuousOn
    intro u hu
    rw [interior_Icc, mem_Ioo] at hu
    have inside : |u| < π/3 := abs_lt.mpr ⟨hu.1, by linarith [hu.2, pi_pos]⟩
    rw [(arccosRate inside).deriv]
    exact div_pos (neg_pos.mpr (sin_neg_of_neg_of_neg_pi_lt hu.2 (by linarith [hu.1, pi_pos])))
      (arcPositive inside).2.2.2
  · apply strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous.continuousOn
    intro u hu
    rw [interior_Icc, mem_Ioo] at hu
    have inside : |u| < π/3 := by rw [abs_of_pos hu.1]; exact hu.2
    rw [(arccosRate inside).deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (sin_pos_of_pos_of_lt_pi hu.1
      (by linarith [hu.2, pi_pos]))) (arcPositive inside).2.2.2

def logArc (u : ℝ) := arctan (logb 2 (cos u))
def logDepth (u : ℝ) := -log (cos u)

private theorem logRate {u : ℝ} (inside : |u| < π/2) :
    HasDerivAt logArc (-log 2 * tan u / ((log 2)^2 + logDepth u ^ 2)) u := by
  have positive := cos_pos_of_mem_Ioo (abs_lt.mp inside)
  have L : 0 < log 2 := log_pos (by norm_num)
  have derivative := ((hasDerivAt_cos u).log positive.ne').div_const (log 2)
  convert! derivative.arctan using 1
  unfold logDepth
  rw [tan_eq_sin_div_cos]
  field_simp

private theorem logCurvature {u : ℝ} (inside : |u| < π/2) :
    deriv (deriv logArc) u = -log 2 * curvatureFactor (logDepth u) /
      (cos u ^ 2 * ((log 2)^2 + logDepth u ^ 2)^2) := by
  have positive := cos_pos_of_mem_Ioo (abs_lt.mp inside)
  have L : 0 < log 2 := log_pos (by norm_num)
  have near : deriv logArc =ᶠ[𝓝 u]
      (fun t => -log 2 * tan t / ((log 2)^2 + logDepth t ^ 2)) := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds inside)] with t ht
    exact (logRate ht).deriv
  have depthRate : HasDerivAt logDepth (tan u) u := by
    simpa [tan_eq_sin_div_cos, neg_div] using! ((hasDerivAt_cos u).log positive.ne').neg
  have derivative := ((hasDerivAt_tan positive.ne').const_mul (-log 2)).div
    ((depthRate.pow 2).const_add ((log 2)^2)) (by simp only [Pi.pow_apply]; positivity)
  have exponential : exp (-(2 * logDepth u)) = cos u ^ 2 := by
    rw [show -(2 * logDepth u) = log (cos u) + log (cos u) by unfold logDepth; ring,
      exp_add, exp_log positive, sq]
  rw [near.deriv_eq]
  apply HasDerivAt.deriv
  convert! derivative using 1
  rw [curvatureFactor, exponential]
  norm_num [tan_eq_sin_div_cos, Pi.pow_apply]
  field_simp
  linear_combination -2 * logDepth u * sin_sq_add_cos_sq u

private theorem logEnd {x : ℝ} (zero : cos x = 0) :
    Tendsto logArc (𝓝[Ioo (-(π/2)) (π/2)] x) (𝓝 (-(π/2))) := by
  have positive : Tendsto cos (𝓝[Ioo (-(π/2)) (π/2)] x) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [zero] using (continuous_cos.tendsto x).mono_left
        (nhdsWithin_le_nhds : 𝓝[Ioo (-(π/2)) (π/2)] x ≤ 𝓝 x)
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact cos_pos_of_mem_Ioo hu
  exact (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    ((tendsto_log_nhdsGT_zero.comp positive).atBot_div_const (log_pos (by norm_num : (1 : ℝ) < 2)))

structure LogCosineStudy : Prop where
  intervals : ∀ (u : ℝ) (k : ℤ), |u| ≤ π →
    let x := 2 * (k : ℝ) + u/π - 1/4
    (0 < cos (π*x + π/4) ↔ |u| < π/2) ∧ arctan (logb 2 (cos (π*x + π/4))) = logArc u
  symmetry : ∀ u, logArc (-u) = logArc u
  center : logArc 0 = 0
  left : StrictMonoOn logArc (Ioc (-(π/2)) 0)
  right : StrictAntiOn logArc (Ico 0 (π/2))
  ends : ∀ u, |u| = π/2 → Tendsto logArc (𝓝[Ioo (-(π/2)) (π/2)] u) (𝓝 (-(π/2)))
  rate : ∀ u, |u| < π/2 →
    HasDerivAt logArc (-log 2 * tan u / ((log 2)^2 + logDepth u ^ 2)) u
  depth : StrictMonoOn logDepth (Ico 0 (π/2)) ∧
    ∀ t, 0 ≤ t → arccos (exp (-t)) ∈ Ico 0 (π/2) ∧ logDepth (arccos (exp (-t))) = t
  curvature : ∃ r s : ℝ, r ∈ Ioo (0 : ℝ) 1 ∧ s ∈ Ioo (1 : ℝ) 2 ∧
    ∀ u, |u| < π/2 →
      (deriv (deriv logArc) u < 0 ↔ logDepth u < r ∨ s < logDepth u) ∧
      (deriv (deriv logArc) u = 0 ↔ logDepth u = r ∨ logDepth u = s) ∧
      (0 < deriv (deriv logArc) u ↔ r < logDepth u ∧ logDepth u < s)

private theorem logStudy : LogCosineStudy := by
  have L : 0 < log 2 := log_pos (by norm_num)
  have increasing : StrictMonoOn logDepth (Ico 0 (π/2)) := by
    intro u hu v hv uv
    have positive := cos_pos_of_mem_Ioo (show v ∈ Ioo (-(π/2)) (π/2) from
      ⟨by linarith [hv.1, pi_pos], hv.2⟩)
    have decreases := strictAntiOn_cos ⟨hu.1, by linarith [hu.2, pi_pos]⟩
      ⟨hv.1, by linarith [hv.2, pi_pos]⟩ uv
    exact neg_lt_neg (log_lt_log positive decreases)
  have down : StrictAntiOn logArc (Ico 0 (π/2)) := by
    intro u hu v hv uv
    have smaller : log (cos v) < log (cos u) := neg_lt_neg_iff.mp (increasing hu hv uv)
    exact arctan_strictMono (div_lt_div_of_pos_right smaller L)
  have even (u) : logArc (-u) = logArc u := by simp [logArc]
  refine ⟨?_, even, by simp [logArc, logb_one], ?_, down, ?_, fun _ => logRate, ⟨increasing, ?_⟩, ?_⟩
  · intro u k hu x
    have phase : cos (π*x + π/4) = cos u := by
      rw [show π*x + π/4 = u + k * (2*π) by unfold x; field_simp; ring, cos_add_int_mul_two_pi]
    rw [phase]
    refine ⟨?_, rfl⟩
    rw [← cos_pi_div_two, ← cos_abs u]
    exact strictAntiOn_cos.lt_iff_gt ⟨pi_div_two_pos.le, by linarith [pi_pos]⟩ ⟨abs_nonneg _, hu⟩
  · intro u hu v hv uv
    rw [← even u, ← even v]
    exact down ⟨by linarith [hv.2], by linarith [hv.1]⟩
      ⟨by linarith [hu.2], by linarith [hu.1]⟩ (neg_lt_neg uv)
  · intro u hu
    exact logEnd (by rw [← cos_abs u, hu, cos_pi_div_two])
  · intro t ht
    refine ⟨⟨arccos_nonneg _, arccos_lt_pi_div_two.mpr (exp_pos _)⟩, ?_⟩
    rw [logDepth, cos_arccos (by linarith [exp_pos (-t)])
      (exp_le_one_iff.mpr (neg_nonpos.mpr ht)), log_exp, neg_neg]
  · obtain ⟨r, s, hr, hs, sign⟩ := factorSigns
    refine ⟨r, s, hr, hs, fun u hu => ?_⟩
    have positive := cos_pos_of_mem_Ioo (abs_lt.mp hu)
    have nonneg : 0 ≤ logDepth u := neg_nonneg.mpr (log_nonpos positive.le (cos_le_one _))
    have denominator : 0 < cos u ^ 2 * ((log 2)^2 + logDepth u ^ 2)^2 := by positivity
    rw [logCurvature hu, neg_mul, neg_div, neg_lt_zero, neg_eq_zero, neg_pos,
      div_pos_iff_of_pos_right denominator, mul_pos_iff_of_pos_left L,
      div_eq_zero_iff, mul_eq_zero, div_neg_iff]
    simp only [L.ne', denominator.ne', denominator, denominator.not_gt,
      false_or, or_false, and_false, and_true]
    rw [mul_neg_iff]
    simp only [L, L.not_gt, true_and, false_and, or_false]
    exact sign _ nonneg

private theorem logGraph (x y : ℝ) :
    (0 < cos (π*x + π/4) ∧ y = arctan (logb 2 (cos (π*x + π/4)))) ↔
    ∃ (u : ℝ) (k : ℤ), |u| < π/2 ∧ x = 2 * (k : ℝ) + u/π - 1/4 ∧ y = logArc u := by
  constructor
  · rintro ⟨valid, rfl⟩
    obtain ⟨u, k, bound, phase⟩ := phaseCover (π*x + π/4)
    have position : x = 2 * (k : ℝ) + u/π - 1/4 := by field_simp; linarith
    obtain ⟨domain, value⟩ := logStudy.intervals u k bound
    rw [position] at valid ⊢
    exact ⟨u, k, domain.mp valid, rfl, value⟩
  · rintro ⟨u, k, inside, rfl, rfl⟩
    obtain ⟨domain, value⟩ := logStudy.intervals u k (by linarith [pi_pos])
    exact ⟨domain.mpr inside, value.symm⟩

private theorem shiftedGraph (x y : ℝ) :
    (3/2 - sin x ∈ Icc (-1 : ℝ) 1 ∧ y = arccos (3/2 - sin x)) ↔
    ∃ (u : ℝ) (k : ℤ), |u| ≤ π/3 ∧ x = π/2 + (u + k * (2 * π)) ∧ y = arccosArc u := by
  constructor
  · rintro ⟨valid, rfl⟩
    obtain ⟨u, k, bound, phase⟩ := phaseCover (x - π/2)
    have position : x = π/2 + (u + k * (2 * π)) := by linarith
    obtain ⟨domain, value⟩ := arccosStudy.intervals u k bound
    rw [position] at valid ⊢
    exact ⟨u, k, domain.mp valid, rfl, value⟩
  · rintro ⟨u, k, inside, rfl, rfl⟩
    obtain ⟨domain, value⟩ := arccosStudy.intervals u k (by linarith [pi_pos])
    exact ⟨domain.mpr inside, value.symm⟩

-- PDF 281:29–36, printed p. 260. Apply phaseCover to πx+π/4
-- in (a), and to x−π/2 in (b). Each positive affine change of
-- variable preserves the signs of the first and second derivatives.
theorem p281_l29 :
    (∀ x y : ℝ, (0 < cos (π*x + π/4) ∧ y = arctan (logb 2 (cos (π*x + π/4)))) ↔
      ∃ (u : ℝ) (k : ℤ), |u| < π/2 ∧ x = 2 * (k : ℝ) + u/π - 1/4 ∧ y = logArc u) ∧
    (∀ x y : ℝ, (3/2 - sin x ∈ Icc (-1 : ℝ) 1 ∧ y = arccos (3/2 - sin x)) ↔
      ∃ (u : ℝ) (k : ℤ), |u| ≤ π/3 ∧ x = π/2 + (u + k * (2 * π)) ∧ y = arccosArc u) ∧
    LogCosineStudy ∧ ArccosStudy ∧ CubicGraphStudy :=
  ⟨logGraph, shiftedGraph, logStudy, arccosStudy, cubicStudy⟩

abbrev ThreeGraphStudies := p281_l29

end
end Zorich.MathematicalAnalysis1.Chapter05
