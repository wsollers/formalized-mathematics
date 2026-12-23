import Zorich.MathematicalAnalysis1.Chapter05.NaturalProblems
import Zorich.MathematicalAnalysis1.Chapter05.ComplexProblems
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Real Set Filter Topology
open scoped RealInnerProductSpace

/-- The attractive Newton equation from §5.6 Problem 7(b), in physical time. -/
structure KeplerMotion (μ : ℝ) (w v : ℝ → ℂ) : Prop where
  gravity : 0 < μ
  regular : ∀ t, w t ≠ 0
  speed : ∀ t, HasDerivAt w (v t) t
  acceleration : ∀ t, HasDerivAt v ((-μ / ‖w t‖^3 : ℝ) • w t) t

namespace KeplerMotion
variable {μ R : ℝ} {w v : ℝ → ℂ}

private lemma ontoClock {f g : ℝ → ℝ} {c : ℝ} (positive : 0 < c)
    (rate : ∀ t, HasDerivAt f (g t) t) (lower : ∀ t, c ≤ g t) :
    Function.Surjective f := by
  have smooth : Differentiable ℝ f := fun t => (rate t).differentiableAt
  have growth := mul_sub_le_image_sub_of_le_deriv smooth
    (fun t => (lower t).trans_eq (rate t).deriv.symm)
  intro y
  let T := |y - f 0| / c
  have pos : 0 ≤ T := by unfold T; positivity
  have span : c * T = |y - f 0| := mul_div_cancel₀ _ positive.ne'
  have between : y ∈ Icc (f (-T)) (f T) := by
    constructor
    · linarith [growth (neg_nonpos.mpr pos), neg_le_abs (y - f 0)]
    · linarith [growth pos, le_abs_self (y - f 0)]
  obtain ⟨t, _, value⟩ := intermediate_value_Icc (show -T ≤ T by linarith)
    smooth.continuous.continuousOn between
  exact ⟨t, value⟩

private lemma energy (motion : KeplerMotion μ w v) (t : ℝ) :
    ‖v t‖^2 - 2*μ / ‖w t‖ = ‖v 0‖^2 - 2*μ / ‖w 0‖ := by
  refine invariant (fun s => ‖v s‖^2 - 2*μ / ‖w s‖) ?_ t 0
  intro s
  have away := norm_ne_zero_iff.mpr (motion.regular s)
  have radius : HasDerivAt (fun u => ‖w u‖) (⟪w s, v s⟫ / ‖w s‖) s := by
    simpa [Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ (two_ne_zero : (2:ℝ) ≠ 0)]
      using (motion.speed s).norm_sq.sqrt (pow_ne_zero 2 away)
  convert! (motion.acceleration s).norm_sq.sub
    ((hasDerivAt_const s (2*μ)).div radius away) using 1
  rw [real_inner_smul_right, real_inner_comm (v s) (w s)]
  field_simp
  ring

-- If the energy were nonnegative, the radial product would grow at least
-- linearly, although its square is bounded by r² times the squared speed.
private lemma negativeEnergy (motion : KeplerMotion μ w v) (positive : 0 < R)
    (bounded : ∀ t, ‖w t‖ ≤ R) : ‖v 0‖^2 - 2*μ / ‖w 0‖ < 0 := by
  let E := ‖v 0‖^2 - 2*μ / ‖w 0‖
  by_contra! nonnegative
  change 0 ≤ E at nonnegative
  have rate (t) : HasDerivAt (fun s => ⟪w s, v s⟫) (E + μ / ‖w t‖) t := by
    have away := norm_ne_zero_iff.mpr (motion.regular t)
    convert! (motion.speed t).inner ℝ (motion.acceleration t) using 1
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    unfold E
    rw [← motion.energy t]
    field_simp
    ring
  have onto := ontoClock (div_pos motion.gravity positive) rate (fun t =>
    (div_le_div_of_nonneg_left motion.gravity.le (norm_pos_iff.mpr (motion.regular t))
      (bounded t)).trans (le_add_of_nonneg_left nonnegative))
  obtain ⟨t, large⟩ := onto (E * R^2 + 2*μ*R + 1)
  have bound : (‖w t‖ * ‖v t‖)^2 ≤ E * R^2 + 2*μ*R := by
    calc
      _ = E * ‖w t‖^2 + 2*μ*‖w t‖ := by
        unfold E
        rw [← motion.energy t]
        have away := norm_ne_zero_iff.mpr (motion.regular t)
        field_simp
        ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (bounded t) _) nonnegative)
        (mul_le_mul_of_nonneg_left (bounded t) (by have := motion.gravity; positivity))
  nlinarith [real_inner_le_norm (w t) (v t), sq_nonneg (‖w t‖ * ‖v t‖ - 1/2)]

private lemma complexInvariant (f : ℝ → ℂ) (rate : ∀ t, HasDerivAt f 0 t) (t : ℝ) :
    f t = f 0 :=
  is_const_of_deriv_eq_zero (fun u => (rate u).differentiableAt) (fun u => (rate u).deriv) t 0

-- Integrating half the logarithmic derivative continues one choice of
-- square root along the motion, even across the cut of the principal root.
private lemma liftOrbit (motion : KeplerMotion μ w v) :
    ∃ z : ℝ → ℂ, (∀ t, z t ^ 2 = w t) ∧
      ∀ t, HasDerivAt z (z t * (v t / (2 * w t))) t := by
  let f := fun t => v t / (2 * w t)
  have continuous : Continuous f :=
    (continuous_iff_continuousAt.mpr fun t => (motion.acceleration t).continuousAt).div
      (continuous_const.mul (continuous_iff_continuousAt.mpr fun t =>
        (motion.speed t).continuousAt)) (fun t => mul_ne_zero two_ne_zero (motion.regular t))
  obtain ⟨z₀, initial⟩ : ∃ u : ℂ, u^2 = w 0 := ⟨_, p287_l29 2 (by decide) (motion.regular 0) 0⟩
  let z := fun t => z₀ * Complex.exp (∫ s in (0:ℝ)..t, f s)
  have rate (t) : HasDerivAt z (z t * f t) t := by
    have integral : HasDerivAt (fun u => ∫ s in (0:ℝ)..u, f s) (f t) t :=
      intervalIntegral.integral_hasDerivAt_right (continuous.intervalIntegrable _ _)
        continuous.aestronglyMeasurable.stronglyMeasurableAtFilter continuous.continuousAt
    simpa only [z, mul_assoc, mul_comm, mul_left_comm] using integral.cexp.const_mul z₀
  refine ⟨z, ?_, rate⟩
  intro t
  have fixed : z t * z t / w t = z 0 * z 0 / w 0 := by
    refine complexInvariant (fun u => z u * z u / w u) ?_ t
    intro u
    have away := motion.regular u
    convert! ((rate u).mul (rate u)).fun_div (motion.speed u) away using 1
    simp only [f, Pi.mul_apply]
    field_simp
    ring
  have origin : z 0 = z₀ := by simp [z]
  rw [origin, ← sq, ← sq, initial, div_self (motion.regular 0)] at fixed
  exact (div_eq_one_iff_eq (motion.regular t)).mp fixed

private lemma radiusSquare (z : ℂ) : (↑(‖z‖^2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

-- Reverse the time change in part (b). The scale κ normalizes the
-- oscillator frequency to one, with κ² equal to minus twice the energy.
private lemma liftRates (motion : KeplerMotion μ w v) {κ : ℝ} (positive : 0 < κ)
    (binding : ∀ t, ‖v t‖^2 + κ^2 = 2*μ / ‖w t‖)
    {z : ℝ → ℂ} (square : ∀ t, z t ^ 2 = w t)
    (rate : ∀ t, HasDerivAt z (z t * (v t / (2 * w t))) t) :
    let q := fun t => v t * star (z t) / (κ : ℂ)
    let frequency := fun t => κ / (2 * ‖w t‖)
    ∀ t, HasDerivAt z (↑(frequency t) * q t) t ∧
      HasDerivAt q (-(↑(frequency t) * z t)) t := by
  intro q frequency t
  have scale := Complex.ofReal_ne_zero.mpr positive.ne'
  have away : z t ≠ 0 := by
    intro collision
    apply motion.regular t
    rw [← square t, collision, zero_pow (by decide : 2 ≠ 0)]
  have conjugate := star_ne_zero.mpr away
  have radius : (↑‖w t‖ : ℂ) = z t * star (z t) := by
    rw [← square t, norm_pow, radiusSquare]
  have first : HasDerivAt z (v t / (2*z t)) t := by
    convert! rate t using 1
    rw [← square t]
    field_simp
  constructor
  · convert! first using 1
    unfold frequency q
    push_cast
    rw [radius]
    field_simp
  have balance : v t * star (v t) + (κ : ℂ)^2 =
      2 * (μ : ℂ) / (z t * star (z t)) := by
    rw [← radius, ← radiusSquare]
    exact_mod_cast binding t
  convert! ((motion.acceleration t).mul first.star).div_const (κ : ℂ) using 1
  unfold frequency
  rw [Complex.real_smul, star_div₀, star_mul, star_ofNat]
  push_cast
  rw [radius, ← square t]
  field_simp at balance ⊢
  linear_combination -balance

private lemma harmonicLift (motion : KeplerMotion μ w v) (positive : 0 < R)
    (bounded : ∀ t, ‖w t‖ ≤ R) :
    ∃ a b : ℂ, range w = range (fun t => harmonicPoint a b t ^ 2) := by
  let κ := √(-(‖v 0‖^2 - 2*μ / ‖w 0‖))
  have scale : 0 < κ := Real.sqrt_pos.mpr (neg_pos.mpr (motion.negativeEnergy positive bounded))
  have binding (t) : ‖v t‖^2 + κ^2 = 2*μ / ‖w t‖ := by
    unfold κ
    rw [Real.sq_sqrt (neg_nonneg.mpr (motion.negativeEnergy positive bounded).le)]
    linarith [motion.energy t]
  obtain ⟨z, square, speed⟩ := motion.liftOrbit
  let q := fun t => v t * star (z t) / (κ : ℂ)
  let frequency := fun t => κ / (2 * ‖w t‖)
  have rates (t) : HasDerivAt z (↑(frequency t) * q t) t ∧
      HasDerivAt q (-(↑(frequency t) * z t)) t :=
    motion.liftRates scale binding square speed t
  let phase := fun t => ∫ s in (0:ℝ)..t, frequency s
  have clock (t) : HasDerivAt phase (frequency t) t := by
    have continuous : Continuous frequency :=
      continuous_const.div (continuous_const.mul
        (continuous_iff_continuousAt.mpr fun u => (motion.speed u).continuousAt.norm))
        (fun u => mul_ne_zero two_ne_zero (norm_ne_zero_iff.mpr (motion.regular u)))
    exact intervalIntegral.integral_hasDerivAt_right (continuous.intervalIntegrable _ _)
      continuous.aestronglyMeasurable.stronglyMeasurableAtFilter continuous.continuousAt
  have onto := ontoClock (div_pos scale (mul_pos (by norm_num : (0:ℝ) < 2) positive))
    clock (fun t => div_le_div_of_nonneg_left scale.le
      (mul_pos (by norm_num) (norm_pos_iff.mpr (motion.regular t)))
      (mul_le_mul_of_nonneg_left (bounded t) (by norm_num)))
  -- Undo the rotation of the position-velocity pair. Both resulting
  -- coordinates are fixed, so the initial data determine the entire lift.
  have first (t) : z t * ↑(cos (phase t)) - q t * ↑(sin (phase t)) = z 0 := by
    have fixed := complexInvariant
      (fun u => z u * ↑(cos (phase u)) - q u * ↑(sin (phase u))) (by
        intro u
        convert! (((rates u).1.mul (clock u).cos.ofReal_comp).sub
          ((rates u).2.mul (clock u).sin.ofReal_comp)) using 1
        push_cast
        ring) t
    simpa [phase] using fixed
  have second (t) : z t * ↑(sin (phase t)) + q t * ↑(cos (phase t)) = q 0 := by
    have fixed := complexInvariant
      (fun u => z u * ↑(sin (phase u)) + q u * ↑(cos (phase u))) (by
        intro u
        convert! (((rates u).1.mul (clock u).sin.ofReal_comp).add
          ((rates u).2.mul (clock u).cos.ofReal_comp)) using 1
        push_cast
        ring) t
    simpa [phase] using fixed
  have orbit (t) : harmonicPoint (z 0) (q 0) (phase t) ^ 2 = w t := by
    have unit : (↑(sin (phase t)) : ℂ)^2 + (↑(cos (phase t)) : ℂ)^2 = 1 := by
      exact_mod_cast sin_sq_add_cos_sq (phase t)
    rw [← square t]
    congr 1
    unfold harmonicPoint
    rw [← first t, ← second t]
    linear_combination z t * unit
  refine ⟨z 0, q 0, ?_⟩
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨phase t, orbit t⟩
  rintro ⟨angle, rfl⟩
  obtain ⟨t, rfl⟩ := onto angle
  exact ⟨t, (orbit t).symm⟩

private def area (a b : ℂ) : ℝ := a.re*b.im - a.im*b.re

private lemma independent {a b : ℂ} (regular : ∀ t, harmonicPoint a b t ≠ 0) :
    area a b ≠ 0 := by
  have start : a ≠ 0 := by simpa [harmonicPoint] using regular 0
  intro parallel
  have realRatio : (b / a).im = 0 := by
    rw [Complex.div_im, ← sub_div, show b.im*a.re - b.re*a.im = 0 by
      unfold area at parallel
      linarith, zero_div]
  have ratio : b / a = ↑(b / a).re := Complex.ext rfl realRatio
  obtain ⟨endpoint, segment⟩ := (p326_l24 a b).2.mpr
    ⟨a, 1, (b / a).re, by simp, by rw [← ratio, mul_div_cancel₀ _ start]⟩
  have hit : 0 ∈ range (harmonicPoint a b) := by
    rw [segment]
    exact ⟨0, by norm_num, by simp⟩
  obtain ⟨t, zero⟩ := hit
  exact regular t zero

-- On the lifted ellipse, the coordinates relative to a, b are a cosine
-- and a sine. The squared focal equation gives their unit-circle equation
-- after multiplication by the square of the determinant.
private lemma recoverAngle {a b z : ℂ} (basis : area a b ≠ 0)
    (focal : ‖z^2‖ + ‖z^2 - (a^2 + b^2)‖ = ‖a‖^2 + ‖b‖^2) :
    z ∈ range (harmonicPoint a b) := by
  have circle : area z b ^ 2 + area a z ^ 2 = area a b ^ 2 := by
    rw [norm_pow] at focal
    have squared := congrArg (fun r : ℝ => r^2) (eq_sub_of_add_eq' focal)
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at squared
    simp only [area, sq,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im] at squared ⊢
    linear_combination squared / 4
  let pair : ℂ := ⟨area z b / area a b, area a z / area a b⟩
  have unit : ‖pair‖ = 1 := by
    have squared : ‖pair‖^2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      change area z b / area a b * (area z b / area a b) +
        area a z / area a b * (area a z / area a b) = 1
      rw [← sq, ← sq, div_pow, div_pow, ← add_div, circle, div_self (pow_ne_zero _ basis)]
    nlinarith [norm_nonneg pair]
  have nonzero : pair ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; norm_num)
  refine ⟨pair.arg, ?_⟩
  rw [harmonicPoint, Complex.cos_arg nonzero, Complex.sin_arg, unit, div_one, div_one]
  apply Complex.ext <;> simp [pair] <;> field_simp <;> unfold area <;> ring

private lemma focalSum (a b : ℂ) (t : ℝ) :
    ‖harmonicPoint a b t ^ 2‖ + ‖harmonicPoint a b t ^ 2 - (a^2 + b^2)‖ =
      ‖a‖^2 + ‖b‖^2 := by
  have square : harmonicPoint a b t ^ 2 - (a^2 + b^2) = -(harmonicPoint b (-a) t ^ 2) := by
    have unit : (↑(sin t) : ℂ)^2 + (↑(cos t) : ℂ)^2 = 1 := by
      exact_mod_cast sin_sq_add_cos_sq t
    unfold harmonicPoint
    linear_combination (a^2 + b^2) * unit
  rw [square, norm_neg, norm_pow, norm_pow]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, harmonicPoint,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.neg_re, Complex.neg_im]
  linear_combination (a.re^2 + a.im^2 + b.re^2 + b.im^2) * sin_sq_add_cos_sq t

private lemma squareRoot (p : ℂ) : ∃ z : ℂ, z^2 = p := by
  by_cases zero : p = 0
  · exact ⟨0, by simp [zero]⟩
  exact ⟨_, p287_l29 2 (by decide) zero 0⟩

private lemma ellipse (motion : KeplerMotion μ w v) (positive : 0 < R)
    (bounded : ∀ t, ‖w t‖ ≤ R) :
    ∃ (focus : ℂ) (length : ℝ), ‖focus‖ < length ∧
      range w = {p | ‖p‖ + ‖p - focus‖ = length} := by
  obtain ⟨a, b, orbit⟩ := motion.harmonicLift positive bounded
  have missing : 0 ∉ range w := by
    rintro ⟨t, collision⟩
    exact motion.regular t collision
  have regular (t) : harmonicPoint a b t ≠ 0 := by
    intro collision
    apply missing
    rw [orbit]
    exact ⟨t, by simp [collision]⟩
  obtain ⟨c, focus⟩ := squareRoot (a^2 + b^2)
  let length := ‖a‖^2 + ‖b‖^2
  -- Problem 8(c) of §5.5 relates the two sums of distances. This
  -- identifies the centered ellipse before we take its image by squaring.
  have centered (z : ℂ) : z ∈ range (harmonicPoint a b) ↔
      (‖z-c‖ + ‖z+c‖)^2 / 2 - ‖c‖^2 = length := by
    rw [← exercise_5_5_8_c, focus]
    constructor
    · rintro ⟨t, rfl⟩
      exact focalSum a b t
    exact recoverAngle (independent regular)
  have locus : range w = {p | ‖p‖ + ‖p - c^2‖ = length} := by
    rw [orbit]
    ext p
    constructor
    · rintro ⟨t, rfl⟩
      exact (exercise_5_5_8_c _ c).trans ((centered _).mp (mem_range_self t))
    intro onEllipse
    obtain ⟨z, rfl⟩ := squareRoot p
    obtain ⟨t, rfl⟩ := (centered z).mpr ((exercise_5_5_8_c z c).symm.trans onEllipse)
    exact ⟨t, rfl⟩
  refine ⟨c^2, length, ?_, locus⟩
  have bound : ‖c^2‖ ≤ length := by
    rw [focus]
    exact (norm_add_le (a^2) (b^2)).trans_eq (by unfold length; rw [norm_pow, norm_pow])
  apply bound.lt_of_ne
  intro collapsed
  apply missing
  rw [locus]
  simp [collapsed]

-- Squaring a straight line in place of the oscillator gives a parabola.
-- Its physical clock is the integral of the squared distance 1 + u².
private lemma parabola :
    ∃ w v : ℝ → ℂ, KeplerMotion 2 w v ∧ ∀ R : ℝ, ∃ t, R < ‖w t‖ := by
  let time := fun u : ℝ => u + u^3 / 3
  have rate (u) : HasDerivAt time (1 + u^2) u := by
    convert! (hasDerivAt_id' u).add ((hasDerivAt_pow 3 u).div_const 3) using 1
    norm_num
  have increasing : StrictMono time := strictMono_of_deriv_pos fun u => by
    rw [(rate u).deriv]
    positivity
  have onto := ontoClock (by norm_num : (0:ℝ) < 1) rate
    (fun u => le_add_of_nonneg_right (sq_nonneg _))
  let clock := increasing.orderIsoOfSurjective time onto
  let u : ℝ → ℝ := clock.symm
  let r := fun t => 1 + u t ^ 2
  have positive (t) : 0 < r t := by unfold r; positivity
  have inverse (t) : HasDerivAt u (r t)⁻¹ t :=
    HasDerivAt.of_local_left_inverse clock.symm.continuous.continuousAt
      (rate (u t)) (positive t).ne' (Eventually.of_forall clock.apply_symm_apply)
  let z := fun t => 1 + (u t : ℂ) * Complex.I
  let path := fun t => z t ^ 2
  let velocity := fun t => 2 * Complex.I * z t / (r t : ℂ)
  have radius (t) : ‖path t‖ = r t := by
    rw [show path t = z t^2 from rfl, norm_pow, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, z, r, sq]
  have lift (t) : HasDerivAt z (↑((r t)⁻¹) * Complex.I) t :=
    ((inverse t).ofReal_comp.mul_const Complex.I).const_add 1
  refine ⟨path, velocity, ⟨by norm_num, ?_, ?_, ?_⟩, ?_⟩
  · intro t
    exact norm_pos_iff.mp ((positive t).trans_eq (radius t).symm)
  · intro t
    have away := Complex.ofReal_ne_zero.mpr (positive t).ne'
    unfold path
    simp only [sq]
    convert! (lift t).mul (lift t) using 1
    unfold velocity
    push_cast
    field_simp
    ring
  · intro t
    have away := Complex.ofReal_ne_zero.mpr (positive t).ne'
    have radial : HasDerivAt r (2*u t*(r t)⁻¹) t := by
      convert! ((inverse t).pow 2).const_add 1 using 1
      norm_num
    convert! (((lift t).const_mul (2 * Complex.I)).fun_div radial.ofReal_comp away) using 1
    rw [radius, Complex.real_smul]
    push_cast
    field_simp
    unfold path z r
    push_cast
    linear_combination -Complex.I_sq
  · intro R
    obtain ⟨t, atValue⟩ := clock.symm.surjective R
    refine ⟨t, ?_⟩
    rw [radius]
    change R < 1 + clock.symm t ^ 2
    rw [atValue]
    nlinarith [sq_nonneg (R - 1/2)]

end KeplerMotion

-- 326:36-37 open exercise exercise_5_6_7_c | The inverse-square equation alone admits unbounded motions.

-- 326:36-37 counterexample ParabolicEscape | A global regular solution whose distances exceed every bound.
theorem exercise_5_6_7_c_obstruction :
    ∃ w v : ℝ → ℂ, KeplerMotion 2 w v ∧ (∀ R : ℝ, ∃ t, R < ‖w t‖) ∧
      ¬ ∃ (focus : ℂ) (length : ℝ), ∀ t, ‖w t‖ + ‖w t - focus‖ = length := by
  obtain ⟨w, v, motion, escape⟩ := KeplerMotion.parabola
  refine ⟨w, v, motion, escape, ?_⟩
  rintro ⟨focus, length, focal⟩
  obtain ⟨t, beyond⟩ := escape length
  linarith [focal t, norm_nonneg (w t - focus)]

-- 326:36-37 correction PlanetaryEllipse | A bounded complete noncollision trajectory traces the whole ellipse.
theorem exercise_5_6_7_c_corrected {μ : ℝ} {w v : ℝ → ℂ} (motion : KeplerMotion μ w v) :
    (∃ R : ℝ, ∀ t, ‖w t‖ ≤ R) ↔
      ∃ (focus : ℂ) (length : ℝ), ‖focus‖ < length ∧
        range w = {p | ‖p‖ + ‖p - focus‖ = length} := by
  constructor
  · rintro ⟨R, bounded⟩
    exact motion.ellipse ((norm_pos_iff.mpr (motion.regular 0)).trans_le (bounded 0)) bounded
  rintro ⟨focus, length, _, locus⟩
  refine ⟨length, fun t => ?_⟩
  have onEllipse : w t ∈ range w := mem_range_self t
  rw [locus] at onEllipse
  exact (le_add_of_nonneg_right (norm_nonneg (w t - focus))).trans_eq onEllipse

abbrev ParabolicEscape := @exercise_5_6_7_c_obstruction
abbrev PlanetaryEllipse := @exercise_5_6_7_c_corrected

end
end Zorich.MathematicalAnalysis1.Chapter05
