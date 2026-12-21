import Zorich.MathematicalAnalysis1.Chapter08.Normals
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace Zorich.MathematicalAnalysis1.Chapter08
noncomputable section
open Chapter07 Set Filter Topology Metric Module Real
open scoped RealInnerProductSpace ContDiff
variable {n : ℕ}

-- 562:4-12 The levels xy=c are rectangular hyperbolas or the axes; on the circle the sharp bounds ±1/2 occur on y=±x respectively.
theorem exercise_8_7_6 (x y c : ℝ) (h : x^2+y^2=1) : (x*y=c ↔ (x=0 ∧ c=0) ∨ (x≠0 ∧ y=c/x)) ∧
    -(1/2)≤x*y ∧ x*y≤1/2 ∧ (x*y=1/2 ↔ y=x) ∧ (x*y= -(1/2) ↔ y= -x) := by
  refine ⟨?_,by nlinarith [sq_nonneg (x+y)],by nlinarith [sq_nonneg (x-y)],?_,?_⟩
  · by_cases e : x=0 <;> simp [e,eq_div_iff,mul_comm,eq_comm]
  · constructor
    · intro k;linarith [sq_eq_zero_iff.mp (show (x-y)^2=0 by nlinarith)]
    · intro e;subst y;nlinarith
  · constructor
    · intro k;linarith [sq_eq_zero_iff.mp (show (x+y)^2=0 by nlinarith)]
    · intro e;subst y;nlinarith

-- 562:11-12 Rotation through t supplies a feasible curve; its derivative excludes every other local extremum.
theorem exercise_8_7_6_stationary (x y : ℝ) (h : x^2+y^2=1) (k : IsLocalExtrOn (fun p : ℝ × ℝ => p.1*p.2) {p | p.1^2+p.2^2=1} (x,y)) :
    y=x ∨ y= -x := by
  let u := fun t => x*cos t-y*sin t
  let v := fun t => x*sin t+y*cos t
  have a : HasDerivAt u (-y) 0 := by simpa [u,Pi.sub_def] using ((hasDerivAt_cos 0).const_mul x).sub ((hasDerivAt_sin 0).const_mul y)
  have b : HasDerivAt v x 0 := by simpa [v,Pi.add_def] using ((hasDerivAt_sin 0).const_mul x).add ((hasDerivAt_cos 0).const_mul y)
  have z : Tendsto (fun t => (u t,v t)) (𝓝 0) (𝓝[{p : ℝ × ℝ | p.1^2+p.2^2=1}] (x,y)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa [u,v] using (a.prodMk b).continuousAt.tendsto,Eventually.of_forall fun t => ?_⟩
    change u t^2+v t^2=1;unfold u v;linear_combination (x^2+y^2)*sin_sq_add_cos_sq t + h
  have e : IsLocalExtr (fun t => u t*v t) 0 := by
    rcases k with k|k
    · left;simpa [IsMinFilter,IsMaxFilter,u,v] using z.eventually k
    · right;simpa [IsMinFilter,IsMaxFilter,u,v] using z.eventually k
  have q := e.hasDerivAt_eq_zero (a.mul b);simp [u,v] at q
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (by nlinarith : y^2=x^2)

-- 562:13-22 At the origin totalized inversion gives the same zero as the specified separate branch of the oscillatory perturbation.
def exercise_8_7_7 (x : ℝ) := exp (-(x⁻¹)^2)*sin (x⁻¹)

section SmoothOscillation
open Polynomial

private def gaussianWeight (p : ℝ[X]) (x : ℝ) :=
  p.eval (x^2)⁻¹ * expNegInvGlue (x^2)

private def nextWeight (p : ℝ[X]) := X^2 * (p - Polynomial.derivative p)

private lemma gaussianWeightRate (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (gaussianWeight p) (2*x*gaussianWeight (nextWeight p) x) x := by
  have rate := (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p (x^2)).comp x
    ((hasDerivAt_id' x).pow 2)
  change HasDerivAt (fun y => p.eval (y^2)⁻¹ * expNegInvGlue (y^2)) _ x
  simpa [gaussianWeight, nextWeight, Function.comp_def, Pi.pow_apply, mul_assoc,
    mul_left_comm, mul_comm] using rate

-- A phase shift keeps the cosine produced by differentiation in the same family.
private def weightedWave (p : ℝ[X]) (phase x : ℝ) :=
  gaussianWeight p x * sin (x⁻¹ + phase)

private lemma weightedWaveRate (p : ℝ[X]) (phase x : ℝ) :
    HasDerivAt (weightedWave p phase)
      (2*x*weightedWave (nextWeight p) phase x - weightedWave (X*p) (phase+π/2) x) x := by
  by_cases center : x = 0
  · subst x
    have zeroWeight (q : ℝ[X]) : gaussianWeight q 0 = 0 := by
      simp [gaussianWeight, expNegInvGlue.zero]
    have vanishing : HasDerivAt (gaussianWeight p) 0 0 := by
      simpa using gaussianWeightRate p 0
    have zeroWave (q : ℝ[X]) (θ : ℝ) : weightedWave q θ 0 = 0 := by
      simp [weightedWave, zeroWeight]
    simp only [zeroWave, mul_zero, sub_zero, hasDerivAt_iff_tendsto_slope]
    have smallSlope := (hasDerivAt_iff_tendsto_slope.mp vanishing).norm
    rw [norm_zero] at smallSlope
    refine squeeze_zero_norm' ?_ smallSlope
    filter_upwards with y
    simp only [slope_def_field, zeroWave, zeroWeight, sub_zero]
    unfold weightedWave
    rw [mul_div_right_comm, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)
  have waveRate := ((hasDerivAt_inv center).add_const phase).sin
  convert! (gaussianWeightRate p x).mul waveRate using 1
  simp only [weightedWave, gaussianWeight, eval_mul, eval_X, ← add_assoc, sin_add_pi_div_two]
  ring

private lemma weightedWaveSmooth (p : ℝ[X]) (phase : ℝ) :
    ContDiff ℝ ∞ (weightedWave p phase) := by
  have differentiableWave (q : ℝ[X]) (θ : ℝ) : Differentiable ℝ (weightedWave q θ) :=
    fun x => (weightedWaveRate q θ x).differentiableAt
  apply contDiff_infty.mpr
  intro order
  induction order generalizing p phase with
  | zero => exact contDiff_zero.mpr (differentiableWave p phase).continuous
  | succ order previous =>
    rw [show ((order + 1 : ℕ) : ℕ∞ω) = order + 1 from rfl]
    refine contDiff_succ_iff_deriv.mpr ⟨differentiableWave p phase, by simp, ?_⟩
    have recurrence : deriv (weightedWave p phase) = fun x =>
        2*x*weightedWave (nextWeight p) phase x - weightedWave (X*p) (phase+π/2) x :=
      funext fun x => (weightedWaveRate p phase x).deriv
    rw [recurrence]
    exact ((contDiff_const.mul contDiff_id).mul (previous (nextWeight p) phase)).sub
      (previous (X*p) (phase+π/2))

-- 562:13-22 Both plane functions are smooth even on the line x = 0.
theorem exercise_8_7_7_smooth :
    ContDiff ℝ ∞ (fun point : ℝ × ℝ => point.1^2 - point.2) ∧
    ContDiff ℝ ∞ (fun point : ℝ × ℝ => point.1^2 - point.2 + exercise_8_7_7 point.1) := by
  have identity : exercise_8_7_7 = weightedWave 1 0 := by
    funext x
    by_cases center : x = 0
    · simp [exercise_8_7_7, weightedWave, center]
    simp [exercise_8_7_7, weightedWave, gaussianWeight, expNegInvGlue,
      not_le.mpr (sq_pos_of_ne_zero center), inv_pow]
  have objective : ContDiff ℝ ∞ (fun point : ℝ × ℝ => point.1^2 - point.2) := by fun_prop
  rw [identity]
  exact ⟨objective, objective.add ((weightedWaveSmooth 1 0).comp contDiff_fst)⟩

end SmoothOscillation

-- 562:23-24 Objective levels translate a parabola; the constraint graph adds the perturbation, so its restricted objective is the negative perturbation.
theorem exercise_8_7_7_a (x y c : ℝ) : (x^2-y=c ↔ y=x^2-c) ∧ (x^2-y+exercise_8_7_7 x=0 ↔ y=x^2+exercise_8_7_7 x) ∧
    x^2-(x^2+exercise_8_7_7 x)= -exercise_8_7_7 x := by
  constructor
  · constructor <;> intro <;> linarith
  exact ⟨by constructor <;> intro <;> linarith,by ring⟩

-- 562:25-25 There are arbitrarily small arguments giving either sign; no local extremum at the origin.
theorem exercise_8_7_7_b : ¬IsLocalExtr (fun x => -exercise_8_7_7 x) 0 := by
  let s := fun n : ℕ => π/2+n*(2*π)
  have t : Tendsto s atTop atTop := tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  have l := t.inv_tendsto_atTop
  have u (n : ℕ) : 0<exercise_8_7_7 (s n)⁻¹ ∧ exercise_8_7_7 (-(s n)⁻¹)<0 := by
    have q : sin (s n) = 1 := by unfold s;rw [sin_add_nat_mul_two_pi,sin_pi_div_two]
    simp only [exercise_8_7_7,inv_inv,inv_neg,sin_neg,q,neg_one_mul,mul_one,mul_neg,exp_pos,neg_lt_zero,true_and]
  have z : exercise_8_7_7 0=0 := by simp [exercise_8_7_7]
  rintro (m|m)
  · obtain ⟨n,h⟩ := (l.eventually m).exists;dsimp at h;linarith [(u n).1]
  · have a : Tendsto (fun n => -(s n)⁻¹) atTop (𝓝 0) := by simpa using l.neg
    obtain ⟨n,h⟩ := (a.eventually m).exists;dsimp at h;linarith [(u n).2]

-- 562:25-25 In inverse coordinates u=1/x away from zero the stationary equation is cos u=2u sin u.
theorem exercise_8_7_7_b_away (u : ℝ) : HasDerivAt (fun u => -exp (-u^2)*sin u) (exp (-u^2)*(2*u*sin u-cos u)) u := by
  convert! (((hasDerivAt_id' u).pow 2).neg.exp.neg).mul (hasDerivAt_sin u) using 1; simp only [Pi.neg_apply,Pi.pow_apply]; ring

def waveRoot (j : ℕ) (u : ℝ) :=
  u ∈ Ioo (j*π) (j*π+π/2) ∧ tan u = 1/(2*u)

private lemma stationaryWaveRoot {j : ℕ} {u : ℝ} (inLobe : u ∈ Ico (j*π) (j*π+π))
    (stationary : 2*u*sin u - cos u = 0) : waveRoot j u := by
  have shifted : 2*u*sin (u-j*π) = cos (u-j*π) := by
    rw [sin_sub_nat_mul_pi, cos_sub_nat_mul_pi, ← sub_eq_zero.mp stationary]
    ring
  have afterStart : j*π < u := inLobe.1.lt_of_ne (by
    intro atStart
    rw [← atStart, sub_self, sin_zero, cos_zero, mul_zero] at shifted
    exact zero_ne_one shifted)
  have positive : 0 < u := lt_of_le_of_lt (by positivity) afterStart
  have sinePositive := sin_pos_of_pos_of_lt_pi (sub_pos.mpr afterStart)
    (show u-j*π < π by linarith [inLobe.2])
  have cosinePositive : 0 < cos (u-j*π) := shifted ▸ mul_pos (by positivity) sinePositive
  have beforeMiddle : u < j*π+π/2 := by
    by_contra! late
    exact cosinePositive.not_ge (cos_nonpos_of_pi_div_two_le_of_le (by linarith)
      (by linarith [inLobe.2, pi_pos]))
  refine ⟨⟨afterStart,beforeMiddle⟩, ?_⟩
  rw [← tan_sub_nat_mul_pi u j, tan_eq_sin_div_cos, div_eq_div_iff cosinePositive.ne'
    (show 2*u ≠ 0 by positivity), one_mul, mul_comm]
  exact shifted

private lemma waveRootUnique {j : ℕ} {u v : ℝ} (first : waveRoot j u) (second : waveRoot j v) :
    u = v := by
  have noIncrease {s t : ℝ} (left : waveRoot j s) (right : waveRoot j t) (earlier : s < t) :
      False := by
    have positive : 0 < s := lt_of_le_of_lt (by positivity) left.1.1
    have increasing := tan_lt_tan_of_nonneg_of_lt_pi_div_two
      (sub_nonneg.mpr left.1.1.le) (show t-j*π < π/2 by linarith [right.1.2])
      (sub_lt_sub_right earlier _)
    rw [tan_sub_nat_mul_pi, tan_sub_nat_mul_pi, left.2, right.2] at increasing
    exact increasing.not_ge (one_div_lt_one_div_of_lt (show 0 < 2*s by positivity)
      (show 2*s < 2*t by linarith)).le
  exact le_antisymm (le_of_not_gt (noIncrease second first)) (le_of_not_gt (noIncrease first second))

-- Changing the sign on odd lobes makes each one a positive arch with zero endpoints.
private def waveArch (j : ℕ) (u : ℝ) := (-1 : ℝ)^j * (exp (-u^2)*sin u)

private theorem waveArchPeak (j : ℕ) :
    ∃ u, waveRoot j u ∧ ∀ v ∈ Ioo (j*π) (j*π+π), v ≠ u → waveArch j v < waveArch j u := by
  have continuousArch : Continuous (waveArch j) := by unfold waveArch; fun_prop
  obtain ⟨u,within,maximum⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (j:ℝ)*π ≤ j*π+π by linarith [pi_pos])) continuousArch.continuousOn
  have aboveZero : 0 < waveArch j u := by
    have midpoint := maximum (show π/2+j*π ∈ Icc ((j:ℝ)*π) (j*π+π) from
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)
    apply lt_of_lt_of_le _ midpoint
    unfold waveArch
    rw [← mul_assoc, mul_comm ((-1 : ℝ)^j), mul_assoc, ← sin_sub_nat_mul_pi, add_sub_cancel_right,
      sin_pi_div_two, mul_one]
    exact exp_pos _
  have interior : u ∈ Ioo (j*π) (j*π+π) := by
    constructor
    · exact within.1.lt_of_ne fun equality => by
        rw [← equality] at aboveZero
        simp [waveArch, sin_nat_mul_pi] at aboveZero
    · exact within.2.lt_of_ne fun equality => by
        rw [equality] at aboveZero
        simp [waveArch, sin_add_pi, sin_nat_mul_pi] at aboveZero
  have rootOfMaximum {v : ℝ} (inside : v ∈ Ioo (j*π) (j*π+π))
      (best : IsMaxOn (waveArch j) (Icc (j*π) (j*π+π)) v) : waveRoot j v := by
    have rate : HasDerivAt (waveArch j)
        ((-1 : ℝ)^j * -(exp (-v^2)*(2*v*sin v-cos v))) v := by
      unfold waveArch
      simpa only [Pi.neg_apply, neg_mul, neg_neg] using!
        ((exercise_8_7_7_b_away v).neg.const_mul ((-1 : ℝ)^j))
    have vanishes := (best.isLocalMax (Icc_mem_nhds inside.1 inside.2)).hasDerivAt_eq_zero rate
    apply stationaryWaveRoot ⟨inside.1.le, inside.2⟩
    have unscaled := (mul_eq_zero.mp vanishes).resolve_left (pow_ne_zero j (by norm_num))
    exact (mul_eq_zero.mp (neg_eq_zero.mp unscaled)).resolve_left (exp_ne_zero _)
  have root := rootOfMaximum interior maximum
  refine ⟨u, root, fun v inside different => ?_⟩
  apply (maximum (Ioo_subset_Icc_self inside)).lt_of_ne
  intro equal
  have alsoBest : IsMaxOn (waveArch j) (Icc (j*π) (j*π+π)) v :=
    fun _ member => (maximum member).trans_eq equal.symm
  exact different (waveRootUnique (rootOfMaximum inside alsoBest) root)

-- 562:25-25 Even branches give strict minima on the positive side and maxima on the negative side; odd branches reverse them.
theorem exercise_8_7_7_b_other :
    ∃ roots : ℕ → ℝ, (∀ j, waveRoot j (roots j) ∧ (∀ u, waveRoot j u → u = roots j) ∧
      (∀ᶠ x in 𝓝[≠] (roots j)⁻¹, (-1 : ℝ)^j * -exercise_8_7_7 (roots j)⁻¹ <
        (-1 : ℝ)^j * -exercise_8_7_7 x) ∧
      (∀ᶠ x in 𝓝[≠] (-(roots j)⁻¹), (-1 : ℝ)^j * -exercise_8_7_7 x <
        (-1 : ℝ)^j * -exercise_8_7_7 (-(roots j)⁻¹))) ∧
    ∀ x, IsLocalExtr (fun y => -exercise_8_7_7 y) x → ∃ j, x = (roots j)⁻¹ ∨ x = -(roots j)⁻¹ := by
  choose roots root peak using waveArchPeak
  refine ⟨roots, ?_, ?_⟩
  · intro j
    have positive : 0 < roots j := lt_of_le_of_lt (by positivity) (root j).1.1
    have interval := Ioo_mem_nhds (root j).1.1
      (show roots j < j*π+π by linarith [(root j).1.2, pi_pos])
    have towards : Tendsto (fun x : ℝ => x⁻¹) (𝓝 (roots j)⁻¹) (𝓝 (roots j)) := by
      simpa only [inv_inv] using (hasDerivAt_inv (inv_ne_zero positive.ne')).continuousAt.tendsto
    have reflected : Tendsto (fun x : ℝ => -x⁻¹) (𝓝 (-(roots j)⁻¹)) (𝓝 (roots j)) := by
      simpa only [inv_neg, inv_inv, neg_neg] using
        (hasDerivAt_inv (neg_ne_zero.mpr (inv_ne_zero positive.ne'))).continuousAt.tendsto.neg
    refine ⟨root j, fun _ other => waveRootUnique other (root j), ?_, ?_⟩
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (towards interval), self_mem_nhdsWithin]
        with x inside different
      have distinct : x⁻¹ ≠ roots j := fun equal => different (by
        rw [mem_singleton_iff, ← equal, inv_inv])
      have strict := peak j x⁻¹ inside distinct
      simpa only [exercise_8_7_7, inv_inv, mul_neg, neg_lt_neg_iff, waveArch] using strict
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (reflected interval), self_mem_nhdsWithin]
        with x inside different
      have distinct : -x⁻¹ ≠ roots j := fun equal => different (by
        rw [mem_singleton_iff, ← equal, inv_neg, inv_inv, neg_neg])
      have strict := peak j (-x⁻¹) inside distinct
      simpa only [exercise_8_7_7, inv_neg, inv_inv, neg_sq, sin_neg, mul_neg, neg_neg, waveArch]
        using strict
  · intro x extremum
    have nonzero : x ≠ 0 := fun equal => exercise_8_7_7_b (equal ▸ extremum)
    have inverseExtremum : IsLocalExtr (fun u => -exp (-u^2)*sin u) x⁻¹ := by
      have original : IsLocalExtr (fun y => -exercise_8_7_7 y) (x⁻¹)⁻¹ := by rwa [inv_inv]
      simpa only [Function.comp_def, exercise_8_7_7, inv_inv, neg_mul] using
        original.comp_continuous (g := fun u : ℝ => u⁻¹) (b := x⁻¹)
          (hasDerivAt_inv (inv_ne_zero nonzero)).continuousAt
    have stationary : 2*x⁻¹*sin x⁻¹-cos x⁻¹ = 0 := by
      simpa [exp_ne_zero] using inverseExtremum.hasDerivAt_eq_zero (exercise_8_7_7_b_away x⁻¹)
    have absoluteStationary : 2 * |x⁻¹| * sin |x⁻¹| - cos |x⁻¹| = 0 := by
      rcases le_total 0 x⁻¹ with sign | sign
      · rwa [abs_of_nonneg sign]
      rw [abs_of_nonpos sign, sin_neg, cos_neg, mul_neg (2 : ℝ) x⁻¹, neg_mul_neg]
      exact stationary
    let j := ⌊|x⁻¹| / π⌋₊
    have inLobe : |x⁻¹| ∈ Ico (j*π) (j*π+π) := by
      refine ⟨(le_div_iff₀ pi_pos).mp (Nat.floor_le (by positivity)), ?_⟩
      simpa only [j, add_mul, one_mul] using (div_lt_iff₀ pi_pos).mp (Nat.lt_floor_add_one (|x⁻¹| / π))
    have identified := waveRootUnique (stationaryWaveRoot inLobe absoluteStationary) (root j)
    refine ⟨j, ?_⟩
    rw [← identified]
    rcases le_total 0 x⁻¹ with sign | sign
    · left; rw [abs_of_nonneg sign, inv_inv]
    · right; rw [abs_of_nonpos sign, inv_neg, inv_inv, neg_neg]

-- 562:26-29 The constraint is tangent to y=0 although the objective has positive second variation there. This does not make the restriction extremal.
theorem exercise_8_7_7_c : HasDerivAt (fun x => x^2+exercise_8_7_7 x) 0 0 ∧ (∀ t : ℝ, t≠0 → 0<2*t^2) ∧ ¬IsLocalExtr (fun x => -exercise_8_7_7 x) 0 := by
  refine ⟨?_,fun t h => by positivity,exercise_8_7_7_b⟩
  have k : HasDerivAt exercise_8_7_7 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine squeeze_zero_norm' ?_ (show Tendsto (fun x : ℝ => |x|) (𝓝[≠] (0:ℝ)) (𝓝 0) by simpa using (continuous_abs.continuousAt (x := (0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ))))
    filter_upwards [self_mem_nhdsWithin] with x hx
    have n : x≠0 := hx
    have e : exp (-(x⁻¹)^2) ≤ x^2 := by
      rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
      calc
        1 = x^2*(x⁻¹)^2 := by field_simp
        _ ≤ _ := by apply mul_le_mul_of_nonneg_left _ (sq_nonneg _);linarith [add_one_le_exp ((x⁻¹)^2)]
    rw [slope_def_field];simp only [exercise_8_7_7,inv_zero,sin_zero,mul_zero,sub_zero,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (exp_pos _)]
    rw [div_le_iff₀ (abs_pos.mpr n),← sq,sq_abs]; exact (mul_le_of_le_one_right (exp_pos _).le (abs_sin_le_one _)).trans e
  simpa [Pi.pow_def,Pi.add_def] using ((hasDerivAt_id' (0:ℝ)).pow 2).add k

-- 562:30-32 The vertical derivative of f is −1 and the vertical quadratic term is zero, so second order alone loses the leading change.
theorem exercise_8_7_7_d : HasDerivAt (fun y : ℝ => (0:ℝ)^2-y) (-1) 0 ∧ ∀ y : ℝ, y≠0 → (0:ℝ)^2-y≠0 :=
  ⟨(hasDerivAt_id' _).const_sub _,by simp⟩

-- 562:33-37 On y=−2x² the value x²+y has a strict maximum at zero while on the tangent it has a strict minimum.
theorem exercise_8_7_7_e : HasDerivAt (fun x : ℝ => -2*x^2) 0 0 ∧ ∀ x : ℝ, x≠0 → x^2+(-2*x^2)<0 ∧ 0<x^2+0 := by
  refine ⟨by simpa [Pi.pow_def,Pi.add_def] using ((hasDerivAt_id' (0:ℝ)).pow 2).const_mul (-2),fun x h => ?_⟩
  constructor <;> nlinarith [sq_pos_of_ne_zero h]

-- 562:38-42 At the cusp the height is minimal but the constraint derivative vanishes. Only an abnormal multiplier can kill the height derivative.
theorem exercise_8_7_7_f (x y : ℝ) (h : x^2=y^3) : 0≤y ∧ (y=0 → x=0) ∧
    (¬∃ l : ℝ, 1+l*(-3*(0:ℝ)^2)=0) ∧ (∃ a l : ℝ, (a,l)≠0 ∧ a+l*(-3*(0:ℝ)^2)=0 ∧ l*(2*0)=0) := by
  refine ⟨?_,fun e => ?_,by norm_num,0,1,by simp,by norm_num,by norm_num⟩
  · by_contra! e;nlinarith [mul_neg_of_neg_of_pos e (sq_pos_of_ne_zero e.ne)]
  · subst y;simpa using h

-- 562:43-46 Take g as the inner product and T as the Riesz representative of h. At a nonzero-radius constrained extremum Tx=λx, i.e. h(x,·)=λg(x,·), with value λr².
theorem exercise_8_7_8 {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (T : W →L[ℝ] W) (a : IsSelfAdjoint T) (x : W) (r : ℝ) (b : ‖x‖=r)
    (e : IsLocalExtrOn T.reApplyInnerSelf (sphere 0 r) x) :
    T x=T.rayleighQuotient x • x ∧ ⟪T x,x⟫=T.rayleighQuotient x*r^2 := by
  have d := a.eq_smul_self_of_isLocalExtrOn_real (x₀:=x) (by rwa [b]);exact ⟨d,by rw [d,real_inner_smul_left,real_inner_self_eq_norm_sq,b]⟩

abbrev CircleProduct := @exercise_8_7_6
abbrev CircleProductStationarity := @exercise_8_7_6_stationary
abbrev FlatOscillation := @exercise_8_7_7
abbrev SmoothOscillatoryConstraint := @exercise_8_7_7_smooth
abbrev OscillatingGraph := @exercise_8_7_7_a
abbrev OscillatoryNonextremum := @exercise_8_7_7_b
abbrev OscillatoryCriticalEquation := @exercise_8_7_7_b_away
abbrev OscillatoryExtrema := @exercise_8_7_7_b_other
abbrev ObjectiveTestFails := @exercise_8_7_7_c
abbrev LinearTermEssential := @exercise_8_7_7_d
abbrev ParabolicReversal := @exercise_8_7_7_e
abbrev AbnormalCusp := @exercise_8_7_7_f
abbrev GeneralizedRayleigh := @exercise_8_7_8

end
end Zorich.MathematicalAnalysis1.Chapter08
