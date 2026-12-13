import Bruckner.ElementaryRealAnalysis.Chapter07.TaylorIntegral
import Bruckner.ElementaryRealAnalysis.Chapter08.ContinuousIntegral
import Bruckner.ElementaryRealAnalysis.Chapter10.Centered
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! §10.5, Exercises 3 and 6 (PDF 645 / printed 623).
Derivatives at included endpoints are taken within the interval. In Exercise 6
the derivative inequalities start at order one; `f` itself need not be positive.
The comparison point to the right of the center is essential. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Set Filter FormalMultilinearSeries
open Chapter03 (OrderedSum PowerSeriesTerms)
open Chapter07 (TaylorPolynomial)
open scoped ContDiff Topology ENNReal

variable {f : ℝ → ℝ} {I : Set ℝ} {c x t b : ℝ}

namespace BernsteinAux

private theorem nextTerm (f : ℝ → ℝ) (I : Set ℝ) (n : ℕ) (t b : ℝ) :
    taylorWithinEval f (n + 1) I t b = taylorWithinEval f n I t b +
      iteratedDerivWithin (n + 1) f I t * (b - t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rw [taylorWithinEval_succ, smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, div_eq_mul_inv]
  ring

private theorem lowerPrefix (hp : ∀ k : ℕ, 0 ≤ iteratedDerivWithin (k + 1) f I t)
    (htb : t ≤ b) (n : ℕ) : f t ≤ taylorWithinEval f n I t b := by
  induction n with
  | zero => exact (taylor_within_zero_eval f I t b).symm.le
  | succ n ih =>
    rw [nextTerm]
    exact ih.trans (le_add_of_nonneg_right (div_nonneg
      (mul_nonneg (hp n) (pow_nonneg (sub_nonneg.mpr htb) _)) (Nat.cast_nonneg _)))

private theorem derivativeOn (hf : ContDiffOn ℝ ∞ f I) (hu : UniqueDiffOn ℝ I) (n : ℕ) :
    DifferentiableOn ℝ (iteratedDerivWithin n f I) I :=
  ((contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hu).mp
    (contDiffOn_infty.mp hf (n + 1))).2 n (Nat.lt_succ_self _)

private theorem rescaledPrimitive (hb : 0 < b) (hf : ContDiffOn ℝ ∞ f (Icc 0 b))
    (n : ℕ) (s : ℝ) (hs : s ∈ Ioo 0 1) :
    HasDerivAt (fun u : ℝ =>
      (n.factorial : ℝ) * taylorWithinEval f n (Icc 0 b) (u * b) b / b ^ (n + 1))
      (iteratedDerivWithin (n + 1) f (Icc 0 b) (s * b) * (1 - s) ^ n) s := by
  have hu := uniqueDiffOn_Icc hb
  have he (k : ℕ) {y : ℝ} (hy : y ∈ Ioo 0 b) :
      iteratedDerivWithin k f (Icc 0 b) y = iteratedDeriv k f y :=
    iteratedDerivWithin_eq_iteratedDeriv hu
      ((contDiffOn_infty.mp hf k).contDiffAt (Icc_mem_nhds hy.1 hy.2)) (Ioo_subset_Icc_self hy)
  have hj : Chapter07.TaylorAux.Jet f n (Ioo 0 b) := by
    intro k _ y hy
    have hd := ((derivativeOn hf hu k y (Ioo_subset_Icc_self hy)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hy.1 hy.2))
    have he' : iteratedDeriv k f =ᶠ[𝓝 y] iteratedDerivWithin k f (Icc 0 b) := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz using (he k hz).symm
    rw [iteratedDeriv_succ]
    exact (hd.congr_of_eventuallyEq he').differentiableAt.hasDerivAt
  have hm : MapsTo (fun u => u * b) (Ioo 0 1) (Ioo 0 b) := fun u hu =>
    ⟨mul_pos hu.1 hb, by simpa using mul_lt_mul_of_pos_right hu.2 hb⟩
  have h := Chapter07.TaylorAux.centerDerivative isOpen_Ioo hj b _ (hm hs)
  have hd := (h.comp s ((hasDerivAt_id' s).mul_const b)).div_const (b ^ (n + 1))
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
    have ht : taylorWithinEval f n (Icc 0 b) (u * b) b = TaylorPolynomial f n (u * b) b := by
      rw [Chapter07.TaylorPolynomial, Chapter07.p490_l27, taylor_within_apply, taylor_within_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [he k (hm hu), iteratedDerivWithin_univ]
    simp only [Function.comp_apply, ht]
  · rw [he _ (hm hs), show b - s * b = (1 - s) * b by ring, mul_pow, pow_succ]
    field_simp <;> ring

end BernsteinAux

open BernsteinAux

/-- The quotient requires `b > 0`. The integral value is witnessed in the
book's arbitrary-tag Riemann sense, including both ends of the unit interval. -/
theorem exercise_10_5_3 (hb : 0 < b) (hf : ContDiffOn ℝ ∞ f (Icc 0 b))
    (hp : ∀ k : ℕ, ∀ y ∈ Icc 0 b, 0 ≤ iteratedDerivWithin k f (Icc 0 b) y) (n : ℕ) :
    let g := fun s : ℝ => iteratedDerivWithin (n + 1) f (Icc 0 b) (s * b) * (1 - s) ^ n
    Chapter08.HasRiemannIntegral g 0 1 (∫ s in (0 : ℝ)..1, g s) ∧
      (∫ s in (0 : ℝ)..1, g s) ≤ (n.factorial : ℝ) * f b / b ^ (n + 1) := by
  intro g
  have hu := uniqueDiffOn_Icc hb
  have hm : MapsTo (fun s => s * b) (Icc 0 1) (Icc 0 b) := fun s hs =>
    ⟨mul_nonneg hs.1 hb.le, by simpa using mul_le_mul_of_nonneg_right hs.2 hb.le⟩
  have hm' : ContinuousOn (fun s => s * b) (Icc 0 1) := by fun_prop
  have hg : ContinuousOn g (Icc 0 1) :=
    (((derivativeOn hf hu (n + 1)).continuousOn).comp hm' hm).mul (by fun_prop)
  let F := fun s : ℝ =>
    (n.factorial : ℝ) * taylorWithinEval f n (Icc 0 b) (s * b) b / b ^ (n + 1)
  have ht : ContinuousOn (fun t => taylorWithinEval f n (Icc 0 b) t b) (Icc 0 b) :=
    continuousOn_taylorWithinEval hu (contDiffOn_infty.mp hf n)
  have hF : ContinuousOn F (Icc 0 1) :=
    (continuousOn_const.mul (ht.comp hm' hm)).div_const _
  refine ⟨Chapter08.continuous_hasRiemannIntegral zero_lt_one hg, ?_⟩
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF
    (f' := g) (rescaledPrimitive hb hf n) (hg.intervalIntegrable_of_Icc zero_le_one)
  have h0 : (0 : ℝ) ∈ Icc 0 b := left_mem_Icc.mpr hb.le
  have hf0 : 0 ≤ f 0 := by simpa only [iteratedDerivWithin_zero] using hp 0 0 h0
  have hT := hf0.trans (lowerPrefix (fun k => hp (k + 1) 0 h0) hb.le n)
  rw [hint]
  simp only [F, zero_mul, one_mul, taylorWithinEval_self]
  exact sub_le_self _ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hT) (by positivity))

abbrev NonnegativeDerivativesBoundRescaledIntegral := @exercise_10_5_3

namespace BernsteinAux

private theorem segmentRemainder (hI : OrdConnected I) (hu : UniqueDiffOn ℝ I)
    (hf : ContDiffOn ℝ ∞ f I) (hc : c ∈ I) (hx : x ∈ I) (n : ℕ) :
    ∃ z ∈ uIcc c x, f x - taylorWithinEval f n I c x =
      iteratedDerivWithin (n + 1) f I z * (x - c) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  by_cases he : c = x
  · subst x
    exact ⟨c, left_mem_uIcc, by simp⟩
  have hs := hI.uIcc_subset hc hx
  have hv : UniqueDiffOn ℝ (uIcc c x) := uniqueDiffOn_Icc (by grind)
  have hg := hf.mono hs
  have hd := (derivativeOn hg hv n).mono (uIoo_subset_uIcc_self (a := c) (b := x))
  obtain ⟨z, hz, hr⟩ := taylor_mean_remainder_lagrange he (contDiffOn_infty.mp hg n) hd
  have heq (k : ℕ) {y : ℝ} (hy : y ∈ uIcc c x) :
      iteratedDerivWithin k f (uIcc c x) y = iteratedDerivWithin k f I y := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_subset hs hv hu (contDiffOn_infty.mp hf k) hy]
  have ht : taylorWithinEval f n (uIcc c x) c x = taylorWithinEval f n I c x := by
    rw [taylor_within_apply, taylor_within_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [heq k left_mem_uIcc]
  rw [ht, heq _ (uIoo_subset_uIcc_self hz)] at hr
  exact ⟨z, uIoo_subset_uIcc_self hz, hr⟩

private theorem derivativeMonotone (hI : OrdConnected I) (hu : UniqueDiffOn ℝ I)
    (hf : ContDiffOn ℝ ∞ f I)
    (hp : ∀ k : ℕ, ∀ y ∈ I, 0 ≤ iteratedDerivWithin (k + 1) f I y) (n : ℕ) :
    MonotoneOn (iteratedDerivWithin n f I) I := by
  have hd := derivativeOn hf hu n
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := iteratedDerivWithin (n + 1) f I)
    hI.convex hd.continuousOn ?_ (fun y hy => hp n y (interior_subset hy))
  intro y hy
  rw [iteratedDerivWithin_succ]
  exact (hd y (interior_subset hy)).hasDerivWithinAt.mono interior_subset

/-- Comparing the degree `n+1` prefix at `b` with `f b` bounds its last term.
The constant term is removed before using the sign hypothesis. -/
private theorem coefficientBound (hI : OrdConnected I) (hu : UniqueDiffOn ℝ I)
    (hf : ContDiffOn ℝ ∞ f I)
    (hp : ∀ k : ℕ, ∀ y ∈ I, 0 ≤ iteratedDerivWithin (k + 1) f I y)
    (ht : t ∈ I) (hb : b ∈ I) (htb : t < b) (n : ℕ) :
    iteratedDerivWithin (n + 1) f I t * (b - t) ^ (n + 1) / ((n + 1).factorial : ℝ)
      ≤ f b - f t := by
  obtain ⟨z, hz, he⟩ := segmentRemainder hI hu hf ht hb (n + 1)
  have hpos : 0 ≤ f b - taylorWithinEval f (n + 1) I t b := by
    rw [he]
    exact div_nonneg (mul_nonneg (hp _ _ (hI.uIcc_subset ht hb hz))
      (pow_nonneg (sub_nonneg.mpr htb.le) _)) (Nat.cast_nonneg _)
  rw [nextTerm] at hpos
  linarith [lowerPrefix (fun k => hp k t ht) htb.le n]

private theorem geometricError (hI : OrdConnected I) (hu : UniqueDiffOn ℝ I)
    (hf : ContDiffOn ℝ ∞ f I)
    (hp : ∀ k : ℕ, ∀ y ∈ I, 0 ≤ iteratedDerivWithin (k + 1) f I y)
    (hc : c ∈ I) (hx : x ∈ I) (ht : t ∈ I) (hb : b ∈ I)
    (hct : c ≤ t) (hxt : x ≤ t) (htb : t < b) (n : ℕ) :
    |f x - taylorWithinEval f n I c x| ≤ (f b - f t) * (|x - c| / (b - t)) ^ (n + 1) := by
  obtain ⟨z, hz, he⟩ := segmentRemainder hI hu hf hc hx n
  have hzI := hI.uIcc_subset hc hx hz
  have hzt := derivativeMonotone hI hu hf hp (n + 1) hzI ht (hz.2.trans (max_le hct hxt))
  have hd := sub_pos.mpr htb
  rw [he, abs_div, abs_mul, abs_pow, abs_of_nonneg (hp n z hzI),
    abs_of_nonneg (show (0 : ℝ) ≤ ((n + 1).factorial : ℝ) by positivity)]
  calc
    _ ≤ iteratedDerivWithin (n + 1) f I t * |x - c| ^ (n + 1) / ((n + 1).factorial : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hzt (by positivity))
        (Nat.cast_nonneg _)
    _ = (iteratedDerivWithin (n + 1) f I t * (b - t) ^ (n + 1) /
          ((n + 1).factorial : ℝ)) * (|x - c| / (b - t)) ^ (n + 1) := by
      rw [div_pow]
      field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (coefficientBound hI hu hf hp ht hb htb n)
      (by positivity)

private theorem orderedExpansion (hI : OrdConnected I) (hu : UniqueDiffOn ℝ I)
    (hf : ContDiffOn ℝ ∞ f I)
    (hp : ∀ k : ℕ, ∀ y ∈ I, 0 ≤ iteratedDerivWithin (k + 1) f I y)
    (hc : c ∈ I) (hb : b ∈ I) (hcb : c < b) (hx : x ∈ I) (hr : |x - c| < (b - c) / 2) :
    OrderedSum (PowerSeriesTerms
      (fun k => iteratedDerivWithin k f I c / (k.factorial : ℝ)) (x - c)) (f x) := by
  let t := (b + c) / 2
  have hct : c ≤ t := by unfold t; linarith
  have hxt : x ≤ t := by unfold t; linarith [(abs_lt.mp hr).2]
  have htb : t < b := by unfold t; linarith
  have ht : t ∈ I := hI.out hc hb ⟨hct, htb.le⟩
  have hq : |x - c| / (b - t) < 1 := (div_lt_one (sub_pos.mpr htb)).mpr (by
    unfold t; linarith)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (abs_nonneg _) (sub_nonneg.mpr htb.le)) hq
  have he : Tendsto (fun n => f x - taylorWithinEval f n I c x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hlim : Tendsto (fun n : ℕ => (f b - f t) * (|x - c| / (b - t)) ^ (n + 1))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using ((tendsto_add_atTop_iff_nat 1).mpr hpow).const_mul (f b - f t)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => abs_nonneg _) (geometricError hI hu hf hp hc hx ht hb hct hxt htb)
  have hlim : Tendsto (fun n => taylorWithinEval f n I c x) atTop (𝓝 (f x)) := by
    simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := f x)).sub he
  apply (Chapter03.p143_l06 _ _).mpr
  refine hlim.congr (fun n => ?_)
  rw [taylor_within_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul, PowerSeriesTerms, Chapter03.p193_l22, div_eq_mul_inv]
  ring

/-- Ordered convergence fixes the value; the radius bound supplies absolute
convergence only at the strictly interior argument where it is used. -/
theorem hasSumAt {a : ℕ → ℝ} {u v : ℝ} (hs : OrderedSum (PowerSeriesTerms a u) v)
    (hu : ENNReal.ofReal |u| < SeriesRadius a) :
    HasSum (fun n => ofScalars ℝ a n (fun _ => u)) v := by
  have h : HasSum (PowerSeriesTerms a u) v :=
    by
      have hsum := (Summable.of_abs (Chapter03.powerAbsoluteInside hu)).hasSum
      exact (tendsto_nhds_unique hsum.tendsto_sum_nat hs) ▸ hsum
  simpa only [ofScalars_apply_eq, smul_eq_mul, PowerSeriesTerms, Chapter03.p193_l22] using h

end BernsteinAux

/-- A left endpoint is allowed. This is an actual local expansion relative to
the original interval, not an assumption about a Taylor radius. -/
theorem exercise_10_5_6_relative (hI : OrdConnected I) (hf : ContDiffOn ℝ ∞ f I)
    (hp : ∀ k : ℕ, ∀ y ∈ I, 0 ≤ iteratedDerivWithin (k + 1) f I y)
    (hc : c ∈ I) (hb : b ∈ I) (hcb : c < b) :
    HasFPowerSeriesWithinAt f
      (ofScalars ℝ (fun k => iteratedDerivWithin k f I c / (k.factorial : ℝ))) I c ∧
    AnalyticWithinAt ℝ f I c := by
  have hu := uniqueDiffOn_convex hI.convex
    (hI.convex.nontrivial_iff_nonempty_interior.mp ⟨c, hc, b, hb, hcb.ne⟩)
  let a := fun k => iteratedDerivWithin k f I c / (k.factorial : ℝ)
  let r := (b - c) / 4
  have hr : 0 < r := by unfold r; linarith
  have hr' : r < (b - c) / 2 := by unfold r; linarith
  have hsum (y : ℝ) (hy : c + y ∈ I) (hy' : |y| < (b - c) / 2) :
      OrderedSum (PowerSeriesTerms a y) (f (c + y)) := by
    simpa only [add_sub_cancel_left] using orderedExpansion hI hu hf hp hc hb hcb hy
      (by simpa only [add_sub_cancel_left] using hy')
  have hm : c + r ∈ I := hI.out hc hb ⟨by linarith, by linarith⟩
  have hrad : ENNReal.ofReal r ≤ SeriesRadius a := by
    have h := Chapter03.PowerConverges.le_radius (a := a) (x := r)
      ⟨_, hsum r hm (by rwa [abs_of_pos hr])⟩
    rwa [abs_of_pos hr] at h
  have H : HasFPowerSeriesWithinAt f (ofScalars ℝ a) I c := by
    refine ⟨ENNReal.ofReal r, hrad, ENNReal.ofReal_pos.mpr hr, ?_⟩
    intro y hy hy'
    rw [insert_eq_of_mem hc] at hy
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero] at hy'
    exact hasSumAt (hsum y hy (((ENNReal.ofReal_lt_ofReal_iff hr).mp hy').trans hr'))
      (hy'.trans_le hrad)
  exact ⟨H, H.analyticWithinAt⟩

abbrev BernsteinRelativeToIntervalBeforeRightEndpoint := @exercise_10_5_6_relative

theorem exercise_10_5_6_corrected (hI : OrdConnected I) (hf : ContDiffOn ℝ ∞ f I)
    (hp : ∀ k : ℕ, ∀ y ∈ I, 0 ≤ iteratedDerivWithin (k + 1) f I y) :
    ∀ c ∈ interior I, AnalyticAt ℝ f c := by
  intro c hc
  have hn := mem_interior_iff_mem_nhds.mp hc
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp hn
  have hb : c + ε / 2 ∈ I := by
    apply hs
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  obtain ⟨p, h⟩ := (exercise_10_5_6_relative hI hf hp (interior_subset hc) hb
    (by linarith)).2
  exact ⟨p, (hasFPowerSeriesWithinAt_iff_of_nhds f p hn).mp h⟩

abbrev BernsteinAnalyticOnTheInterior := @exercise_10_5_6_corrected

/-- On `Iic 0` this globally smooth function vanishes identically. Its values
to the right prevent *ambient* analyticity at the included endpoint. -/
theorem exercise_10_5_6_obstruction :
    ContDiffOn ℝ ∞ expNegInvGlue (Iic 0) ∧
    (∀ k : ℕ, ∀ y ∈ Iic (0 : ℝ), 0 ≤ iteratedDerivWithin (k + 1) expNegInvGlue (Iic 0) y) ∧
    ¬ AnalyticAt ℝ expNegInvGlue 0 := by
  have he : EqOn expNegInvGlue (fun _ => 0) (Iic (0 : ℝ)) :=
    fun _ hy => expNegInvGlue.zero_of_nonpos hy
  refine ⟨contDiffOn_infty.mpr (fun n => (show ContDiff ℝ n expNegInvGlue from
    expNegInvGlue.contDiff).contDiffOn), ?_, expNegInvGlue.not_analyticAt_zero⟩
  intro k y hy
  rw [iteratedDerivWithin_congr (n := k + 1) he hy]
  simp [iteratedDerivWithin_const]

abbrev BernsteinCannotForceAmbientAnalyticityAtEndpoints := exercise_10_5_6_obstruction

theorem exercise_10_5_6_exp (c : ℝ) : AnalyticAt ℝ Real.exp c := by
  have hp : ∀ k : ℕ, ∀ y ∈ (Set.univ : Set ℝ), 0 ≤ iteratedDerivWithin (k + 1) Real.exp univ y := by
    intro k y _
    rw [iteratedDerivWithin_univ, iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
    exact (Real.exp_pos y).le
  exact exercise_10_5_6_corrected ordConnected_univ Real.contDiff_exp.contDiffOn hp c (by simp)

abbrev ExponentialAnalyticByBernstein := exercise_10_5_6_exp

end Bruckner.ElementaryRealAnalysis.Chapter10
