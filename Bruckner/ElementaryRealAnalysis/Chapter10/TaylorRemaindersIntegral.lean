import Bruckner.ElementaryRealAnalysis.Chapter07.Taylor
import Bruckner.ElementaryRealAnalysis.Chapter07.TaylorIntegral
import Bruckner.ElementaryRealAnalysis.Chapter08.ContinuousIntegral
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannLebesgue
import Bruckner.ElementaryRealAnalysis.Chapter10.TaylorRemainders
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! §10.5, PDF 641 and 643–645. We use the tagged Riemann integral of
Theorem 7.45 and identify its value with the signed interval integral.
The estimate on a single segment and the neighborhood assertion are distinct. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Filter Set
open Chapter03 (OrderedSum)
open Chapter07 (TaylorPolynomial TaylorRemainder)
open Chapter07.TaylorAux (Jet)
open Chapter08 (OrientedRiemannIntegral)
open scoped Topology ContDiff

variable {I : Set ℝ} {f : ℝ → ℝ} {c x M : ℝ} {n : ℕ}

private theorem smoothJet (ho : IsOpen I) (hf : ContDiffOn ℝ ∞ f I) (n : ℕ) :
    Jet f n I := by
  have hs (k : ℕ) : ContDiffOn ℝ ∞ (iteratedDeriv k f) I := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hf
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ((contDiffOn_infty_iff_deriv_of_isOpen ho).mp ih).2
  intro k _ t ht
  rw [iteratedDeriv_succ]
  have hd := ((contDiffOn_infty_iff_deriv_of_isOpen ho).mp (hs k)).1
  exact ((hd t ht).differentiableAt (ho.mem_nhds ht)).hasDerivAt

theorem p641_l12 (ho : IsOpen I) (hI : OrdConnected I) (hf : ContDiffOn ℝ ∞ f I)
    (hc : c ∈ I) (hx : x ∈ I) (n : ℕ) :
    ∃ z, (z ∈ uIoo c x ∨ (c = x ∧ z = c)) ∧
      f x = TaylorPolynomial f n c x +
        iteratedDeriv (n + 1) f z / ((n + 1).factorial : ℝ) * (x - c) ^ (n + 1) := by
  obtain ⟨z, hz, hr⟩ := Chapter07.theorem_7_43 ho hI (smoothJet ho hf n) hc hx
  exact ⟨z, hz, by rw [← hr]; exact Chapter07.p489_l11 f n c x⟩

abbrev TaylorExpansionWithAnIntermediateDerivative := @p641_l12

private theorem orientedIntegralEq {g : ℝ → ℝ} {J : ℝ}
    (hi : OrientedRiemannIntegral g c x J) : J = ∫ t in c..x, g t := by
  unfold OrientedRiemannIntegral Chapter08.p492_l15 at hi
  split_ifs at hi with hcx hxc
  · exact (Chapter08.theorem_8_17_value hi).2
  · rw [intervalIntegral.integral_symm x c, ← (Chapter08.theorem_8_17_value hi).2, neg_neg]
  · have he := le_antisymm (not_lt.mp hcx) (not_lt.mp hxc)
    rw [he, intervalIntegral.integral_same]
    exact hi

private theorem integralRemainder (ho : IsOpen I) (hI : OrdConnected I)
    (hf : Jet f n I) (hd : ContinuousOn (iteratedDeriv (n + 1) f) I)
    (hc : c ∈ I) (hx : x ∈ I) :
    OrientedRiemannIntegral (fun t => iteratedDeriv (n + 1) f t * (x - t) ^ n) c x
      (∫ t in c..x, iteratedDeriv (n + 1) f t * (x - t) ^ n) ∧
    TaylorRemainder f n c x = 1 / (n.factorial : ℝ) *
      ∫ t in c..x, iteratedDeriv (n + 1) f t * (x - t) ^ n := by
  obtain ⟨J, hJ, hr⟩ := Chapter07.theorem_7_45 ho hI hf
    (fun _ ha _ hb hab => Chapter08.p533_l42 hab (hd.mono (hI.out ha hb))) hc hx
  have he := orientedIntegralEq hJ
  rw [he] at hr hJ
  exact ⟨hJ, hr⟩

theorem p641_l17 (ho : IsOpen I) (hI : OrdConnected I) (hf : ContDiffOn ℝ ∞ f I)
    (hc : c ∈ I) (hx : x ∈ I) (n : ℕ) :
    OrientedRiemannIntegral (fun t => iteratedDeriv (n + 1) f t * (x - t) ^ n) c x
      (∫ t in c..x, iteratedDeriv (n + 1) f t * (x - t) ^ n) ∧
    f x = TaylorPolynomial f n c x + 1 / (n.factorial : ℝ) *
      ∫ t in c..x, iteratedDeriv (n + 1) f t * (x - t) ^ n := by
  have hd : ContinuousOn (iteratedDeriv (n + 1) f) I :=
    fun t ht => (smoothJet ho hf (n + 1) (n + 1) le_rfl t ht).continuousAt.continuousWithinAt
  obtain ⟨hi, hr⟩ := integralRemainder ho hI (smoothJet ho hf n) hd hc hx
  exact ⟨hi, by rw [← hr]; exact Chapter07.p489_l11 f n c x⟩

abbrev TaylorExpansionWithOrientedIntegral := @p641_l17

theorem p643_l24 (ho : IsOpen I) (hI : OrdConnected I) (hf : ContDiffOn ℝ ∞ f I)
    (hc : c ∈ I) (hx : x ∈ I) (n : ℕ) :
    |TaylorRemainder f n c x| = |1 / (n.factorial : ℝ) *
      ∫ t in c..x, iteratedDeriv (n + 1) f t * (x - t) ^ n| := by
  rw [TaylorRemainder, Chapter07.p490_l29, (p641_l17 ho hI hf hc hx n).2,
    add_sub_cancel_left]

abbrev AbsoluteIntegralRemainderIdentity := @p643_l24

/-- In the reversed integral the absolute kernel is `(t - x)^n`.
This avoids dropping the sign of an odd power before taking absolute values. -/
private theorem integralKernelEstimate {g : ℝ → ℝ} (n : ℕ)
    (hb : ∀ t ∈ uIcc c x, |g t| ≤ M) :
    |∫ t in c..x, g t * (x - t) ^ n| ≤ M * |x - c| ^ (n + 1) / ((n : ℝ) + 1) := by
  rw [← Real.norm_eq_abs]
  rcases le_total c x with h | h
  · rw [uIcc_of_le h] at hb
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    calc
      _ ≤ ∫ t in c..x, M * (x - t) ^ n := by
        refine intervalIntegral.norm_integral_le_of_norm_le h ?_
          ((show Continuous (fun t => M * (x - t) ^ n) by fun_prop).intervalIntegrable c x)
        refine Eventually.of_forall fun t ht => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (sub_nonneg.mpr ht.2)]
        exact mul_le_mul_of_nonneg_right (hb t (Ioc_subset_Icc_self ht))
          (pow_nonneg (sub_nonneg.mpr ht.2) _)
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_left (fun t : ℝ => t ^ n) x, sub_self,
          integral_pow, zero_pow (Nat.succ_ne_zero n)]
        ring
  · rw [uIcc_of_ge h] at hb
    rw [intervalIntegral.integral_symm x c, norm_neg, abs_sub_comm x c,
      abs_of_nonneg (sub_nonneg.mpr h)]
    calc
      _ ≤ ∫ t in x..c, M * (t - x) ^ n := by
        refine intervalIntegral.norm_integral_le_of_norm_le h ?_
          ((show Continuous (fun t => M * (t - x) ^ n) by fun_prop).intervalIntegrable x c)
        refine Eventually.of_forall fun t ht => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_sub_comm x t,
          abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
        exact mul_le_mul_of_nonneg_right (hb t (Ioc_subset_Icc_self ht))
          (pow_nonneg (sub_nonneg.mpr ht.1.le) _)
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right (fun t : ℝ => t ^ n) x, sub_self,
          integral_pow, zero_pow (Nat.succ_ne_zero n)]
        ring

theorem p644_l04 (ho : IsOpen I) (hI : OrdConnected I) (hf : ContDiffOn ℝ ∞ f I)
    (hc : c ∈ I) (hx : x ∈ I) (n : ℕ)
    (hb : ∀ t ∈ uIcc c x, |iteratedDeriv (n + 1) f t| ≤ M) :
    |TaylorRemainder f n c x| ≤ M * |x - c| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rw [p643_l24 ho hI hf hc hx n, abs_mul, abs_of_pos (by positivity :
    0 < 1 / (n.factorial : ℝ))]
  refine (mul_le_mul_of_nonneg_left (integralKernelEstimate n hb)
    (by positivity : 0 ≤ 1 / (n.factorial : ℝ))).trans_eq ?_
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hs : 0 < (n : ℝ) + 1 := by positivity
  field_simp <;> ring

abbrev IntegratedTaylorErrorBoundForEitherOrientation := @p644_l04

theorem p644_l56 (M y : ℝ) :
    Tendsto (fun n : ℕ => M * y ^ (n + 1) / ((n + 1).factorial : ℝ)) atTop (𝓝 0) := by
  simpa only [Function.comp_apply, mul_div_assoc, mul_zero] using
    ((FloorSemiring.tendsto_pow_div_factorial_atTop y).comp (tendsto_add_atTop_nat 1)).const_mul M

abbrev FixedPowerOverSuccessorFactorialVanishes := p644_l56

theorem theorem_10_28_segment (ho : IsOpen I) (hI : OrdConnected I)
    (hf : ContDiffOn ℝ ∞ f I) (hc : c ∈ I) (hx : x ∈ I) (_hM : 0 < M)
    (hb : ∀ m : ℕ, 0 < m → ∀ t ∈ uIcc c x, |iteratedDeriv m f t| ≤ M) :
    Tendsto (fun n => TaylorRemainder f n c x) atTop (𝓝 0) ∧
    OrderedSum (fun k => iteratedDeriv k f c / (k.factorial : ℝ) * (x - c) ^ k) (f x) := by
  have ht : Tendsto (fun n => TaylorRemainder f n c x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero (fun n => abs_nonneg _) (fun n =>
      p644_l04 ho hI hf hc hx n (hb (n + 1) (Nat.succ_pos n))) (p644_l56 M |x - c|)
  exact ⟨ht, (p640_l38_point f c x).mpr ht⟩

abbrev BoundedDerivativesGiveTaylorSumAtTheSegmentEndpoint := @theorem_10_28_segment

theorem exercise_10_5_5 (ho : IsOpen I) (hI : OrdConnected I) (hf : ContDiffOn ℝ ∞ f I)
    (hc : c ∈ I) (hx : x ∈ I) (hxc : x < c) (hM : 0 < M)
    (hb : ∀ m : ℕ, 0 < m → ∀ t ∈ Icc x c, |iteratedDeriv m f t| ≤ M) :
    (∀ n : ℕ, |TaylorRemainder f n c x| ≤ M * (c - x) ^ (n + 1) /
      ((n + 1).factorial : ℝ)) ∧
    Tendsto (fun n => TaylorRemainder f n c x) atTop (𝓝 0) ∧
    OrderedSum (fun k => iteratedDeriv k f c / (k.factorial : ℝ) * (x - c) ^ k) (f x) := by
  rw [← uIcc_of_ge hxc.le] at hb
  refine ⟨fun n => ?_, theorem_10_28_segment ho hI hf hc hx hM hb⟩
  have he := p644_l04 ho hI hf hc hx n (hb (n + 1) (Nat.succ_pos n))
  rwa [abs_sub_comm x c, abs_of_pos (sub_pos.mpr hxc)] at he

abbrev LeftHandTaylorEstimateByReversingTheIntegral := @exercise_10_5_5

/-- The bound can depend on the endpoint, but every endpoint of a
neighborhood must be accounted for. Only after identifying the ordered
sum on `I` do we pass to a scalar power series germ. -/
theorem theorem_10_28_corrected (ho : IsOpen I) (hI : OrdConnected I)
    (hf : ContDiffOn ℝ ∞ f I) (hc : c ∈ I)
    (hb : ∀ x ∈ I, ∃ M > 0, ∀ m : ℕ, 0 < m → ∀ t ∈ uIcc c x, |iteratedDeriv m f t| ≤ M) :
    RepresentsOn (TaylorCoefficients f c) c f I ∧
      AnalyticAt ℝ f c := by
  have hr : RepresentsOn (TaylorCoefficients f c) c f I := by
    intro x hx
    obtain ⟨M, hM, h⟩ := hb x hx
    exact (theorem_10_28_segment ho hI hf hc hx hM h).2
  exact ⟨hr, (definition_10_27_iff f c).mpr ⟨I, ho.mem_nhds hc, hr⟩⟩

abbrev SegmentBoundsThroughoutANeighborhoodGiveAnalyticity := @theorem_10_28_corrected

private theorem glueVanishes {t : ℝ} (ht : t ≤ 0) (m : ℕ) :
    iteratedDeriv m expNegInvGlue t = 0 := by
  have hp (p : Polynomial ℝ) :
      iteratedDeriv m (fun y => p.eval y⁻¹ * expNegInvGlue y) t = 0 := by
    induction m generalizing p with
    | zero => simp [expNegInvGlue.zero_of_nonpos ht]
    | succ m ih =>
      rw [iteratedDeriv_succ',
        funext (fun y => (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p y).deriv)]
      exact ih _
  simpa only [Polynomial.eval_one, one_mul] using hp 1

/-- Even a nondegenerate segment does not suffice: this smooth function
vanishes to every order on the left but is positive everywhere on the right. -/
theorem theorem_10_28_obstruction :
    ContDiff ℝ ∞ expNegInvGlue ∧
    (∀ m : ℕ, ∀ t ∈ Icc (-1 : ℝ) 0, |iteratedDeriv m expNegInvGlue t| ≤ 1) ∧
    Tendsto (fun n => TaylorRemainder expNegInvGlue n 0 (-1)) atTop (𝓝 0) ∧
    ¬ AnalyticAt ℝ expNegInvGlue 0 := by
  have hs : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  have hb (m : ℕ) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 0) :
      |iteratedDeriv m expNegInvGlue t| ≤ 1 := by
    rw [glueVanishes ht.2 m, abs_zero]
    exact zero_le_one
  exact ⟨hs, hb, (exercise_10_5_5 isOpen_univ ordConnected_univ hs.contDiffOn
    (mem_univ 0) (mem_univ (-1)) (by norm_num) zero_lt_one (fun m _ => hb m)).2.1,
    expNegInvGlue.not_analyticAt_zero⟩

abbrev OneBoundedSegmentDoesNotImplyAnalyticity := theorem_10_28_obstruction

theorem example_10_29 (c : ℝ) :
    ContDiff ℝ ∞ Real.exp ∧
    (∀ n : ℕ, ∀ t ∈ Icc (c - 1) (c + 1), |iteratedDeriv n Real.exp t| = Real.exp t ∧
      Real.exp t ≤ Real.exp (c + 1)) ∧ AnalyticAt ℝ Real.exp c := by
  have hs : ContDiff ℝ ∞ Real.exp := Real.contDiff_exp
  have hb (n : ℕ) (t : ℝ) (ht : t ∈ Icc (c - 1) (c + 1)) :
      |iteratedDeriv n Real.exp t| = Real.exp t ∧ Real.exp t ≤ Real.exp (c + 1) := by
    rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp, abs_of_pos (Real.exp_pos _)]
    exact ⟨rfl, Real.exp_le_exp.mpr ht.2⟩
  have hc : c ∈ Ioo (c - 1) (c + 1) := by constructor <;> linarith
  refine ⟨hs, hb, (theorem_10_28_corrected isOpen_Ioo ordConnected_Ioo hs.contDiffOn hc ?_).2⟩
  intro x hx
  refine ⟨Real.exp (c + 1), Real.exp_pos _, fun n _ t ht => ?_⟩
  have ht' := Ioo_subset_Icc_self (ordConnected_Ioo.uIcc_subset hc hx ht)
  exact (hb n t ht').1.trans_le (hb n t ht').2

abbrev ExponentialAnalyticAtEveryCenterByTaylorBounds := example_10_29

theorem example_10_29_zero :
    (∀ n : ℕ, ∀ t ∈ Icc (-1 : ℝ) 1, |iteratedDeriv n Real.exp t| ≤ Real.exp 1) ∧
      AnalyticAt ℝ Real.exp 0 := by
  obtain ⟨_, hb, ha⟩ := example_10_29 0
  simp only [zero_sub, zero_add] at hb
  exact ⟨fun n t ht => (hb n t ht).1.trans_le (hb n t ht).2, ha⟩

abbrev UnitIntervalExponentialBoundAndAnalyticityAtZero := example_10_29_zero

theorem exercise_10_5_2 (ho : IsOpen I) (hI : OrdConnected I) (hf : Jet f n I)
    (hd : ContinuousOn (iteratedDeriv (n + 1) f) I) (h0 : (0 : ℝ) ∈ I) (hx : x ∈ I) :
    Chapter08.HasRiemannIntegral (fun s => iteratedDeriv (n + 1) f (s * x) * (1 - s) ^ n)
      0 1 (∫ s in (0 : ℝ)..1, iteratedDeriv (n + 1) f (s * x) * (1 - s) ^ n) ∧
    f x = (∑ k ∈ Finset.range (n + 1), iteratedDeriv k f 0 / (k.factorial : ℝ) * x ^ k) +
      x ^ (n + 1) / (n.factorial : ℝ) *
        ∫ s in (0 : ℝ)..1, iteratedDeriv (n + 1) f (s * x) * (1 - s) ^ n := by
  let g (t : ℝ) := iteratedDeriv (n + 1) f t * (x - t) ^ n
  let G (s : ℝ) := iteratedDeriv (n + 1) f (s * x) * (1 - s) ^ n
  have hm : MapsTo (fun s => s * x) (Icc (0 : ℝ) 1) I := by
    intro s hs
    apply hI.uIcc_subset h0 hx
    rcases le_total 0 x with h | h
    · rw [uIcc_of_le h]
      exact ⟨mul_nonneg hs.1 h, mul_le_of_le_one_left h hs.2⟩
    · rw [uIcc_of_ge h]
      exact ⟨by nlinarith [hs.2], mul_nonpos_of_nonneg_of_nonpos hs.1 h⟩
  have hg : ContinuousOn G (Icc 0 1) := by
    unfold G
    exact (hd.comp' (show ContinuousOn (fun s => s * x) (Icc (0 : ℝ) 1) by fun_prop) hm).mul
      (show ContinuousOn (fun s : ℝ => (1 - s) ^ n) (Icc 0 1) by fun_prop)
  refine ⟨(Chapter08.riemannIntegral_iff (Chapter08.p533_l42 zero_lt_one hg)).mpr rfl, ?_⟩
  have he : (∫ t in (0 : ℝ)..x, g t) = x * ((∫ s in (0 : ℝ)..1, G s) * x ^ n) := by
    have hi := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1) g x
    rw [zero_mul, one_mul, smul_eq_mul] at hi
    have hp (s : ℝ) : g (s * x) = G s * x ^ n := by
      unfold g G
      rw [show x - s * x = (1 - s) * x by ring, mul_pow, mul_assoc]
    simp_rw [hp] at hi
    rw [intervalIntegral.integral_mul_const] at hi
    exact hi.symm
  have hr := (integralRemainder ho hI hf hd h0 hx).2
  change TaylorRemainder f n 0 x = 1 / (n.factorial : ℝ) * ∫ t in (0 : ℝ)..x, g t at hr
  rw [Chapter07.p489_l11 f n 0 x, Chapter07.p489_l19, hr, he, pow_succ]
  simp only [sub_zero, G]
  ring

abbrev MaclaurinIntegralRescaledToTheUnitInterval := @exercise_10_5_2

end Bruckner.ElementaryRealAnalysis.Chapter10
