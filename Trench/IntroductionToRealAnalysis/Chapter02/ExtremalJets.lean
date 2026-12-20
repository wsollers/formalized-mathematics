import Trench.IntroductionToRealAnalysis.Chapter02.SeriesModels
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! §2.5. Isolating the first nonzero Taylor term. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02
noncomputable section
open Set Real Filter Topology
variable {n : ℕ} {a : ℝ} {f : ℝ → ℝ}

theorem leadingFactor (d : p082_l40 (n+1) f a)
    (z : ∀ k, 0 < k → k < n+1 → iteratedDeriv k f a = 0) :
    ∃ u : ℝ → ℝ, ContinuousAt u a ∧ u a = jet f a (n+1) ∧
      ∀ x, f x-f a = u x*(x-a)^(n+1) := by
  have e (x : ℝ) : p108_l19 f n a x = f a := by
    rw [(p108_l27 ..).1,p107_l35,Finset.sum_range_succ']
    have w : (∑ i ∈ Finset.range n, jet f a (i+1)*(x-a)^(i+1)) = 0 :=
      Finset.sum_eq_zero fun i m => by
        have := Finset.mem_range.mp m
        simp [jet,z (i+1) (by omega) (by omega)]
    rw [w]; simp [jet]
  obtain ⟨c,h,t⟩ := lemma_2_5_2 d
  refine ⟨fun x => jet f a (n+1)+p110_l03 f (n+1) a x,
    continuousAt_const.add c,by simp [h],fun x => ?_⟩
  have q := t x
  rw [expansionStep,e] at q
  linarith

theorem crossOdd (odd : Odd (n+1)) {u : ℝ → ℝ} (c : ContinuousAt u a)
    (p : u a ≠ 0) (e : ∀ x, f x-f a = u x*(x-a)^(n+1)) : ¬ IsLocalExtr f a := by
  have l : ∀ᶠ x in 𝓝[<] a, (x-a)^(n+1) < 0 := by
    filter_upwards [self_mem_nhdsWithin] with x (h : x < a)
    exact odd.pow_neg (sub_neg.mpr h)
  have r : ∀ᶠ x in 𝓝[>] a, 0 < (x-a)^(n+1) := by
    filter_upwards [self_mem_nhdsWithin] with x (h : a < x)
    exact pow_pos (sub_pos.mpr h) _
  have q (L : Filter ℝ) [L.NeBot] (m : L ≤ 𝓝 a)
      (t : ∀ᶠ x in L, u x*(x-a)^(n+1) < 0) : ¬ IsLocalMin f a := by
    intro h
    obtain ⟨x,hx,v⟩ := (t.and (h.filter_mono m)).exists
    linarith [e x]
  have w (L : Filter ℝ) [L.NeBot] (m : L ≤ 𝓝 a)
      (t : ∀ᶠ x in L, 0 < u x*(x-a)^(n+1)) : ¬ IsLocalMax f a := by
    intro h
    obtain ⟨x,hx,v⟩ := (t.and (h.filter_mono m)).exists
    linarith [e x]
  rw [IsLocalExtr,IsExtrFilter,not_or]
  rcases p.lt_or_gt with h|h
  · have z := c.eventually (gt_mem_nhds h)
    exact ⟨q _ nhdsWithin_le_nhds ((r.and (z.filter_mono nhdsWithin_le_nhds)).mono
      fun _ ⟨v,j⟩ => mul_neg_of_neg_of_pos j v),
      w _ nhdsWithin_le_nhds ((l.and (z.filter_mono nhdsWithin_le_nhds)).mono
      fun _ ⟨v,j⟩ => mul_pos_of_neg_of_neg j v)⟩
  · have z := c.eventually (lt_mem_nhds h)
    exact ⟨q _ nhdsWithin_le_nhds ((l.and (z.filter_mono nhdsWithin_le_nhds)).mono
      fun _ ⟨v,j⟩ => mul_neg_of_pos_of_neg j v),
      w _ nhdsWithin_le_nhds ((r.and (z.filter_mono nhdsWithin_le_nhds)).mono
      fun _ ⟨v,j⟩ => mul_pos j v)⟩

-- @111:63-66 OddLeadingTermExcludesExtrema
theorem theorem_2_5_3_a (d : p082_l40 (n+1) f a)
    (z : ∀ k, 0 < k → k < n+1 → iteratedDeriv k f a = 0)
    (o : Odd (n+1)) (p : iteratedDeriv (n+1) f a ≠ 0) : ¬ IsLocalExtr f a := by
  obtain ⟨u,c,v,e⟩ := leadingFactor d z
  exact crossOdd o c (by rw [v]; exact div_ne_zero p (by positivity)) e

-- @111:67-112:13 EvenLeadingTermClassifiesExtrema
theorem theorem_2_5_3_b (d : p082_l40 (n+1) f a)
    (z : ∀ k, 0 < k → k < n+1 → iteratedDeriv k f a = 0) (o : Even (n+1)) :
    (iteratedDeriv (n+1) f a < 0 → IsLocalMax f a) ∧
    (0 < iteratedDeriv (n+1) f a → IsLocalMin f a) := by
  obtain ⟨u,c,v,e⟩ := leadingFactor d z
  constructor
  · intro h
    have p : u a < 0 := by rw [v]; exact div_neg_of_neg_of_pos h (by positivity)
    filter_upwards [c.eventually (gt_mem_nhds p)] with x hx
    rw [← sub_nonpos,e]; exact mul_nonpos_of_nonpos_of_nonneg hx.le (o.pow_nonneg _)
  · intro h
    have p : 0 < u a := by rw [v]; exact div_pos h (by positivity)
    filter_upwards [c.eventually (lt_mem_nhds p)] with x hx
    rw [← sub_nonneg,e]; exact mul_nonneg hx.le (o.pow_nonneg _)

-- @112:13-13 SecondDerivativeTest
theorem p112_l13 (d : p082_l40 2 f a) (z : deriv f a = 0) :
    (iteratedDeriv 2 f a < 0 → IsLocalMax f a) ∧
    (0 < iteratedDeriv 2 f a → IsLocalMin f a) := by
  refine theorem_2_5_3_b (n := 1) d ?_ ⟨1,rfl⟩
  intro k hk h
  rw [show k = 1 by omega,iteratedDeriv_one,z]

-- @112:14-20 CubicExponentialStationaryButIncreasing
theorem example_2_5_4 :
    (∀ x : ℝ, HasDerivAt (fun y => exp (y^3)) (3*x^2*exp (x^3)) x) ∧
    (∀ x, HasDerivAt (fun y : ℝ => exp (y^3)) 0 x ↔ x = 0) ∧
    ∀ x, ¬ IsLocalExtr (fun y : ℝ => exp (y^3)) x := by
  have d (x : ℝ) : HasDerivAt (fun y => exp (y^3)) (3*x^2*exp (x^3)) x := by
    simpa [mul_comm] using (hasDerivAt_pow 3 x).exp
  refine ⟨d,fun x => ⟨fun h => ?_,by rintro rfl; simpa using d 0⟩,fun x => ?_⟩
  · simpa [(exp_pos _).ne'] using (d x).unique h
  · have m : StrictMono (fun y : ℝ => exp (y^3)) :=
      fun _ _ p => exp_lt_exp.mpr ((show Odd 3 by decide).strictMono_pow p)
    rintro (h|h)
    · obtain ⟨y,t,v⟩ := ((show ∀ᶠ y in 𝓝[<] x, y < x from self_mem_nhdsWithin).and
        (h.filter_mono nhdsWithin_le_nhds)).exists
      exact (m t).not_ge v
    · obtain ⟨y,t,v⟩ := ((show ∀ᶠ y in 𝓝[>] x, x < y from self_mem_nhdsWithin).and
        (h.filter_mono nhdsWithin_le_nhds)).exists
      exact (m t).not_ge v

-- @119:46-46 PositiveExponentialTimesSquare
theorem exercise_2_5_13_a : IsLocalMin (fun x : ℝ => x^2*exp (x^3)) 0 := by
  exact Eventually.of_forall fun x => by simp; positivity

-- @119:47-47 CubicTimesPositiveFactor
theorem exercise_2_5_13_b : ¬ IsLocalExtr (fun x : ℝ => x^3*exp (x^2)) 0 :=
  crossOdd (n := 2) (by decide) (u := fun x => exp (x^2)) (by fun_prop)
    (exp_pos _).ne' (fun x => by simp [mul_comm])

-- @119:48-49 QuadraticNumeratorMinimum
theorem exercise_2_5_13_c : IsLocalMin (fun x : ℝ => (1+x^2)/(1+x^3)) 0 := by
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one] with x hx
  have p := (show Odd 3 by decide).strictMono_pow hx.1
  norm_num at p ⊢
  exact (one_le_div (by linarith : 0 < 1+x^3)).mpr (by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx.2.le)])

-- @119:50-51 QuadraticDenominatorMaximum
theorem exercise_2_5_13_d : IsLocalMax (fun x : ℝ => (1+x^3)/(1+x^2)) 0 := by
  filter_upwards [Iio_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with x (hx : x < 1)
  norm_num
  exact (div_le_one (by positivity : 0 < 1+x^2)).mpr (by
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx.le)])

-- @119:52-52 SquareTimesCircularFactor
theorem exercise_2_5_13_e :
    IsLocalMin (fun x : ℝ => x^2*sin x^3+x^2*cos x) 0 := by
  have c : ContinuousAt (fun x => sin x^3+cos x) 0 := by fun_prop
  filter_upwards [c.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < sin 0^3+cos 0))]
    with x hx
  simpa [mul_add] using mul_nonneg (sq_nonneg x) hx.le

-- @119:53-53 SineWithNonzeroLinearTerm
theorem exercise_2_5_13_f :
    ¬ IsLocalExtr (fun x : ℝ => exp (x^2)*sin x) 0 := by
  intro h
  have t := theorem_2_3_7 (((hasDerivAt_pow 2 (0:ℝ)).exp).fun_mul (hasDerivAt_sin 0)) h
  norm_num at t

-- @119:54-54 SineOfSquareMinimum
theorem exercise_2_5_13_g : IsLocalMin (fun x : ℝ => exp x*sin (x^2)) 0 := by
  have c : ContinuousAt (fun x : ℝ => x^2) 0 := by fun_prop
  filter_upwards [c.eventually (gt_mem_nhds (by simpa using pi_pos : (0:ℝ)^2 < π))] with x hx
  simpa using mul_nonneg (exp_pos x).le (sin_nonneg_of_nonneg_of_le_pi (sq_nonneg x) hx.le)

-- @119:55-55 PositiveCurvatureExponentialCosine
theorem exercise_2_5_13_h : IsLocalMin (fun x : ℝ => exp (x^2)*cos x) 0 := by
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one] with x hx
  by_cases e : x = 0
  · simp [e]
  have w : x^2 ≤ 1 := by nlinarith [hx.1,hx.2]
  have t := one_sub_sq_div_two_lt_cos e
  have u := mul_le_mul (add_one_le_exp (x^2)) t.le (by linarith) (exp_pos _).le
  norm_num
  nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr w)]

-- @120:12-15 SineLinearError
theorem exercise_2_5_16_a (x : ℝ) (h : |x| < π/20) :
    |sin x-x| ≤ (π/20)^3/6 := by
  rw [abs_sub_comm]
  exact (abs_sub_sin_le x).trans (by gcongr)

-- @120:16-21 RootLinearError
theorem exercise_2_5_16_b (x : ℝ) (h : |x| < 1/8) :
    |√(1+x)-(1+x/2)| ≤ 1/448 := by
  obtain ⟨l,r⟩ := abs_lt.mp h
  have t := sq_sqrt (by linarith : 0 ≤ 1+x)
  have p := sqrt_nonneg (1+x)
  have q : x^2 ≤ (1/8:ℝ)^2 := by nlinarith
  have u : 7/4 ≤ 1+x/2+√(1+x) := by nlinarith
  rw [abs_le]
  constructor
  · by_contra! w
    nlinarith [mul_le_mul_of_nonneg_left u
      (show 0 ≤ 1+x/2-√(1+x) by linarith)]
  · nlinarith [sq_nonneg (√(1+x)-1)]

-- @563:48-49 RootErrorExceedsProposedBound
theorem answer_2_5_16_b_counterexample :
    ∃ x : ℝ, |x| < 1/8 ∧ 1/8^3 < |√(1+x)-(1+x/2)| := by
  refine ⟨-63/512,by norm_num,lt_of_lt_of_le ?_ (neg_le_abs _)⟩
  have u := sq_sqrt (by norm_num : (0:ℝ) ≤ 1+(-63/512))
  nlinarith [sqrt_nonneg (1+(-63/512))]

abbrev OddLeadingTermExcludesExtrema := @theorem_2_5_3_a
abbrev EvenLeadingTermClassifiesExtrema := @theorem_2_5_3_b
abbrev SecondDerivativeTest := @p112_l13
abbrev CubicExponentialStationaryButIncreasing := @example_2_5_4
abbrev PositiveExponentialTimesSquare := @exercise_2_5_13_a
abbrev CubicTimesPositiveFactor := @exercise_2_5_13_b
abbrev QuadraticNumeratorMinimum := @exercise_2_5_13_c
abbrev QuadraticDenominatorMaximum := @exercise_2_5_13_d
abbrev SquareTimesCircularFactor := @exercise_2_5_13_e
abbrev SineWithNonzeroLinearTerm := @exercise_2_5_13_f
abbrev SineOfSquareMinimum := @exercise_2_5_13_g
abbrev PositiveCurvatureExponentialCosine := @exercise_2_5_13_h
abbrev SineLinearError := @exercise_2_5_16_a
abbrev RootLinearError := @exercise_2_5_16_b
abbrev RootErrorExceedsProposedBound := @answer_2_5_16_b_counterexample

end
end Trench.IntroductionToRealAnalysis.Chapter02
