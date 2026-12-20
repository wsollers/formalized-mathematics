import Trench.IntroductionToRealAnalysis.Chapter07.Reversal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Lebl.BasicAnalysis1.Chapter05 (Has area continuousBridge)
open Lebl.BasicAnalysis2.Chapter10 (OnRegion RegionInt)
open MeasureTheory Filter Real Set
open scoped Topology

def capWeight (x : ℝ) := x*log (1+√(1-x^2))-x*log x

theorem exercise_7_2_22_corrected :
    (∀ x ∈ Ioc 0 1, Has (fun y => 1/√(x^2+y^2)) 0 (√(1-x^2))
      (log (1+√(1-x^2))-log x)) ∧
    capWeight 0 = 0 ∧ Has capWeight 0 1 (1/2) := by
  have c : Continuous capWeight :=
    (continuous_id.mul ((by fun_prop : Continuous (fun x : ℝ => 1+√(1-x^2))).log
      (fun x => by positivity))).sub continuous_mul_log
  refine ⟨?_,by simp [capWeight],?_⟩
  · intro x hx
    have p := hx.1
    have v (y : ℝ) : 0 < x^2+y^2 := by positivity
    have w : 0 ≤ 1-x^2 := by nlinarith [hx.2]
    refine calcArea (fun y => log (y+√(x^2+y^2))) (sqrt_nonneg _)
      (continuousOn_const.div (by fun_prop) (fun y _ => (sqrt_pos.mpr (v y)).ne')) ?_ ?_ ?_
    · intro y hy
      have r := sqrt_pos.mpr (v y)
      have t := add_pos hy.1 r
      convert! ((hasDerivAt_id' y).add ((((hasDerivAt_id' y).pow 2).const_add
        (x^2)).sqrt (v y).ne')).log t.ne' using 1
      all_goals norm_num [Pi.add_def,Pi.pow_def] <;> field_simp <;> ring
    · rw [sq_sqrt w,add_sub_cancel,Real.sqrt_one,add_comm _ (1:ℝ)]
      simp [sqrt_sq p.le]
    apply ContinuousOn.log (by fun_prop)
    exact fun y hy => (add_pos_of_nonneg_of_pos hy.1 (sqrt_pos.mpr (v y))).ne'
  refine calcArea (fun x => (x*capWeight x-√(1-x^2))/2) zero_le_one c.continuousOn ?_
    (by norm_num [capWeight]) ((continuous_id.mul c |>.sub (by fun_prop)).div_const 2).continuousOn
  intro x hx
  have p := hx.1
  have w : 0 < 1-x^2 := by nlinarith [hx.2]
  have s := sqrt_pos.mpr w
  have l := (((hasDerivAt_id' x).pow 2).const_sub 1).sqrt w.ne'
  have t := (hasDerivAt_id' x).mul ((l.const_add 1).log (by positivity))
  have q := (hasDerivAt_id' x).mul (hasDerivAt_log p.ne')
  unfold capWeight
  convert! (((hasDerivAt_id' x).mul (t.sub q)).sub l).div_const 2 using 1
  norm_num; field_simp
  linear_combination sq_sqrt w.le

def sineWeight (a x : ℝ) := a*sinc (a*x)
def squareMass (a R : ℝ) := RegionInt (region 0 R (fun _ => 0) (fun _ => R))
  (onPair fun x y => exp (-(x*y))*sin (a*x))

private lemma dampedBound {R C : ℝ} (p : 0 < R) (q : 0 ≤ C)
    {g : ℝ → ℝ} (c : Continuous g) (h : ∀ t : ℝ, |g t| ≤ C) :
    |∫ t in (0:ℝ)..R, exp (-(R*t))*g t| ≤ C/R := by
  have v : (∫ t in (0:ℝ)..R, exp (-(R*t))*C) = (1-exp (-(R*R)))*C/R := by
    let F := fun t => -exp (-(R*t))*C/R
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) _ (by
      apply Continuous.intervalIntegrable; fun_prop)]
    · simp [F]; ring
    intro t _
    convert! (((((hasDerivAt_id' t).const_mul R).neg.exp).neg.mul_const C).div_const R)
      using 1
    simp only [Pi.neg_apply,Pi.add_apply,Pi.mul_apply] <;> field_simp <;> ring
  apply (intervalIntegral.abs_integral_le_integral_abs p.le).trans
  apply le_trans (intervalIntegral.integral_mono_on p.le
    (by apply Continuous.intervalIntegrable; fun_prop)
    (g := fun t => exp (-(R*t))*C) (by apply Continuous.intervalIntegrable; fun_prop)
    (fun t _ => by rw [abs_mul,abs_of_pos (exp_pos _)]; gcongr; exact h t))
  rw [v]
  exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (exp_pos (-(R*R))).le q]) p.le

private lemma dampingVanishes {C : ℝ} (q : 0 ≤ C) {g : ℝ → ℝ → ℝ}
    (c : ∀ R, Continuous (g R)) (h : ∀ R t, |g R t| ≤ C) :
    Tendsto (fun R => ∫ t in (0:ℝ)..R, exp (-(R*t))*g R t) atTop (𝓝 0) := by
  have w : Tendsto (fun R : ℝ => C/R) atTop (𝓝 0) :=
    by simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul C
  have k := (eventually_gt_atTop (0:ℝ)).mono fun R p =>
    abs_le.mp (dampedBound p q (c R) (h R))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using w.neg) w
    (k.mono fun _ e => e.1) (k.mono fun _ e => e.2)

private def tailFactor (a R t : ℝ) := (t*sin (a*R)+a*cos (a*R))/(t^2+a^2)

theorem exercise_7_2_24 {a : ℝ} (p : 0 < a) :
    (∀ x : ℝ, x ≠ 0 → sineWeight a x = sin (a*x)/x) ∧
    (∀ R : ℝ, 0 < R → OnRegion (region 0 R (fun _ => 0) (fun _ => R))
      (onPair fun x y => exp (-(x*y))*sin (a*x))) ∧
    Tendsto (squareMass a) atTop (𝓝 (π/2)) ∧
    Tendsto (fun R => area (sineWeight a) 0 R) atTop (𝓝 (π/2)) := by
  have t (x : ℝ) : 0 < x^2+a^2 := by positivity
  have d (R : ℝ) : Continuous (tailFactor a R) :=
    Continuous.div (by fun_prop) (by fun_prop) (fun x => (t x).ne')
  have c : Continuous (sineWeight a) := continuous_const.mul (continuous_sinc.comp (by fun_prop))
  have w (x : ℝ) (k : x ≠ 0) : sineWeight a x = sin (a*x)/x := by
    rw [sineWeight,sinc_of_ne_zero (mul_ne_zero p.ne' k)]; field_simp
  have bound (R y : ℝ) : |tailFactor a R y| ≤ 2/a := by
    rw [tailFactor,abs_div,abs_of_pos (t y),div_le_div_iff₀ (t y) p]
    have m : |y*sin (a*R)+a*cos (a*R)| ≤ |y|+a := by
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_pos p]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))
        (mul_le_of_le_one_right p.le (abs_cos_le_one _))
    nlinarith [sq_nonneg (|y|-a),sq_abs y,mul_le_mul_of_nonneg_right m p.le,sq_nonneg y]
  have e (R : ℝ) (h : 0 < R) :
      squareMass a R = arctan (R/a)-(∫ y in (0:ℝ)..R, exp (-(R*y))*tailFactor a R y) ∧
      area (sineWeight a) 0 R = squareMass a R +
        (∫ x in (0:ℝ)..R, exp (-(R*x))*sineWeight a x) := by
    let F := fun x y => exp (-(x*y))*sin (a*x)
    obtain ⟨v,r,s⟩ := reverseRows (l := fun _ => 0) (u := fun _ => R)
      (m := fun _ => 0) (n := fun _ => R) (F := F)
      h.le (fun _ _ => h.le) continuous_const continuous_const
      (by unfold onPair F; fun_prop) h.le (fun _ _ => h.le) continuous_const continuous_const
      (fun _ _ => and_comm)
    have z : squareMass a R = v := r.2.2
    have Y (y : ℝ) : Has (fun x => F x y) 0 R
        (a/(y^2+a^2)-exp (-(R*y))*tailFactor a R y) := by
      refine calcArea (fun x => -exp (-(x*y))*tailFactor a x y) h.le
        (by unfold F; fun_prop) ?_ (by simp [tailFactor]; ring) (by unfold tailFactor; fun_prop)
      intro x _
      have m := ((hasDerivAt_id' x).const_mul a)
      have l := ((((hasDerivAt_id' x).mul_const y).neg.exp).neg).mul
        (((m.sin.const_mul y).add (m.cos.const_mul a)).div_const (y^2+a^2))
      unfold F tailFactor
      convert! l using 1
      have B := t y
      simp only [Pi.neg_apply,Pi.add_apply,Pi.mul_apply] <;> field_simp <;> ring
    have X (x : ℝ) : Has (F x) 0 R
        (sineWeight a x-exp (-(R*x))*sineWeight a x) := by
      refine calcArea (fun y => -exp (-(y*x))*sineWeight a x) h.le
        (by unfold F; fun_prop) ?_ (by simp; ring)
      intro y _
      convert! ((((hasDerivAt_id' y).mul_const x).neg.exp).neg.mul_const (sineWeight a x))
        using 1
      unfold F
      by_cases k : x = 0
      · simp [k]
      rw [w x k,mul_comm x y]; simp only [Pi.neg_apply]; field_simp <;> ring
    have L : Continuous (fun y => a/(y^2+a^2)) :=
      continuous_const.div (by fun_prop) (fun y => (t y).ne')
    have T : (∫ y in (0:ℝ)..R, a/(y^2+a^2)) = arctan (R/a) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => arctan (y/a))
        _ (L.intervalIntegrable _ _)]
      · simp
      intro y _
      convert! ((hasDerivAt_id' y).div_const a).arctan using 1
      have B := t y
      field_simp; ring
    have A := (Lebl.BasicAnalysis1.Chapter05.p188_l43 s.1.2.1
      (g := fun y => a/(y^2+a^2)-exp (-(R*y))*tailFactor a R y) (fun y _ => (Y y).2)).2
    have B := (Lebl.BasicAnalysis1.Chapter05.p188_l43 r.1.2.1
      (g := fun x => sineWeight a x-exp (-(R*x))*sineWeight a x) (fun x _ => (X x).2)).2
    have D := d R
    rw [s.1.2.2,continuousBridge h.le (by fun_prop),intervalIntegral.integral_sub
      (L.intervalIntegrable _ _) (by apply Continuous.intervalIntegrable; fun_prop),T] at A
    rw [r.1.2.2,continuousBridge h.le (by fun_prop),intervalIntegral.integral_sub
      (c.intervalIntegrable _ _) (by apply Continuous.intervalIntegrable; fun_prop)] at B
    rw [z,continuousBridge h.le c.continuousOn]
    exact ⟨A.symm,by linarith⟩
  have H : Tendsto (squareMass a) atTop (𝓝 (π/2)) := by
    have T := (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.atTop_div_const p)
    have U := T.sub (dampingVanishes (by positivity : 0 ≤ 2/a) d bound)
    rw [sub_zero] at U
    exact U.congr' ((eventually_gt_atTop 0).mono fun R h => (e R h).1.symm)
  have Y := H.add (dampingVanishes (g := fun _ => sineWeight a) p.le (fun _ => c)
    (fun _ x => by rw [sineWeight,abs_mul,abs_of_pos p]
                   exact mul_le_of_le_one_right p.le (abs_sinc_le_one _)))
  rw [add_zero] at Y
  refine ⟨w,?_,H,Y.congr' ((eventually_gt_atTop 0).mono fun R h => (e R h).2.symm)⟩
  intro R h
  exact (columnOrders (l := fun _ => 0) (u := fun _ => R)
    (F := fun x y => exp (-(x*y))*sin (a*x)) h.le (fun _ _ => h.le)
    continuous_const continuous_const (by unfold onPair; fun_prop)).2.1

abbrev CapWithWeightedEndpoint := @exercise_7_2_22_corrected -- 494:29-39
abbrev SineQuotientByTwoSquareLimits := @exercise_7_2_24 -- 494:70-85
end Trench.IntroductionToRealAnalysis.Chapter07
