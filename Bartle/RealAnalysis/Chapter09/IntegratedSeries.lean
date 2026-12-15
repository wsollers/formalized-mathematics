import Bartle.RealAnalysis.Chapter09.Binomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

namespace Bartle.RealAnalysis.Chapter09
noncomputable section
set_option maxRecDepth 2048
open Chapter03 Chapter07 Chapter08 Filter Topology Set Real
variable {x y k α : ℝ} {F : Family} {M : SeqR} {f : ℝ → ℝ}

theorem segmentAbs (h : y ∈ uIcc 0 x) : |y| ≤ |x| :=
  abs_le.mpr ⟨(le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le _)).trans h.1,
    h.2.trans (max_le (abs_nonneg _) (le_abs_self _))⟩

theorem integrateSeries (c : ∀ n, Continuous (F n)) (s : Summable M)
    (b : ∀ n y, y ∈ uIcc 0 x → ‖F n y‖ ≤ M n)
    (v : ∀ y ∈ uIcc 0 x, HasSum (fun n => F n y) (f y)) :
    Oriented f 0 x ∧ seriesLimit (fun n => J (F n) 0 x) (J f 0 x) := by
  have u : USum (zeroFamily F) f (uIcc 0 x) := by
    have t := uniformZero s b
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε p
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp t ε p] with n hn y hy
    rw [← (v y hy).tsum_eq]; exact hn y hy
  rcases lt_trichotomy 0 x with l|rfl|l
  · rw [uIcc_of_le l.le] at u
    obtain ⟨r,t⟩ := theorem_9_4_3 l
      (fun n _ => theorem_7_2_6 l (c (n-1)).continuousOn) u
    exact ⟨Or.inr (by simpa [min_eq_left l.le,max_eq_right l.le] using r),by
      exact t⟩
  · exact ⟨Or.inl rfl,by simp [seriesLimit,Lim,J]⟩
  · rw [uIcc_of_ge l.le] at u
    obtain ⟨r,t⟩ := theorem_9_4_3 l
      (fun n _ => theorem_7_2_6 l (c (n-1)).continuousOn) u
    refine ⟨Or.inr (by simpa [min_eq_right l.le,max_eq_left l.le] using r),?_⟩
    have e (g : ℝ → ℝ) : J g 0 x = -J g x 0 := intervalIntegral.integral_symm _ _
    simpa [sumsTo,p101_l37,ps,definition_3_7_1,zeroFamily,seriesLimit,e] using t.neg

theorem integrateMonomial (a x : ℝ) (n : ℕ) :
    J (fun y => a*y^n) 0 x = a*x^(n+1)/(n+1) := by
  rw [J,intervalIntegral.integral_const_mul,integral_pow]
  simp [mul_div_assoc]

-- 285:40-40 DirectGeometricLimit
theorem exercise_9_4_15 (p : |x| < 1) : seriesLimit (fun i => x^i) (1/(1-x)) := by
  have h := ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one p).sub_const 1).div_const (x-1)
  have z : x ≠ 1 := ((le_abs_self _).trans_lt p).ne
  rw [show ((0:ℝ)-1)/(x-1) = 1/(1-x) by rw [← neg_div_neg_eq]; ring_nf] at h
  exact h.congr' (.of_forall fun n => (geom_sum_eq z n).symm)

-- 387:42-43 IntegrateReflectedGeometric
theorem hint_9_4_16 (p : |x| < 1) :
    seriesLimit (fun n => (-1:ℝ)^n*x^(n+1)/(n+1)) (J (fun y => 1/(1+y)) 0 x) := by
  let G : Family := fun n y => (-1:ℝ)^n*y^n
  have h (y) (hy : y ∈ uIcc 0 x) : HasSum (fun n => G n y) (1/(1+y)) := by
    have q : |-y| < 1 := by rw [abs_neg]; exact (segmentAbs hy).trans_lt p
    have s := (summable_geometric_of_abs_lt_one q).hasSum
    rw [tendsto_nhds_unique s.tendsto_sum_nat (exercise_9_4_15 q)] at s
    convert s using 1 <;> try rfl
    · funext n; unfold G; rw [neg_eq_neg_one_mul y,mul_pow]
    · simp
  have w := integrateSeries (F := G) (fun n => by unfold G; fun_prop)
    (summable_geometric_of_lt_one (abs_nonneg x) p)
    (fun n y hy => by simp [G,abs_mul,abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (segmentAbs hy) _) h
  simpa [G,integrateMonomial,mul_div_assoc] using w.2

-- 285:42-46 LogarithmByIntegration
theorem exercise_9_4_16 (p : |x| < 1) :
    sumsTo (fun n => (-1:ℝ)^(n+1)*x^n/n) (log (1+x)) := by
  have l (y) (hy : y ∈ uIcc 0 x) : 0 < 1+y := by linarith [(abs_lt.mp ((segmentAbs hy).trans_lt p)).1]
  have d (y) (hy : y ∈ uIcc 0 x) : HasDerivAt (fun z => log (1+z)) (1/(1+y)) y :=
    ((hasDerivAt_id' y).const_add 1).log (l y hy).ne'
  have c : ContinuousOn (fun y => 1/(1+y)) (uIcc 0 x) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id) fun y hy => (l y hy).ne'
  have t := hint_9_4_16 p
  rw [J,intervalIntegral.integral_eq_sub_of_hasDerivAt d c.intervalIntegrable] at t
  change Lim (fun n => ∑ i ∈ Finset.range n, (-1:ℝ)^(i+1+1)*x^(i+1)/(↑(i+1:ℕ):ℝ)) _
  simpa [seriesLimit,pow_succ] using t

-- 285:54-57 ArcTangentSeries
theorem exercise_9_4_17 (p : |x| < 1) :
    HasSum (fun n : ℕ => (-1:ℝ)^n/(2*n+1)*x^(2*n+1)) (arctan x) := by
  simpa [div_mul_eq_mul_div] using Real.hasSum_arctan (x := x) (by simpa [Real.norm_eq_abs] using p)

theorem halfSum (p : |x| < 1) :
    HasSum (fun n => halfProduct n*x^(2*n)) (1/√(1-x^2)) := by
  have l : x^2 < 1 := by nlinarith [sq_abs x,abs_nonneg x]
  have h := p387_l49 (sq_nonneg _) l
  rw [show (-1/2:ℝ) = -(1/2) by ring,rpow_neg (by linarith),← sqrt_eq_rpow] at h
  simpa [one_div,pow_mul] using h

-- 285:58-60 ArcSineSeries
theorem exercise_9_4_18 (p : |x| < 1) :
    seriesLimit (fun n => halfProduct n*x^(2*n+1)/(2*n+1)) (arcsin x) := by
  have l (y) (hy : y ∈ uIcc 0 x) := (segmentAbs hy).trans_lt p
  have d (y) (hy : y ∈ uIcc 0 x) :=
    hasDerivAt_arcsin (abs_lt.mp (l y hy)).1.ne' (abs_lt.mp (l y hy)).2.ne
  have c : ContinuousOn (fun y => 1/√(1-y^2)) (uIcc 0 x) := by
    apply continuousOn_const.div (by fun_prop)
    intro y hy; exact (sqrt_pos.mpr (by nlinarith [l y hy,sq_abs y,abs_nonneg y])).ne'
  have h := (integrateSeries (F := fun n y => halfProduct n*y^(2*n)) (fun n => by fun_prop)
    (halfSum (x := |x|) (by simpa using p)).summable (fun n y hy => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (halfBound n).1,abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (segmentAbs hy) _) (halfBound n).1.le)
    (fun y hy => halfSum (l y hy))).2
  simp only [integrateMonomial,Nat.cast_mul,Nat.cast_ofNat] at h
  rw [J,intervalIntegral.integral_eq_sub_of_hasDerivAt d c.intervalIntegrable,arcsin_zero,sub_zero] at h
  exact h

-- 285:63-64 GaussianPrimitiveSeries
theorem exercise_9_4_19 (x : ℝ) : seriesLimit
    (fun n : ℕ => (-1:ℝ)^n*x^(2*n+1)/(n.factorial*(2*n+1))) (J (fun t => exp (-(t^2))) 0 x) := by
  let F : Family := fun n t => ((-1:ℝ)^n/n.factorial)*t^(2*n)
  have v (t : ℝ) (_ : t ∈ uIcc 0 x) : HasSum (fun n => F n t) (exp (-(t^2))) := by
    convert (example_9_4_14_b (-(t^2)) 0).2.2.2.2 using 1
    ext n; unfold F; rw [neg_pow,pow_mul]; ring
  have h := (integrateSeries (F := F) (fun n => by unfold F; fun_prop)
    (summable_pow_div_factorial (|x|^2)) (fun n y hy => by
      simp only [F,Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_neg,abs_one,one_pow,
        Nat.abs_cast,← pow_mul,one_div,← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (segmentAbs hy) _) (by positivity)) v).2
  convert h using 1
  ext n; unfold F; rw [integrateMonomial]; push_cast; simp only [div_eq_mul_inv,mul_inv_rev]; ring

-- 285:68-71 IncompleteEllipticIntegral
def p285_l68 (α k : ℝ) := J (fun x => (1-k^2*sin x^2)^(-1/2:ℝ)) 0 α
-- 285:68-71 EllipticIntegrability
theorem p285_l71 (α : ℝ) (h : |k| < 1) :
    Oriented (fun x => (1-k^2*sin x^2)^(-1/2:ℝ)) 0 α := by
  have c : Continuous (fun x => (1-k^2*sin x^2)^(-1/2:ℝ)) := by
    apply Continuous.rpow_const (by fun_prop)
    intro x; left
    have q : sin x^2 ≤ 1 := by nlinarith [abs_sin_le_one x,sq_abs (sin x),abs_nonneg (sin x)]
    nlinarith [mul_le_of_le_one_right (sq_nonneg k) q,sq_abs k,abs_nonneg k]
  by_cases e : 0=α
  · exact Or.inl e
  exact Or.inr (theorem_7_2_6 (min_lt_max.mpr e) c.continuousOn)

-- 387:49-51 SinePowerHalfPeriod
theorem hint_9_4_20 (n) : J (fun y => sin y^(2*n)) 0 (π/2) = π/2*halfProduct n := by
  induction n with
  | zero => simp [J,halfProduct]
  | succ n ih =>
    unfold J at *
    rw [Nat.mul_succ,integral_sin_pow,ih,halfStep,sin_zero,cos_pi_div_two,zero_pow (by omega)]
    push_cast; ring
-- 285:68-84 CompleteEllipticSeries
theorem exercise_9_4_20 (h : |k| < 1) :
    seriesLimit (fun n => π/2*(halfProduct n)^2*k^(2*n)) (p285_l68 (π/2) k) := by
  let F : Family := fun n t => halfProduct n*k^(2*n)*sin t^(2*n)
  have l : k^2 < 1 := by nlinarith [sq_abs k,abs_nonneg k]
  have q (t) : sin t^2 ≤ 1 := by nlinarith [abs_sin_le_one t,sq_abs (sin t),abs_nonneg (sin t)]
  have v (t : ℝ) (_ : t ∈ uIcc (0:ℝ) (π/2)) :
      HasSum (fun n => F n t) ((1-k^2*sin t^2)^(-1/2:ℝ)) := by
    simpa [F,mul_pow,pow_mul,mul_assoc] using p387_l49 (mul_nonneg (sq_nonneg k) (sq_nonneg (sin t)))
      ((mul_le_of_le_one_right (sq_nonneg _) (q t)).trans_lt l)
  have t := (integrateSeries (F := F) (fun n => by unfold F; fun_prop)
    (summable_geometric_of_lt_one (sq_nonneg _) l) (fun n y _ => by
      dsimp only [F]; rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (halfBound n).1,abs_pow,abs_pow,
        show |k|^(2*n) = (k^2)^n by rw [pow_mul,sq_abs]]
      exact (mul_le_of_le_one_right (mul_nonneg (halfBound n).1.le (pow_nonneg (sq_nonneg _) _)) (pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _))).trans
        (mul_le_of_le_one_left (by positivity) (halfBound n).2)) v).2
  convert t using 1 <;> try rfl
  ext n; unfold F J; rw [intervalIntegral.integral_const_mul,← J,hint_9_4_20]; ring

abbrev DirectGeometricLimit := @exercise_9_4_15
abbrev IntegrateReflectedGeometric := @hint_9_4_16
abbrev LogarithmByIntegration := @exercise_9_4_16
abbrev ArcTangentSeries := @exercise_9_4_17
abbrev ArcSineSeries := @exercise_9_4_18
abbrev GaussianPrimitiveSeries := @exercise_9_4_19
abbrev IncompleteEllipticIntegral := @p285_l68
abbrev EllipticIntegrability := @p285_l71
abbrev SinePowerHalfPeriod := @hint_9_4_20
abbrev CompleteEllipticSeries := @exercise_9_4_20

end
end Bartle.RealAnalysis.Chapter09
