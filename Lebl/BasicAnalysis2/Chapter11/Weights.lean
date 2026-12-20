import Lebl.BasicAnalysis2.Chapter11.Approximation
import Mathlib.Analysis.Calculus.ContDiff.Convolution

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter11
open Filter Set MeasureTheory Polynomial
open scoped Topology ContDiff

theorem p179_l25 {a b : ℝ} (h : a ≤ b) {f : ℝ → ℂ} (c : ContinuousOn f (Icc a b)) :
    ∃ g : ℝ → ℂ, Continuous g ∧ EqOn g (affineRemainder a b f) (Icc 0 1) ∧
      ∀ t ∉ Ioo (0:ℝ) 1, g t = 0 := by
  let u := fun x : ℝ => max 0 (min 1 x)
  have m (x) : u x ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
  have v : Continuous u := by unfold u; fun_prop
  have w : Continuous (fun x => f ((b-a)*u x+a)) := by
    apply c.comp_continuous (by fun_prop)
    intro x
    constructor <;> nlinarith [(m x).1,(m x).2]
  refine ⟨fun x => affineRemainder a b f (u x),?_,fun x hx => ?_,fun x hx => ?_⟩
  · exact (w.sub continuous_const).sub ((Complex.continuous_ofReal.comp v).mul continuous_const)
  · simp [u,min_eq_right hx.2,max_eq_right hx.1]
  dsimp only
  rcases le_or_gt x 0 with l|l
  · rw [show u x = 0 by exact max_eq_left ((min_le_right ..).trans l)]
    exact (p179_l16 a b f).1
  have r : 1 ≤ x := le_of_not_gt fun e => hx ⟨l,e⟩
  rw [show u x = 1 by simp [u,min_eq_left r]]
  exact (p179_l16 a b f).2
abbrev ContinuousPadding := @p179_l25 -- 179:24-25 Clamping the argument gives the continuous zero extension after removal of the chord.

private theorem translatedPower {K : Type*} [RCLike K] (k : ℕ) (g : ℝ → K) (h : Continuous g) :
    ∃ P : K[X], ∀ x : ℝ, P.eval (x:K) = ∫ t in (0:ℝ)..1, g t*((x:K)-t)^k := by
  induction k generalizing g with
  | zero => exact ⟨C (∫ t in (0:ℝ)..1, g t),fun _ => by simp⟩
  | succ k ih =>
    obtain ⟨P,hp⟩ := ih g h
    obtain ⟨Q,hq⟩ := ih (fun t => g t*t) (by fun_prop)
    refine ⟨P*X-Q,fun x => ?_⟩
    have i : Continuous (fun t : ℝ => g t*((x:K)-t)^k*x) := by fun_prop
    have j : Continuous (fun t : ℝ => g t*t*((x:K)-t)^k) := by fun_prop
    rw [eval_sub,eval_mul,eval_X,hp,hq,← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_sub (i.intervalIntegrable ..) (j.intervalIntegrable ..)]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only; rw [pow_succ]; ring

theorem p180_l44 {K : Type*} [RCLike K] (g : ℝ → K) (h : Continuous g) (Q : K[X]) :
    ∃ P : K[X], ∀ x : ℝ, P.eval (x:K) = ∫ t in (0:ℝ)..1, g t*Q.eval ((x:K)-t) := by
  induction Q using Polynomial.induction_on' with
  | monomial k r =>
    obtain ⟨P,p⟩ := translatedPower k (fun t => g t*r) (by fun_prop)
    exact ⟨P,fun x => by simpa [eval_monomial,mul_assoc] using p x⟩
  | add R S ih ik =>
    obtain ⟨P,p⟩ := ih
    obtain ⟨Q,q⟩ := ik
    refine ⟨P+Q,fun x => ?_⟩
    have i (T : K[X]) : Continuous (fun t : ℝ => g t*T.eval ((x:K)-t)) :=
      h.mul (T.continuous.comp (by fun_prop))
    simp_rw [eval_add,p,q,mul_add]
    exact (intervalIntegral.integral_add ((i R).intervalIntegrable ..)
      ((i S).intervalIntegrable ..)).symm
abbrev TranslatePolynomialUnderIntegral := @p180_l44 -- 180:44-181:5 Translated polynomial kernels yield polynomials over the same scalar field by recursion on powers.

theorem p181_l03 (g : ℝ → ℂ) (c : Continuous g) (n : ℕ) :
    ∃ P : ℂ[X], ∀ x : ℝ, P.eval (x:ℂ) = WeightedAverage g n x := by
  obtain ⟨P,h⟩ := p180_l44 g c (C (Normalization n : ℂ) * (1-X^2)^n)
  exact ⟨P,fun x => by simpa [WeightedAverage,p180_l06,DeltaPolynomial,p179_l33] using h x⟩
abbrev BumpProducesPolynomial := p181_l03 -- 181:3-5 Specialize the translation argument to the normalized even polynomial.

theorem p181_l08 (n : ℕ) :
    2/((n:ℝ)+1) ≤ ∫ t in (-1:ℝ)..1, (1-t^2)^n := by
  let f := fun t : ℝ => (1-t^2)^n
  have c : Continuous f := by unfold f; fun_prop
  have half : (∫ t in (-1:ℝ)..0, f t) = ∫ t in (0:ℝ)..1, f t := by
    simpa [f] using (intervalIntegral.integral_comp_neg (a := 0) (b := 1) f).symm
  have low : (∫ t in (0:ℝ)..1, (1-t)^n) ≤ ∫ t in (0:ℝ)..1, f t :=
    intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous (fun t : ℝ => (1-t)^n)).intervalIntegrable ..)
      (c.intervalIntegrable ..) fun t ht =>
        pow_le_pow_left₀ (sub_nonneg.mpr ht.2) (by nlinarith [ht.1,ht.2]) _
  rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^n) 1,sub_self,sub_zero,
    integral_pow,one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero] at low
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable (-1) 0)
    (c.intervalIntegrable 0 1),half]
  linarith [show 2/((n:ℝ)+1) = 2*(1/(n+1)) by ring]
abbrev BumpMassLowerBound := p181_l08 -- 181:8-27 Compare the positive half with the corresponding power of a linear tent.

theorem p181_l28 (n : ℕ) (p : 0 < n) : Normalization n ≤ ((n:ℝ)+1)/2 ∧ ((n:ℝ)+1)/2 ≤ n := by
  have e : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from p)
  have v := one_div_le_one_div_of_le (by positivity : 0 < 2/((n:ℝ)+1)) (p181_l08 n)
  exact ⟨by simpa [Normalization,p179_l26,one_div] using v,by linarith⟩
abbrev BumpNormalizationBound := p181_l28 -- 181:28-30 Inverting the positive mass bound gives at most linear growth from index one.

theorem p181_l36 {δ : ℝ} (d : 0 < δ) (u : δ < 1) :
    Tendsto (fun n : ℕ => (n:ℝ)*(1-δ^2)^n) atTop (𝓝 0) ∧
    ∀ n : ℕ, 0 < n → ∀ x : ℝ, δ ≤ |x| → |x| ≤ 1 →
      DeltaPolynomial n x ≤ n*(1-δ^2)^n := by
  have h : 0 ≤ 1-δ^2 := by nlinarith
  exact ⟨tendsto_self_mul_const_pow_of_lt_one h (by nlinarith),fun n hn x l r =>
    (p181_l30 n δ x d.le l r).trans (mul_le_mul_of_nonneg_right
      ((p181_l28 n hn).1.trans (p181_l28 n hn).2) (pow_nonneg h n))⟩
abbrev VanishingBumpTails := @p181_l36 -- 181:30-37 The normalized tails vanish uniformly away from the central peak.

variable {g : ℝ → ℂ}

theorem p181_l38 (z : ∀ t ∉ Ioo (0:ℝ) 1, g t = 0) (n : ℕ) {x : ℝ} (h : x ∈ Icc 0 1) :
    WeightedAverage g n x = ∫ t in (-1:ℝ)..1, g (x+t) * DeltaPolynomial n t := by
  let F := fun t => g t * DeltaPolynomial n (x-t)
  have w {a b : ℝ} (l : a ≤ 0) (r : 1 ≤ b) :
      (∫ t in a..b, F t) = ∫ t, F t := by
    rw [intervalIntegral.integral_of_le (by linarith),← integral_indicator measurableSet_Ioc]
    congr 1
    funext t
    by_cases ht : t ∈ Ioc a b
    · exact indicator_of_mem ht _
    have u : t ∉ Ioo (0:ℝ) 1 := fun k => ht ⟨l.trans_lt k.1,k.2.le.trans r⟩
    simp [ht,F,z t u]
  have eq (t : ℝ) : F (x+t) = g (x+t) * DeltaPolynomial n t := by
    simp [F,show x-(x+t) = -t by ring,(p179_l36 n).2.1 t]
  simp_rw [← eq]
  rw [intervalIntegral.integral_comp_add_left F x,w (by linarith [h.2]) (by linarith [h.1])]
  exact w le_rfl le_rfl
abbrev ShiftBumpWindow := @p181_l38 -- 181:38-51 Translation gives a fixed symmetric integration interval because the padded data vanish outside the unit interval.

theorem p181_l52 (c : Continuous g) (z : ∀ t ∉ Ioo (0:ℝ) 1, g t = 0) :
    TendstoUniformlyOn (WeightedAverage g) g atTop (Icc 0 1) := by
  obtain ⟨B,b⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1:ℝ) 2) c.continuousOn
  let M := |B|+1
  have mp : 0 < M := by unfold M; positivity
  have k (x) (hx : x ∈ Icc (-1:ℝ) 2) : ‖g x‖ ≤ M :=
    (b x hx).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε e => ?_
  obtain ⟨r,p,u⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (-1:ℝ) 2) c.continuousOn)
    (ε/2) (half_pos e)
  let δ := min r (1/2)
  obtain ⟨t,h⟩ := p181_l36 (show 0 < δ from lt_min p (by norm_num))
    (by unfold δ; exact lt_of_le_of_lt (min_le_right ..) (by norm_num))
  let tail := fun n : ℕ => (n:ℝ)*(1-δ^2)^n
  have v : Tendsto (fun n => 4*M*tail n) atTop (𝓝 0) := by simpa [tail] using t.const_mul (4*M)
  filter_upwards [eventually_gt_atTop 0,v.eventually (gt_mem_nhds (half_pos e))] with n hn small x hx
  let q := DeltaPolynomial n
  have qc : Continuous q := by unfold q DeltaPolynomial p179_l33; fun_prop
  have mass : (∫ t in (-1:ℝ)..1, q t) = 1 := (p179_l36 n).1
  have pos := (p179_l36 n).2.2
  have eq : WeightedAverage g n x - g x =
      ∫ t in (-1:ℝ)..1, (g (x+t)-g x)*q t := by
    rw [p181_l38 z n hx]
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) ..)
      (Continuous.intervalIntegrable (by fun_prop) ..),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal,mass]
    simp [q]
  rw [dist_comm,dist_eq_norm,eq]
  let upper := fun t => ε/2*q t+2*M*tail n
  have upperC : Continuous upper := by unfold upper; fun_prop
  apply lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le (g := upper)
    (by norm_num : (-1:ℝ) ≤ 1) _ (upperC.intervalIntegrable ..))
  · unfold upper
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (u := fun t => ε/2*q t) (by fun_prop) ..)
      intervalIntegrable_const,intervalIntegral.integral_const_mul,mass,intervalIntegral.integral_const,
      smul_eq_mul]
    linarith
  filter_upwards with t ht
  have mem : x ∈ Icc (-1:ℝ) 2 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have mem' : x+t ∈ Icc (-1:ℝ) 2 :=
    ⟨by linarith [hx.1,ht.1],by linarith [hx.2,ht.2]⟩
  have pq : 0 ≤ q t := pos _ (Ioc_subset_Icc_self ht)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pq]
  rcases lt_or_ge |t| δ with l|l
  · have j := u _ mem' _ mem (by simpa [Real.dist_eq] using l.trans_le (min_le_left ..))
    rw [dist_eq_norm] at j
    have tp : 0 ≤ tail n := by
      have d : 0 ≤ δ := le_min p.le (by norm_num)
      have w : δ ≤ 1/2 := min_le_right ..
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by nlinarith) n)
    exact (mul_le_mul_of_nonneg_right j.le pq).trans (le_add_of_nonneg_right (by positivity))
  have w := (norm_sub_le (g (x+t)) (g x)).trans (add_le_add (k _ mem') (k _ mem))
  exact (mul_le_mul (by linarith : ‖g (x+t)-g x‖ ≤ 2*M)
    (h n hn t l (abs_le.mpr ⟨ht.1.le,ht.2⟩)) pq (by positivity)).trans
      (le_add_of_nonneg_left (by positivity))
abbrev BumpUniformApproximation := @p181_l52 -- 181:52-182:32 Control the near error by half the tolerance times the kernel and the complementary error by a vanishing constant.

theorem p182_l34 (g : ℝ → ℂ) (h : Continuous g) (n : ℕ) :
    ContDiff ℝ ∞ (WeightedAverage g n) := by
  obtain ⟨P,k⟩ := p181_l03 g h n
  rw [← funext k]
  clear k
  induction P using Polynomial.induction_on' with
  | monomial m c => simp only [eval_monomial]; exact contDiff_const.mul (Complex.ofRealCLM.contDiff.pow m)
  | add P Q p q => simp only [eval_add]; exact p.add q
abbrev SmoothPolynomialAverage := p182_l34 -- 182:33-36 The actual kernel need not have compact support: the computed polynomial average is smooth.

abbrev p182_l35_left := @HasCompactSupport.contDiff_convolution_left
abbrev SmoothLeftFactor := @p182_l35_left -- 182:33-36 A smooth compactly supported left factor smooths a locally integrable right factor.
abbrev p182_l35_right := @HasCompactSupport.contDiff_convolution_right
abbrev SmoothRightFactor := @p182_l35_right -- 182:33-36 The symmetric smooth compact support result for the right factor.

theorem p182_l36_counterexample :
    let q := DeltaPolynomial 1
    let u := fun t : ℝ => max 0 (t*(1-t))
    let v := fun x : ℝ => ∫ t in (0:ℝ)..1, u t*q (x-t)
    Continuous u ∧ (∀ t ∉ Ioo (0:ℝ) 1, u t = 0) ∧
      (∀ x, (1-x^2)*deriv q x + 2*x*q x = 0) ∧
      (1-(1:ℝ)^2)*deriv v 1 + 2*1*v 1 ≠ 0 := by
  intro q u v
  have c : Continuous u := by unfold u; fun_prop
  refine ⟨c,fun t ht => ?_,fun x => ?_,?_⟩
  · apply max_eq_left
    rcases le_or_gt t 0 with h|h
    · exact mul_nonpos_of_nonpos_of_nonneg h (by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos h.le (sub_nonpos.mpr (le_of_not_gt fun j => ht ⟨h,j⟩))
  · have d : HasDerivAt q (Normalization 1 * (0-2*x)) x := by
      rw [show q = fun t => Normalization 1*(1-t^2) by funext t; simp [q,DeltaPolynomial,p179_l33]]
      simpa [Pi.sub_def] using!
        ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id' x).pow 2)).const_mul (Normalization 1)
    rw [d.deriv]
    simp [q,DeltaPolynomial,p179_l33]; ring
  have t : 0 < Normalization 1 := by
    exact inv_pos.mpr (lt_of_lt_of_le (by norm_num) (p181_l08 1))
  have r : 0 < v 1 := by
    have k := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f := fun _ => (0:ℝ)) (g := fun y => u y*q (1-y)) zero_lt_one continuousOn_const
      (by unfold q DeltaPolynomial p179_l33; fun_prop)
      (fun y hy => mul_nonneg (le_max_left ..)
        ((p179_l36 1).2.2 _ ⟨by linarith [hy.2],by linarith [hy.1]⟩))
      ⟨1/2,by norm_num,by norm_num [u,q,DeltaPolynomial,p179_l33]; positivity⟩
    simpa [v] using k
  norm_num
  exact r.ne'
abbrev VariableCoefficientFailure := p182_l36_counterexample -- 182:35-36 A variable-coefficient homogeneous equation forces vanishing at one, but convolution with a positive bump destroys that boundary value.

end Lebl.BasicAnalysis2.Chapter11
