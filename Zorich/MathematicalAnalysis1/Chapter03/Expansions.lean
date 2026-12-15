import Zorich.MathematicalAnalysis1.Chapter03.Equivalence
import Zorich.MathematicalAnalysis1.Chapter03.Euler
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.TaylorSeries

namespace Zorich.MathematicalAnalysis1.Chapter03
noncomputable section
open Filter Topology Real Asymptotics

def falling (a : ℝ) (n : ℕ) := ∏ j ∈ Finset.range n, (a-j)

lemma rightSlit {z : ℂ} (h : z ∈ Metric.ball (0:ℂ) 1) : 1+z ∈ Complex.slitPlane := by
  have k : ‖z‖ < 1 := by simpa [Metric.mem_ball] using h
  left
  simp only [Complex.add_re,Complex.one_re]
  linarith [(abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt k)).1]

lemma shiftedDerivative (a : ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0:ℂ) 1) :
    iteratedDeriv n (fun w : ℂ => (1+w)^(a:ℂ)) z =
      (falling a n : ℂ)*(1+z)^((a:ℂ)-n) := by
  induction n generalizing z with
  | zero => simp [falling]
  | succ n ih =>
    have e : iteratedDeriv n (fun w : ℂ => (1+w)^(a:ℂ)) =ᶠ[𝓝 z]
        (fun w => (falling a n : ℂ)*(1+w)^((a:ℂ)-n)) :=
      (Metric.isOpen_ball.eventually_mem hz).mono fun _ k => ih k
    have d := (((hasDerivAt_id' z).const_add (1:ℂ)).cpow_const
      (c := (a:ℂ)-n) (rightSlit hz)).const_mul (falling a n : ℂ)
    rw [iteratedDeriv_succ,e.deriv_eq,d.deriv]
    simp only [falling,Finset.prod_range_succ]
    push_cast
    rw [show (a:ℂ)-((n:ℂ)+1) = a-n-1 by ring]
    ring

-- 165:29-33 claim ExponentialSeries | Absolute summation for every real argument.
theorem p165_l29 (x : ℝ) : HasSum (fun n : ℕ => x^n/n.factorial) (exp x) := by
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  exact (Real.summable_pow_div_factorial x).hasSum

-- 165:34-38 claim CosineSeries | Even powers with alternating signs.
theorem p165_l34 (x : ℝ) :
    HasSum (fun n : ℕ => (-1)^n*x^(2*n)/(2*n).factorial) (cos x) := Real.hasSum_cos x

-- 165:39-44 claim SineSeries | Odd powers with alternating signs.
theorem p165_l39 (x : ℝ) :
    HasSum (fun n : ℕ => (-1)^n*x^(2*n+1)/(2*n+1).factorial) (sin x) := Real.hasSum_sin x

-- 165:45-50 claim LogarithmSeries | The first exponent is one and the first sign positive.
theorem p165_l45 (x : ℝ) (p : |x| < 1) :
    HasSum (fun n : ℕ => (-1)^n*x^(n+1)/(n+1)) (log (1+x)) := by
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one (x := -x) (by simpa using p)).neg
  simp only [neg_neg, sub_neg_eq_add] at h
  convert! h using 1
  funext n
  change _ = -((-x)^(n+1)/(n+1))
  rw [show -x = (-1)*x by ring, mul_pow, pow_succ (-1:ℝ) n]
  ring

-- 165:51-58 claim BinomialSeries | Differentiate the branch on the unit disk and restrict the resulting series to reals.
theorem p165_l51 (a x : ℝ) (p : |x| < 1) :
    HasSum (fun n : ℕ => falling a n*x^n/n.factorial) ((1+x)^a) := by
  have d : DifferentiableOn ℂ (fun z : ℂ => (1+z)^(a:ℂ)) (Metric.ball 0 1) :=
    fun z hz => (((hasDerivAt_id' z).const_add (1:ℂ)).cpow_const (c := (a:ℂ))
      (rightSlit hz)).differentiableAt.differentiableWithinAt
  have u := Complex.hasSum_taylorSeries_on_ball d
    (show (x:ℂ) ∈ Metric.ball 0 1 by simpa [Metric.mem_ball] using p)
  have z : (0:ℂ) ∈ Metric.ball 0 1 := Metric.mem_ball_self one_pos
  have q : 0 ≤ 1+x := by linarith [(abs_lt.mp p).1]
  rw [← Complex.hasSum_ofReal,Complex.ofReal_cpow q,Complex.ofReal_add,Complex.ofReal_one]
  convert! u using 1
  funext n
  rw [shiftedDerivative a n z]
  simp [smul_eq_mul,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

def monomial (c : ℕ → ℝ) (d : ℕ → ℕ) (x : ℝ) (n : ℕ) := c n*x^(d n)

lemma tailBound {c : ℕ → ℝ} {d : ℕ → ℕ} (m : Monotone d) {F : ℝ → ℝ}
    (s : ∀ x : ℝ, |x| < 1 → HasSum (monomial c d x) (F x)) (N : ℕ) :
    (fun x => F x - ∑ i ∈ Finset.range N, monomial c d x i) =O[𝓝 0] (fun x => x^d N) := by
  let r : ℝ := 1/2
  have p : 0 < r := by norm_num [r]
  have q : r < 1 := by norm_num [r]
  let M (i : ℕ) := ‖monomial c d r (i+N)‖ / r^d N
  have t : Summable M := ((summable_nat_add_iff N).mpr
    (s r (by rwa [abs_of_pos p])).summable.norm).div_const _
  apply IsBigO.of_bound (∑' i, M i)
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) p] with x k
  have h : |x| < r := by simpa [Metric.mem_ball,Real.dist_eq] using k
  have u := s x (h.trans q)
  have b := (summable_nat_add_iff N).mpr u.summable
  rw [← u.tsum_eq,← u.summable.sum_add_tsum_nat_add N,add_sub_cancel_left,
    ← tsum_mul_right]
  apply (norm_tsum_le_tsum_norm b.norm).trans
  apply b.norm.tsum_le_tsum _ (t.mul_right _)
  intro i
  simp only [M,monomial,norm_mul,norm_pow,Real.norm_eq_abs,abs_of_pos p]
  have w := m (show N ≤ i+N by omega)
  have e : d (i+N) = d N + (d (i+N)-d N) := by omega
  rw [e,pow_add,pow_add,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have l := pow_le_pow_left₀ (abs_nonneg x) h.le (d (i+N)-d N)
  calc
    _ = (|c (i+N)| * |x|^d N*r^d N)*|x|^(d (i+N)-d N) := by ring
    _ ≤ (|c (i+N)| * |x|^d N*r^d N)*r^(d (i+N)-d N) :=
      mul_le_mul_of_nonneg_left l (by positivity)
    _ = _ := by ring

-- 165:62-68 claim ExponentialTruncation | Through degree n the remainder is of order at most x to n plus one.
theorem p165_l62 (n : ℕ) :
    (fun x => exp x-∑ i ∈ Finset.range (n+1), x^i/i.factorial) =O[𝓝 0] (fun x => x^(n+1)) :=
  Real.exp_sub_sum_range_isBigO_pow _

-- 165:69-75 claim CosineTruncation | Keep the next even power in the error.
theorem p165_l69 (k : ℕ) :
    (fun x => cos x-∑ i ∈ Finset.range (k+1), (-1)^i*x^(2*i)/(2*i).factorial)
      =O[𝓝 0] (fun x => x^(2*k+2)) := by
  simpa [monomial,div_mul_eq_mul_div,Nat.mul_add] using
    (tailBound (c := fun i => (-1:ℝ)^i/(2*i).factorial) (d := fun i => 2*i)
      (F := cos) (by intro i j h; dsimp only; omega)
      (fun x _ => by simpa [show monomial = (fun c d x n => c n * x ^ d n) from rfl,div_mul_eq_mul_div] using p165_l34 x) (k+1))

-- 165:76-83 claim SineTruncation | Keep the next odd power in the error.
theorem p165_l76 (k : ℕ) :
    (fun x => sin x-∑ i ∈ Finset.range (k+1), (-1)^i*x^(2*i+1)/(2*i+1).factorial)
      =O[𝓝 0] (fun x => x^(2*k+3)) := by
  simpa [monomial,div_mul_eq_mul_div,Nat.mul_add,add_assoc] using
    (tailBound (c := fun i => (-1:ℝ)^i/(2*i+1).factorial) (d := fun i => 2*i+1)
      (F := sin) (by intro i j h; dsimp only; omega)
      (fun x _ => by simpa [show monomial = (fun c d x n => c n * x ^ d n) from rfl,div_mul_eq_mul_div] using p165_l39 x) (k+1))

-- 165:84-91 claim LogTruncation | The logarithm prefix with n terms stops at degree n.
theorem p165_l84 (n : ℕ) :
    (fun x => log (1+x)-∑ i ∈ Finset.range n, (-1)^i*x^(i+1)/(i+1))
      =O[𝓝 0] (fun x => x^(n+1)) := by
  simpa [monomial,div_mul_eq_mul_div] using
    (tailBound (c := fun i => (-1:ℝ)^i/((i:ℝ)+1)) (d := fun i => i+1)
      (F := fun x => log (1+x)) (by intro i j h; dsimp only; omega)
      (fun x p => by simpa [show monomial = (fun c d x n => c n * x ^ d n) from rfl,div_mul_eq_mul_div] using p165_l45 x p) n)

-- 165:92-101 claim BinomialTruncation | Uniform remainder order for each fixed real exponent and degree.
theorem p165_l92 (a : ℝ) (n : ℕ) :
    (fun x : ℝ => (1+x)^a-∑ i ∈ Finset.range (n+1), falling a i*x^i/i.factorial)
      =O[𝓝 0] (fun x => x^(n+1)) := by
  simpa [monomial,div_mul_eq_mul_div] using
    (tailBound (c := fun i => falling a i/i.factorial) (d := id)
      (F := fun x => (1+x)^a) monotone_id
      (fun x p => by simpa [show monomial = (fun c d x n => c n * x ^ d n) from rfl,div_mul_eq_mul_div] using p165_l51 a x p) (n+1))

-- 165:102-104 claim LowerRemainderOrder | Drop one or more positive powers at the cost of a little-oh estimate.
theorem p165_l102 {f : ℝ → ℝ} {m n : ℕ} (k : m < n)
    (t : f =O[𝓝 0] (fun x => x^n)) : f =o[𝓝 0] (fun x => x^m) := by
  apply t.trans_isLittleO
  refine definition_3_2_19.mpr ⟨fun x => x^(n-m),?_,.of_forall fun x => ?_⟩
  · simpa [zero_pow (show n-m ≠ 0 by omega)] using
      (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).pow (n-m)
  simp [← pow_add,Nat.sub_add_cancel k.le]

lemma cosSlope : Tendsto (fun x : ℝ => (cos x-1)/x^2) puncture (𝓝 (-1/2)) := by
  have u := ((p165_l102 (m := 2) (by norm_num) (p165_l69 1)).tendsto_div_nhds_zero).mono_left
    (show puncture ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have t := u.sub_const (1/2)
  convert t.congr' ?_ using 1
  · congr 1 <;> norm_num
  filter_upwards [punctureNe] with x k
  norm_num [Finset.sum_range_succ,Nat.factorial]; field_simp <;> ring

-- 166:4-23 example CubicSineLimit | Subtract the linear term before dividing by the cube.
theorem example_3_2_43 : Tendsto (fun x : ℝ => (x-sin x)/x^3) puncture (𝓝 (1/6)) := by
  have u := ((p165_l102 (m := 3) (by norm_num) (p165_l76 1)).tendsto_div_nhds_zero).mono_left
    (show puncture ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have t := (tendsto_const_nhds (x := (1:ℝ)/6)).sub u
  rw [sub_zero] at t
  apply t.congr'
  filter_upwards [punctureNe] with x k
  norm_num [Finset.sum_range_succ,Nat.factorial]; field_simp <;> ring

def seventhIncrement (t : ℝ) := (1-t)/(1+t^3)

-- 166:24-131 example SeventhRootCosine | Normalize by the reciprocal variable; the two coefficients are one seventh and minus one half.
theorem example_3_2_44 :
    Tendsto (fun x : ℝ => x^2*(((x^3+x)/(1+x^3))^(1/7:ℝ)-cos (1/x))) infinityBase (𝓝 (9/14)) := by
  have e : Tendsto seventhIncrement puncture (𝓝 1) := by
    change Tendsto (fun x : ℝ => (1-x)/(1+x^3)) puncture (𝓝 1)
    simpa [Pi.div_def, Pi.sub_def] using ((tendsto_const_nhds (x := (1:ℝ))).sub punctureId).div
      ((punctureId.pow 3).const_add 1) (by norm_num)
  have k : Tendsto (fun t => t^2*seventhIncrement t) puncture puncture :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using (punctureId.pow 2).mul e,
      (punctureNe.and (e.eventually (eventually_ne_nhds one_ne_zero))).mono fun _ h =>
        mul_ne_zero (pow_ne_zero 2 h.1) h.2⟩
  have r := ((((example_3_2_40 (1/7)).1.comp k).mul e).sub cosSlope).comp farInv
  rw [show (1/7:ℝ)*1-(-1/2) = 9/14 by norm_num] at r
  apply r.congr'
  filter_upwards [farNe,farInv.eventually (e.eventually (eventually_ne_nhds one_ne_zero)),
    infinityTest.mpr ⟨1,fun x h => h⟩] with x h v p
  have d : 1+x^3 ≠ 0 := by
    have l : x+1 ≠ 0 := by
      intro k
      rw [show x = -1 by linarith] at p
      norm_num at p
    rw [show 1+x^3=(x+1)*(x^2-x+1) by ring]
    exact mul_ne_zero l (by nlinarith [sq_nonneg (x-1/2)])
  have w : (x^3+x)/(1+x^3) = 1+(1/x)^2*seventhIncrement (1/x) := by
    unfold seventhIncrement
    rw [show 1+(1/x)^3 = (1+x^3)/x^3 by field_simp <;> ring, div_div_eq_mul_div]
    field_simp [d] <;> ring
  simp only [Function.comp_apply,w]
  field_simp <;> ring

-- 166:132-197 example SecondEulerLimit | A second-order logarithm expansion gives the limiting exponent minus one half.
theorem example_3_2_45 :
    Tendsto (fun x : ℝ => (1/exp 1*(1+1/x)^x)^x) infinityBase (𝓝 (exp (-1/2))) := by
  have u := ((p165_l102 (m := 2) (by norm_num) (p165_l84 2)).tendsto_div_nhds_zero).comp
    (tendsto_nhdsWithin_iff.mp farInv).1
  have t := (u.sub_const (1/2)).rexp
  convert t.congr' ?_ using 1
  · congr 1 <;> norm_num
  filter_upwards [farNe,farInv.eventually (punctureId.eventually
    (eventually_gt_nhds (show (-1:ℝ) < 0 by norm_num)))] with x h k
  have p : 0 < 1+1/x := by change -1 < 1/x at k; linarith
  rw [Real.rpow_def_of_pos (show 0 < 1/exp 1*(1+1/x)^x by positivity),Real.log_mul
    (by positivity) (by positivity),Real.log_div one_ne_zero (exp_pos _).ne',Real.log_rpow p,
    log_exp,log_one]
  congr 1
  norm_num [Function.comp_def,Finset.sum_range_succ]; field_simp <;> ring

abbrev ExponentialSeries := @p165_l29
abbrev CosineSeries := @p165_l34
abbrev SineSeries := @p165_l39
abbrev LogarithmSeries := @p165_l45
abbrev BinomialSeries := @p165_l51
abbrev ExponentialTruncation := @p165_l62
abbrev CosineTruncation := @p165_l69
abbrev SineTruncation := @p165_l76
abbrev LogTruncation := @p165_l84
abbrev BinomialTruncation := @p165_l92
abbrev LowerRemainderOrder := @p165_l102
abbrev CubicSineLimit := @example_3_2_43
abbrev SeventhRootCosine := @example_3_2_44
abbrev SecondEulerLimit := @example_3_2_45

end
end Zorich.MathematicalAnalysis1.Chapter03
