import Zorich.MathematicalAnalysis1.Chapter03.EulerTranscendence
import Zorich.MathematicalAnalysis1.Chapter03.Tests
import Zorich.MathematicalAnalysis1.Chapter05.Taylor
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Real Set Topology Asymptotics Chapter03 Filter
variable {x a b : ℝ} {f : ℝ → ℝ}

-- 247:93-248:25 example SineTolerance | Sixth Maclaurin polynomial (zero sixth coefficient), uniform error below 10⁻³.
theorem example_5_3_11 (h : |x| ≤ 1) :
    |sin x-taylorWithinEval sin 6 (uIcc 0 x) 0 x| < 1/1000 := by
  by_cases z : x = 0
  · subst x; rw [taylorWithinEval_self]; norm_num
  obtain ⟨t,_,e⟩ := (example_5_3_5 6 z).2
  rw [← p238_l42,e,abs_div,abs_mul,abs_pow]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_one₀ (abs_sin_le_one _) (by positivity) (pow_le_one₀ (abs_nonneg _) h))
    (abs_nonneg _)) ?_
  norm_num [Nat.factorial]

private lemma mulContinuousBound {g h : ℝ → ℝ} (b : f =O[𝓝 0] g) (c : ContinuousAt h 0) :
    (fun t => f t * h t) =O[𝓝 0] g := by
  simpa only [mul_one] using b.mul (c.tendsto.isBigO_one ℝ)

private lemma readJet {n : ℕ} (c : ℕ → ℝ) (hc : ContDiffAt ℝ n f 0)
    (h : (fun x => f x - ∑ i ∈ Finset.range (n+1), c i * x^i)
      =o[𝓝 0] (fun x => x^n)) (k : ℕ) (hk : k ≤ n) :
    iteratedDeriv k f 0 = c k * k.factorial := by
  obtain ⟨s,hs,d⟩ := hc.contDiffOn le_rfl (by simp)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hs
  let E := Metric.ball (0:ℝ) r
  have he : E ∈ 𝓝 (0:ℝ) := Metric.ball_mem_nhds _ hr
  have ha : (0:ℝ) ∈ E := Metric.mem_ball_self hr
  have l : approach E 0 = 𝓝[≠] (0:ℝ) :=
    nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds he)
  have t := taylor_isLittleO (convex_ball _ _) ha (d.mono sub)
  rw [nhdsWithin_eq_nhds.mpr he] at t
  let b (i : ℕ) := iteratedDerivWithin i f E 0 / i.factorial
  have hb : (fun x => f x - ∑ i ∈ Finset.range (n+1), b i * (x-0)^i)
      =o[approach E 0] (fun x => (x-0)^n) := by
    apply (t.mono nhdsWithin_le_nhds).congr_left
    intro x
    rw [taylor_within_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [smul_eq_mul,b]
    ring
  have acc : accum E 0 := by unfold accum; rw [l]; infer_instance
  have e := proposition_5_3_3 acc b c hb (by
    simpa only [sub_zero] using (h.mono (show approach E 0 ≤ 𝓝 0 from nhdsWithin_le_nhds))) k hk
  unfold b at e
  rw [iteratedDerivWithin_eq_iteratedDeriv (Metric.isOpen_ball.uniqueDiffOn)
    (hc.of_le (by exact_mod_cast hk)) ha] at e
  exact (div_eq_iff (by positivity : (k.factorial:ℝ) ≠ 0)).mp e

-- 248:26-32 Example 12. Differentiate three times, then apply (5.77).
theorem example_5_3_12 :
    (∀ k ≤ 3, iteratedDeriv k tan 0 = ([0,1,0,2] : List ℝ)[k]!) ∧
    (fun x => tan x - (x + x^3/3)) =o[𝓝 0] (fun x => x^3) := by
  have near : ∀ᶠ x in 𝓝 (0:ℝ), cos x ≠ 0 :=
    continuous_cos.continuousAt.eventually_ne (by simp)
  have first : iteratedDeriv 1 tan = fun x => 1 / cos x^2 := by
    ext x
    simp [deriv_tan]
  have second (x : ℝ) (hx : cos x ≠ 0) :
      HasDerivAt (iteratedDeriv 1 tan) (2*sin x / cos x^3) x := by
    rw [first]
    convert! (hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_cos x).pow 2) (pow_ne_zero 2 hx) using 1
    field_simp
    simp only [Pi.pow_apply]
    ring
  have eq : iteratedDeriv 2 tan =ᶠ[𝓝 0] fun x => 2*sin x / cos x^3 := by
    filter_upwards [near] with x hx
    rw [iteratedDeriv_succ]
    exact (second x hx).deriv
  have third : ∀ᶠ x in 𝓝 (0:ℝ), HasDerivAt (iteratedDeriv 2 tan)
      (6*sin x^2 / cos x^4 + 2 / cos x^2) x := by
    filter_upwards [near,eq.eventuallyEq_nhds] with x hx e
    apply HasDerivAt.congr_of_eventuallyEq _ e
    convert! (((hasDerivAt_sin x).const_mul 2).div ((hasDerivAt_cos x).pow 3)
      (pow_ne_zero 3 hx)) using 1
    field_simp
    simp only [Pi.pow_apply]
    ring
  have j1 : iteratedDeriv 1 tan 0 = 1 := by simp [first]
  have j2 : iteratedDeriv 2 tan 0 = 0 := by simpa using eq.self_of_nhds
  have j3 : iteratedDeriv 3 tan 0 = 2 := by
    rw [iteratedDeriv_succ]
    simpa using third.self_of_nhds.deriv
  refine ⟨?_,?_⟩
  · intro k hk
    interval_cases k <;> norm_num [j1,j2,j3,List.getElem!_eq_getElem?_getD]
  have t := proposition_5_3_4 (f := tan) (n := 2) convex_univ (mem_univ (0:ℝ)) (by
    simp only [nhdsWithin_univ,iteratedDerivWithin_univ,differentiableWithinAt_univ]
    intro i hi
    filter_upwards [near] with x hx
    interval_cases i
    · simpa using (hasDerivAt_tan hx).differentiableAt
    exact (second x hx).differentiableAt) (by
    simpa only [iteratedDerivWithin_univ,differentiableWithinAt_univ] using
      third.self_of_nhds.differentiableAt)
  rw [nhdsWithin_univ] at t
  simp only [sub_zero] at t
  apply t.congr_left
  intro x
  norm_num [p238_l42,taylor_within_apply,Finset.sum_range_succ,iteratedDerivWithin_univ,
    smul_eq_mul,j1,j2,j3,Nat.factorial]
  ring

-- 248:33-70 example LogCosineSeries | The negative terms have one sign, so ordered convergence is enough.
theorem example_5_3_13 {p : ℝ} (hp : 0 < p) :
    let u := fun n => log (cos (1 / rank n ^ p))
    (u ~[atTop] (fun n => (-1/2) * (1 / rank n ^ (2*p)))) ∧ (conv u ↔ 1/2 < p) := by
  intro u
  have t : Tendsto (fun n => 1/(rank n)^p) atTop puncture :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [one_div, Pi.inv_def, Function.comp_def] using
          ((tendsto_rpow_atTop hp).comp rankTop).inv_tendsto_atTop,
        .of_forall fun n => (one_div_pos.mpr (rpow_pos_of_pos (rank_pos n) p)).ne'⟩
  have d := example_3_2_9_d.comp squareChange
  have l : Tendsto (fun x : ℝ => log (cos x) / x^2) puncture (𝓝 (-1/2)) := by
    have h := example_3_2_41.mul d
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [d.eventually (eventually_ne_nhds one_ne_zero)] with x hx
    have hs : sin (x^2) ≠ 0 := fun e => hx (by simp [e])
    change log (cos x) / sin (x^2) * (sin (x^2) / x^2) = _
    rw [div_mul_div_cancel₀ hs]
  have eq : u ~[atTop] (fun n => (-1/2) * (1 / rank n ^ (2*p))) := by
    apply isEquivalent_of_tendsto_one
    have h := (l.comp t).div_const (-1/2)
    rw [div_self (by norm_num : (-1/2:ℝ) ≠ 0)] at h
    apply h.congr
    intro n
    simp only [Function.comp_apply, Pi.div_apply, u, div_pow, one_pow,
      mul_comm 2 p]
    have hn := rpow_pos_of_pos (rank_pos n) p
    rw [show rank n ^ (p * 2) = (rank n ^ p)^2 by rw [rpow_mul (rank_pos n).le, rpow_two]]
    field_simp
  refine ⟨eq,?_⟩
  have bridge : conv u ↔ Summable u := by
    refine ⟨fun ⟨v,hv⟩ => ?_,fun h => ⟨_,h.hasSum.tendsto_sum_nat⟩⟩
    have neg : ∀ n, 0 ≤ -u n := by
      intro n
      apply neg_nonneg.mpr
      unfold u
      rw [← log_abs]
      exact log_nonpos (abs_nonneg _) (abs_cos_le_one _)
    have a := (positiveBridge neg).mp ⟨-v,by
      change Tendsto (fun n => ∑ i ∈ Finset.range n, -u i) atTop (𝓝 (-v))
      simpa only [Finset.sum_neg_distrib] using hv.neg⟩
    simpa using a.neg
  rw [bridge, eq.summable_iff_nat, summable_mul_left_iff (by norm_num : (-1/2:ℝ) ≠ 0),
    ← positiveBridge (fun n => (one_div_pos.mpr (rpow_pos_of_pos (rank_pos n) (2*p))).le),
    corollary_3_1_p]
  constructor <;> intro h <;> linarith

-- 248:71-249:56 example LogCosineExpansion | The inner increment is quadratic.
theorem example_5_3_14 :
    (fun x => log (cos x) - (-x^2/2 - x^4/12 - x^6/45)) =O[𝓝 0] (fun x => x^8) := by
  let u (x : ℝ) := cos x - 1
  let B (x : ℝ) := 1/24 - x^2/720
  let A (x : ℝ) := -1/2 + x^2 * B x
  let p (x : ℝ) := x^2 * A x
  have small : u =O[𝓝 0] (fun x => x^2) := by
    simpa [u] using p165_l69 0
  have near : Tendsto u (𝓝 0) (𝓝 0) := by
    simpa [u] using (continuous_cos.tendsto 0).sub_const 1
  have l : (fun x => log (cos x) - (u x - u x^2/2 + u x^3/3)) =O[𝓝 0] (fun x => x^8) := by
    have h := ((p165_l84 3).comp_tendsto near).trans (small.pow 4)
    norm_num [Function.comp_def, Finset.sum_range_succ, ← pow_mul, u] at h
    apply h.congr_left
    intro x
    unfold u
    ring
  have c : (fun x => u x - p x) =O[𝓝 0] (fun x => x^8) := by
    have h := p165_l69 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    apply h.congr_left
    intro x
    unfold u p A B
    ring
  have d := mulContinuousBound c (h := fun x =>
      1 - (u x+p x)/2 + (u x^2 + u x*p x + p x^2)/3) (by unfold u p A B; fun_prop)
  have e := mulContinuousBound (isBigO_refl (fun x : ℝ => x^8) (𝓝 0))
    (h := fun x => -1/1440 - B x^2/2 + B x*(A x^2-A x/2+1/4)/3)
    (by unfold A B; fun_prop)
  apply ((l.add d).add e).congr_left
  intro x
  unfold p A B
  ring

-- 249:57-84 example LogCosineJet | Recover the derivatives from the coefficients.
theorem example_5_3_15 :
    ∀ k ≤ 6, iteratedDeriv k (fun x => log (cos x)) 0 =
      ([0,0,-1,0,-2,0,-16] : List ℝ)[k]! := by
  let c (i : ℕ) := ([0,0,-1/2,0,-1/12,0,-1/45] : List ℝ)[i]!
  have hc : ContDiffAt ℝ 6 (fun x => log (cos x)) 0 :=
    contDiff_cos.contDiffAt.log (by simp)
  have h : (fun x => log (cos x) - ∑ i ∈ Finset.range (6+1), c i * x^i)
      =o[𝓝 0] (fun x => x^6) := by
    apply (example_5_3_14.trans_isLittleO (isLittleO_pow_pow (by decide : 6 < 8))).congr_left
    intro x
    norm_num [Finset.sum_range_succ,c,List.getElem!_eq_getElem?_getD]
    ring
  intro k hk
  rw [readJet c hc h k hk]
  interval_cases k <;> norm_num [c,Nat.factorial,List.getElem!_eq_getElem?_getD]

-- 249:85-250:28 example JetAntidifferentiation | Shifting derivative coefficients divides the kth coefficient by k+1.
theorem example_5_3_16 (f : ℝ → ℝ) (k : ℕ) :
    iteratedDeriv (k+1) f 0/(k+1).factorial =
      (iteratedDeriv k (deriv f) 0/k.factorial)/(k+1) := by
  rw [iteratedDeriv_succ',Nat.factorial_succ]; push_cast; rw [div_div]; ring_nf

-- 250:29-49 example ArctangentTruncation | Odd powers through degree 2n+1 with remainder two degrees higher.
theorem example_5_3_17 (n : ℕ) :
    (fun x => arctan x-∑ i ∈ Finset.range (n+1), (-1)^i*x^(2*i+1)/(2*i+1:ℝ))
      =O[𝓝 0] (fun x => x^(2*n+3)) := by
  simpa [monomial,div_mul_eq_mul_div,Nat.mul_add,add_assoc] using
    tailBound (c := fun i => (-1:ℝ)^i/(2*i+1)) (d := fun i => 2*i+1) (F := arctan)
      (by intro i j h; dsimp only; omega) (fun x h => by
        simpa [show monomial = (fun c d x n => c n * x ^ d n) from rfl,div_mul_eq_mul_div] using Real.hasSum_arctan (x := x) (by simpa))
      (n+1)

-- 250:50-251:23 See Chapter05.SeriesLimits for Examples 5.3.18 and 5.3.19.

-- 250:98-98 definition DoubleFactorials | Products over positive odd and even integers, empty product one.
def p250_l98 (n : ℕ) := (∏ i ∈ Finset.range n, (2*i+1),∏ i ∈ Finset.range n, (2*i+2))

-- 251:25-27 exercise PadeConditions | Unique parameters cancel the quadratic and quartic terms; sixth coefficient cannot vanish.
theorem exercise_5_3_1 (a b : ℝ) : (b-1/2-a = 0 ∧ 1/24-b/2 = 0) ↔
    (a = -5/12 ∧ b = 1/12 ∧ -1/720+b/24 ≠ 0) := by
  constructor <;> rintro ⟨p,q⟩
  · exact ⟨by linarith,by linarith,by linarith⟩
  exact ⟨by linarith [q.1],by linarith [q.1]⟩

-- 251:25-27 exercise PadeExactOrder | The normalized error has a nonzero limit.
theorem exercise_5_3_1_order :
    let R := fun x : ℝ => cos x - (1 - 5*x^2/12)/(1+x^2/12)
    Tendsto (fun x => R x / x^6) puncture (𝓝 (1/480)) ∧
      ¬ R =o[puncture] (fun x => x^6) := by
  intro R
  let D (x : ℝ) := 1+x^2/12
  have b : (fun x => cos x - (1 - x^2/2 + x^4/24 - x^6/720)) =O[𝓝 0] (fun x => x^8) := by
    have h := p165_l69 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    apply h.congr_left
    intro x
    ring
  have num : (fun x => D x * R x - 1/480*x^6) =O[𝓝 0] (fun x => x^8) := by
    have t := mulContinuousBound b (h := D) (by unfold D; fun_prop)
    apply (t.sub ((isBigO_refl (fun x : ℝ => x^8) (𝓝 0)).const_mul_left (1/8640 : ℝ))).congr_left
    intro x
    have pos : 0 < D x := by unfold D; positivity
    change _ = D x * (cos x - (1 - 5*x^2/12)/D x) - 1/480*x^6
    rw [mul_sub, mul_div_cancel₀ _ pos.ne']
    unfold D
    ring
  have t : Tendsto (fun x => D x * R x / x^6) puncture (𝓝 (1/480)) := by
    have e := (num.trans_isLittleO (isLittleO_pow_pow (by decide : 6 < 8))).tendsto_div_nhds_zero
    have h := (e.mono_left (show puncture ≤ 𝓝 0 from nhdsWithin_le_nhds)).add_const (1/480:ℝ)
    rw [zero_add] at h
    apply h.congr'
    filter_upwards [punctureNe] with x hx
    field_simp
    ring
  have d : Tendsto D puncture (𝓝 1) := by
    have c : Continuous D := by unfold D; fun_prop
    simpa [D] using (c.tendsto 0).mono_left (show puncture ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have r : Tendsto (fun x => R x / x^6) puncture (𝓝 (1/480)) := by
    have h := t.div d one_ne_zero
    rw [div_one] at h
    apply h.congr
    intro x
    have pos : 0 < D x := by unfold D; positivity
    rw [Pi.div_apply,div_right_comm, mul_div_cancel_left₀ _ pos.ne']
  exact ⟨r, fun h => (by norm_num : (1/480:ℝ) ≠ 0)
    (tendsto_nhds_unique r h.tendsto_div_nhds_zero)⟩

-- 251:28-30 See Chapter05.SeriesLimits for Exercise 5.3.2.

-- 251:31-32 exercise ExponentialTolerance | Degree ten suffices on the entire interval, including the center.
theorem exercise_5_3_3 (hx : x ∈ Icc (-1:ℝ) 2) :
    |exp x-taylorWithinEval exp 10 (uIcc 0 x) 0 x| < 1/1000 := by
  by_cases z : x = 0
  · subst x; rw [taylorWithinEval_self]; norm_num
  obtain ⟨t,_,e,h⟩ := (example_5_3_3 10 x).2 z
  change |p238_l42 exp 10 (uIcc 0 x) 0 x| < _
  rw [e]
  have l : |x| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1],hx.2⟩
  have r : exp |x| ≤ 9 := by
    refine (exp_le_exp.mpr l).trans ?_
    rw [show (2:ℝ) = 1+1 by norm_num, exp_add]
    nlinarith [exp_one_lt_three, exp_pos 1]
  refine h.trans_le (le_trans (b := (9:ℝ)*2^(10+1)/(10+1).factorial) ?_ ?_)
  · gcongr
  norm_num [Nat.factorial]

-- 251:33-34 exercise EvenTaylorSeries | Reflection kills every odd jet of an even function, hence its coefficient.
theorem exercise_5_3_4_a (e : ∀ x, f (-x) = f x) (n : ℕ) :
    iteratedDeriv (2*n+1) f 0 = 0 := by
  have k := iteratedDeriv_comp_neg (2*n+1) f 0
  rw [show (fun x => f (-x)) = f from funext e, neg_zero, pow_add, pow_mul] at k
  norm_num [smul_eq_mul] at k
  linarith

-- 251:33-35 exercise OddTaylorSeries | Reflection kills every even jet of an odd function, including the constant.
theorem exercise_5_3_4_b (e : ∀ x, f (-x) = -f x) (n : ℕ) :
    iteratedDeriv (2*n) f 0 = 0 := by
  have k := iteratedDeriv_comp_neg (2*n) f 0
  rw [show (fun x => f (-x)) = (fun x => -f x) from funext e,
    iteratedDeriv_fun_neg, neg_zero, pow_mul] at k
  norm_num [smul_eq_mul] at k
  linarith

-- 251:36-38 exercise FactorialBoundUniqueness | Extend the interior conclusion by relative continuity.
theorem exercise_5_3_5 (C : ℝ)
    (hc : ContinuousOn f (Icc (-1) 1))
    (hd : ∀ n : ℕ, ContDiffOn ℝ n f (Ioo (-1) 1))
    (hz : ∀ n, iteratedDeriv n f 0 = 0)
    (hb : ∀ n, ∀ t ∈ Ioo (-1:ℝ) 1, |iteratedDeriv n f t| ≤ n.factorial * C) :
    EqOn f (fun _ => 0) (Icc (-1) 1) := by
  have mem : (0 : ℝ) ∈ Ioo (-1) 1 := by simp
  have van : EqOn f (fun _ => 0) (Ioo (-1) 1) := by
    intro x hx
    by_cases z : 0 = x
    · subst x; simpa using hz 0
    have sub : uIcc 0 x ⊆ Ioo (-1) 1 := ordConnected_Ioo.uIcc_subset mem hx
    have hu : UniqueDiffOn ℝ (uIcc 0 x) := uniqueDiffOn_Icc (by grind)
    have bound (n : ℕ) : |f x| ≤ C * |x|^(n+1) := by
      obtain ⟨t,ht,e⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) z
        (by simpa using (hd (n+1)).mono sub)
      have zero : taylorWithinEval f n (uIcc 0 x) 0 x = 0 := by
        rw [taylor_within_apply]
        apply Finset.sum_eq_zero
        intro i _
        rw [iteratedDerivWithin_eq_iteratedDeriv hu
          ((hd i).contDiffAt (isOpen_Ioo.mem_nhds mem)) left_mem_uIcc, hz, smul_zero]
      rw [zero,sub_zero,sub_zero] at e
      rw [e,abs_div,abs_mul,abs_pow,abs_of_pos (by positivity : (0:ℝ)<(n+1).factorial),
        div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right (hb _ t (sub ⟨ht.1.le,ht.2.le⟩))
        (by positivity : 0 ≤ |x|^(n+1))).trans_eq (by ring)
    have lim := ((tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg x)
      (abs_lt.mpr hx)).comp (tendsto_add_atTop_nat 1)).const_mul C
    rw [mul_zero] at lim
    exact abs_nonpos_iff.mp (ge_of_tendsto lim (Eventually.of_forall bound))
  intro x hx
  have hx' : x ∈ closure (Ioo (-1:ℝ) 1) := by rwa [closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)]
  letI := mem_closure_iff_nhdsWithin_neBot.mp hx'
  exact tendsto_nhds_unique_of_eventuallyEq (hc x hx |>.mono Ioo_subset_Icc_self)
    tendsto_const_nhds (eventually_mem_nhdsWithin.mono fun _ h => van h)

-- 251:39-40 definition InfimalRate | Infimum of the absolute kth derivative on a nonempty subinterval.
def p251_l39 (f : ℝ → ℝ) (I : Set ℝ) (k : ℕ) := sInf ((fun x => |iteratedDeriv k f x|) '' I)

-- 251:41-57 See Chapter05.DerivativeBounds for all three parts of Exercise 5.3.6.

-- 251:58-252:5 exercise DarbouxInterval | Derivative image of the entire closed subinterval is order connected without continuous derivative.
theorem exercise_5_3_7_a (h : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t) :
    OrdConnected (deriv f '' Icc a b) := (convex_Icc a b).ordConnected.image_deriv h

private theorem middleInSegment (u v : ℝ) : (u+v)/2 ∈ uIcc u v := by
  rcases le_total u v with h|h
  · rw [uIcc_of_le h]; constructor <;> linarith
  rw [uIcc_of_ge h]; constructor <;> linarith

-- 252:6-7 exercise InteriorSecondMean | Subtract a quadratic. The adjusted derivative has equal endpoint values, so Darboux supplies equal values strictly inside, where Rolle applies.
theorem exercise_5_3_7_b (hab : a < b) (h : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t)
    (d : ∀ t ∈ Ioo a b, DifferentiableAt ℝ (deriv f) t) :
    ∃ t ∈ Ioo a b, deriv f b-deriv f a = deriv (deriv f) t*(b-a) := by
  let m := (deriv f b-deriv f a)/(b-a)
  let F := fun t : ℝ => f t-m*t^2/2
  let G := fun t : ℝ => deriv f t-m*t
  have k (t) (ht : t ∈ Icc a b) : HasDerivAt F (G t) t := by
    convert! (h t ht).hasDerivAt.sub (((hasDerivAt_pow 2 t).const_mul m).div_const 2) using 1
    norm_num [G,Pi.sub_def] <;> ring
  have e : G a = G b := by unfold G m; field_simp [sub_ne_zero.mpr hab.ne']; ring
  have dar (x y : ℝ) (hx : a ≤ x) (hy : y ≤ b) (l : x ≤ y) :
      ∃ z ∈ Icc x y, G z = (G x+G y)/2 := by
    have i : Icc x y ⊆ Icc a b := Icc_subset_Icc hx hy
    have u := exercise_5_3_7_a (f := F) (a := x) (b := y)
      (fun t ht => (k t (i ht)).differentiableAt)
    have p : G x ∈ deriv F '' Icc x y :=
      ⟨x,left_mem_Icc.mpr l,(k x (i (left_mem_Icc.mpr l))).deriv⟩
    have q : G y ∈ deriv F '' Icc x y :=
      ⟨y,right_mem_Icc.mpr l,(k y (i (right_mem_Icc.mpr l))).deriv⟩
    obtain ⟨z,hz,he⟩ := u.uIcc_subset p q (middleInSegment _ _)
    exact ⟨z,hz,(k z (i hz)).deriv.symm.trans he⟩
  have pair : ∃ x ∈ Ioo a b, ∃ y ∈ Ioo a b, x < y ∧ G x = G y := by
    by_cases u : ∀ t ∈ Ioo a b, G t = G a
    · obtain ⟨x,hx,hx'⟩ := exists_between hab
      obtain ⟨y,hy,hy'⟩ := exists_between hx'
      have l : x ∈ Ioo a b := ⟨hx,hx'⟩
      have r : y ∈ Ioo a b := ⟨hx.trans hy,hy'⟩
      exact ⟨x,l,y,r,hy,(u _ l).trans (u _ r).symm⟩
    push Not at u
    obtain ⟨t,ht,ne⟩ := u
    obtain ⟨x,⟨hx,hxt⟩,p⟩ := dar a t le_rfl ht.2.le ht.1.le
    obtain ⟨y,⟨hty,hy⟩,q⟩ := dar t b ht.1.le le_rfl ht.2.le
    have xa : a < x := hx.lt_of_ne (by rintro rfl; apply ne; linarith)
    have xt : x < t := hxt.lt_of_ne (by rintro rfl; apply ne; linarith)
    have yb : y < b := hy.lt_of_ne (by rintro rfl; apply ne; linarith)
    exact ⟨x,⟨xa,xt.trans ht.2⟩,y,⟨ht.1.trans_le hty,yb⟩,xt.trans_le hty,by linarith⟩
  obtain ⟨x,hx,y,hy,l,g⟩ := pair
  have i : Icc x y ⊆ Ioo a b := fun t ht => ⟨hx.1.trans_le ht.1,ht.2.trans_lt hy.2⟩
  have p (t) (ht : t ∈ Icc x y) : HasDerivAt G (deriv (deriv f) t-m) t := by
    simpa [G,Pi.sub_def] using (d t (i ht)).hasDerivAt.sub ((hasDerivAt_id' t).const_mul m)
  obtain ⟨t,ht,r⟩ := exists_deriv_eq_zero l (fun t ht => (p t ht).continuousAt.continuousWithinAt) g
  have j := Ioo_subset_Icc_self ht
  have s := sub_eq_zero.mp ((p t j).deriv.symm.trans r)
  exact ⟨t,i j,by rw [s]; exact (div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')).symm⟩

-- 252:8-10 exercise DerivativeSideLimit | On either side any finite limit must equal the derivative at the base point. Otherwise Darboux forces the intermediate value arbitrarily close.
theorem exercise_5_3_8_a (h : Differentiable ℝ f) (S : Set ℝ) (c : OrdConnected S)
    (ha : a ∈ S) (n : accum S a) (l : Tendsto (deriv f) (approach S a) (𝓝 b)) :
    b = deriv f a := by
  letI : (approach S a).NeBot := n
  by_contra ne
  let m := (deriv f a+b)/2
  have k : ∀ᶠ y in approach S a, 0 < (deriv f y-m)*(b-m) := by
    apply ((l.sub_const m).mul_const (b-m)).eventually (lt_mem_nhds _)
    rw [← sq]; exact sq_pos_of_ne_zero (by unfold m; intro e; apply ne; linarith)
  obtain ⟨U,hU,hu⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp k
  obtain ⟨δ,hδ,p⟩ := Metric.mem_nhds_iff.mp hU
  have w : ∀ᶠ x in approach S a, x ∈ Metric.ball a δ ∧ x ∈ S \ {a} :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a hδ)) self_mem_nhdsWithin
  obtain ⟨x,hx,hxs⟩ := w.exists
  have seg := (convex_ball a δ).ordConnected.uIcc_subset (Metric.mem_ball_self hδ) hx
  have v : 0 < (deriv f x-m)*(b-m) := hu ⟨p hx,hxs⟩
  have j : m ∈ uIcc (deriv f a) (deriv f x) := by
    rw [mem_uIcc]
    rcases mul_pos_iff.mp v with w|w
    · left; unfold m at w ⊢; constructor <;> linarith [w.1,w.2]
    right; unfold m at w ⊢; constructor <;> linarith [w.1,w.2]
  have d := (ordConnected_uIcc (a := a) (b := x)).image_deriv (fun t _ => h t)
  obtain ⟨t,ht,e⟩ := d.uIcc_subset (mem_image_of_mem _ left_mem_uIcc)
    (mem_image_of_mem _ right_mem_uIcc) j
  have ta : t ≠ a := by rintro rfl; unfold m at e; apply ne; linarith
  have r : 0 < (deriv f t-m)*(b-m) := hu ⟨p (seg ht),c.uIcc_subset ha hxs.1 ht,ta⟩
  simp [e] at r

-- 252:11-23 counterexample SampledLimitFallacy | A limit along selected intermediate points does not establish a full limit, as shown by the ripple.
theorem exercise_5_3_8_b : (∀ x, DifferentiableAt ℝ ripple x) ∧ ¬ Continuous (deriv ripple) :=
  exercise_5_2_2_d

-- 252:24-47 See Chapter05.DerivativeBounds for all four parts of Exercise 5.3.9.

-- 252:48-57 In the displayed Lagrange formula the derivative order is
-- n+1 here, so (5.50) calls the error r_n. Compare one further Taylor
-- term with the slope of the (n+1)-st derivative at the intermediate point.
theorem exercise_5_3_10 {n : ℕ} {θ : ℝ → ℝ}
    (d : ∀ i < n+1, ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ (iteratedDeriv i f) x)
    (top : DifferentiableAt ℝ (iteratedDeriv (n+1) f) a)
    (nz : iteratedDeriv (n+2) f a ≠ 0)
    (h : ∀ᶠ x in 𝓝[≠] a, θ x ∈ Ioo (0:ℝ) 1 ∧
      p238_l42 f n univ a x =
        iteratedDeriv (n+1) f (a + θ x * (x-a)) / (n+1).factorial * (x-a)^(n+1)) :
    Tendsto θ (𝓝[≠] a) (𝓝 (1/((n:ℝ)+2))) := by
  let F := iteratedDeriv (n+1) f
  let L := iteratedDeriv (n+2) f a
  let y (x : ℝ) := a + θ x * (x-a)
  have xy : Tendsto y (𝓝[≠] a) (𝓝[≠] a) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · apply Metric.tendsto_nhds.mpr
      intro ε e
      filter_upwards [h,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a e)] with x hx he
      unfold y
      rw [Real.dist_eq,add_sub_cancel_left,abs_mul,abs_of_pos hx.1.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hx.1.2.le)
        (by simpa [Metric.mem_ball,Real.dist_eq] using he)
    filter_upwards [h,self_mem_nhdsWithin] with x hx he
    exact fun eq => (mul_ne_zero hx.1.1.ne' (sub_ne_zero.mpr (show x ≠ a from he)))
      (add_eq_left.mp (show a + θ x * (x-a) = a from eq))
  have D : HasDerivAt F L a := by
    dsimp [F,L]
    rw [iteratedDeriv_succ (n := n+1)]
    exact top.hasDerivAt
  have S := (hasDerivAt_iff_tendsto_slope.mp D).comp xy
  have peano : (fun x => p238_l42 f (n+2) univ a x) =o[𝓝 a] (fun x => (x-a)^(n+2)) := by
    rw [← nhdsWithin_univ (a := a)]
    apply proposition_5_3_4 convex_univ (mem_univ _)
    · simpa only [iteratedDerivWithin_univ,differentiableWithinAt_univ,nhdsWithin_univ] using d
    simpa only [iteratedDerivWithin_univ,differentiableWithinAt_univ] using top
  have R := peano.tendsto_div_nhds_zero.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
  have T : Tendsto (fun x => (F (y x) - F a)/(x-a)) (𝓝[≠] a) (𝓝 (L/((n:ℝ)+2))) := by
    have H := (R.const_mul ((n+1).factorial:ℝ)).add_const (L/((n:ℝ)+2))
    rw [mul_zero,zero_add] at H
    apply H.congr'
    filter_upwards [h,self_mem_nhdsWithin] with x hx e
    have ne : x-a ≠ 0 := sub_ne_zero.mpr (show x ≠ a from e)
    have eq := hx.2
    unfold p238_l42 at eq ⊢
    rw [taylorWithinEval_succ,taylorWithinEval_succ,← sub_sub,← sub_sub,eq]
    simp only [iteratedDerivWithin_univ,smul_eq_mul,F,L,y]
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  have H := T.div S nz
  rw [div_right_comm,div_self nz] at H
  apply H.congr'
  filter_upwards [S.eventually_ne nz,xy.eventually self_mem_nhdsWithin,self_mem_nhdsWithin]
    with x ne hy hx
  have m : y x - a ≠ 0 := sub_ne_zero.mpr (show y x ≠ a from hy)
  have p : x - a ≠ 0 := sub_ne_zero.mpr (show x ≠ a from hx)
  simp only [Pi.div_apply,Function.comp_apply,slope_def_field] at ne ⊢
  have k := (div_ne_zero_iff.mp ne).1
  field_simp
  unfold y
  ring

abbrev LagrangePointLimit := @exercise_5_3_10

-- See Chapter06.NodalError for exercise_5_3_11_a.
-- 253:6-12 exercise InterpolationNodes | Use n distinct nodes for both index letters; degree strictly below n.
theorem exercise_5_3_11_b_nodes {n : ℕ} (p : Fin n → ℝ) (h : Function.Injective p) (f : ℝ → ℝ) :
    ∃! P : Polynomial ℝ, P.degree < (Finset.univ : Finset (Fin n)).card ∧
      ∀ i, P.eval (p i) = f (p i) := by
  refine ⟨Lagrange.interpolate Finset.univ p (f ∘ p),
    ⟨Lagrange.degree_interpolate_lt (f ∘ p) h.injOn,fun i =>
      Lagrange.eval_interpolate_at_node (f ∘ p) h.injOn (Finset.mem_univ _)⟩,?_⟩
  exact fun P hp => Lagrange.eq_interpolate_of_eval_eq (f ∘ p) h.injOn hp.1 fun i _ => hp.2 i

-- See Chapter06.NodalError for the Lagrange remainder and repeated nodes in 11(b,c).
-- 253:16-28 See Chapter06.Hermite for exercise_5_3_11_d and its Taylor and Lagrange cases.

-- 253:30-31 exercise PolynomialRolle | Distinct real roots bracket a derivative root.
theorem exercise_5_3_12_a (P : Polynomial ℝ) (h : a < b) (p : P.eval a = 0) (q : P.eval b = 0) :
    ∃ x ∈ Ioo a b, P.derivative.eval x = 0 := by
  obtain ⟨x,hx,e⟩ := exists_deriv_eq_zero h P.differentiable.continuous.continuousOn (p.trans q.symm)
  exact ⟨x,hx,by rwa [P.deriv] at e⟩

-- 253:32-34 exercise MultipleRootDerivative | In characteristic zero differentiation drops the multiplicity of a root by exactly one.
abbrev exercise_5_3_12_b := @Polynomial.derivative_rootMultiplicity_of_root

open Polynomial in
-- 253:35-38 exercise RemoveRepeatedRoots | For every nonzero polynomial over a field of characteristic zero, the quotient by the gcd has just the original roots and they are simple.
theorem exercise_5_3_12_c {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (P : K[X]) (hp : P ≠ 0) :
    let Q := EuclideanDomain.gcd P P.derivative
    Q * (P/Q) = P ∧ ∀ x, ((P/Q).IsRoot x ↔ P.IsRoot x) ∧
      (P.IsRoot x → (P/Q).rootMultiplicity x = 1) := by
  let Q := EuclideanDomain.gcd P P.derivative
  have a : Q ∣ P := EuclideanDomain.gcd_dvd_left _ _
  have b : Q ∣ P.derivative := EuclideanDomain.gcd_dvd_right _ _
  have q : Q ≠ 0 := by rintro e; rw [e,zero_dvd_iff] at a; exact hp a
  have e : Q*(P/Q) = P := EuclideanDomain.mul_div_cancel' q a
  have r : Q*(P/Q) ≠ 0 := by rwa [e]
  have k : P/Q ≠ 0 := right_ne_zero_of_mul r
  refine ⟨e,fun x => ?_⟩
  have s := rootMultiplicity_mul (x := x) r
  rw [e] at s
  have t (h : P.IsRoot x) : (P/Q).rootMultiplicity x = 1 := by
    have m := (rootMultiplicity_pos hp).mpr h
    have d : P.derivative ≠ 0 := by
      intro u
      rw [eq_C_of_derivative_eq_zero u,rootMultiplicity_C] at m
      exact lt_irrefl _ m
    have l := rootMultiplicity_le_rootMultiplicity_of_dvd d b x
    have v : P.derivative.rootMultiplicity x ≤ Q.rootMultiplicity x := by
      apply (le_rootMultiplicity_iff q).mpr
      apply EuclideanDomain.dvd_gcd _ (pow_rootMultiplicity_dvd _ _)
      rw [← le_rootMultiplicity_iff hp,derivative_rootMultiplicity_of_root h]
      exact Nat.sub_le _ _
    rw [derivative_rootMultiplicity_of_root h] at l v
    omega
  refine ⟨⟨fun h => (rootMultiplicity_pos hp).mp ?_,fun h => (rootMultiplicity_pos k).mp ?_⟩,t⟩
  · have := (rootMultiplicity_pos k).mpr h
    omega
  · rw [t h]; exact Nat.zero_lt_one

-- 253:40-41 exercise PolynomialTranslation | Taylor shift supplies the coefficients in powers about an arbitrary center.
theorem exercise_5_3_13_a (P : Polynomial ℝ) (a x : ℝ) :
    (Polynomial.taylor a P).eval (x-a) = P.eval x := by simp [Polynomial.taylor_eval]

-- 253:42-44 open exercise exercise_5_3_13_b | Arbitrary functions need not have Peano expansions. At degree one |x| would require a derivative at zero. Use endpoint differentiability for existence and accumulation for uniqueness.
-- 253:42-44 counterexample CornerWithoutJet | Even a continuous function can lack the requested degree-one approximation.
theorem exercise_5_3_13_b_obstruction (d : ℝ) :
    ¬ (fun x : ℝ => |x|-x*d) =o[𝓝 0] (fun x => x) := by
  intro h
  apply not_differentiableAt_abs_zero
  suffices HasDerivAt abs d 0 from this.differentiableAt
  apply hasDerivAt_iff_isLittleO.mpr
  simpa [smul_eq_mul] using h

-- 253:45-46 The second mention uses the same proof.
theorem p253_l45 : Transcendental ℚ (Real.exp 1) := Chapter03.p124_l55

-- 254:4-21 definition FiniteDifference | Apply the last step to the function first; empty list denotes order zero.
def p254_l04 (f : ℝ → ℝ) : List ℝ → ℝ → ℝ
  | [] => f
  | h::hs => p254_l04 (fun x => f (x+h)-f x) hs

-- 254:4-21 claim SecondDifference | Four corners including both unshifted and doubly shifted values.
theorem p254_l09 (f : ℝ → ℝ) (x h k : ℝ) :
    p254_l04 f [k,h] x = f (x+h+k)-f (x+h)-f (x+k)+f x := by simp [p254_l04]; ring

variable {n : ℕ}

-- The extreme subset sums are attained by taking just the negative or
-- just the positive steps. These endpoints also handle mixed signs.
def stepLow (s : List ℝ) := (s.map (min 0)).sum
def stepHigh (s : List ℝ) := (s.map (max 0)).sum

private theorem zeroStep (s : List ℝ) (z : s.prod = 0) (f : ℝ → ℝ) :
    p254_l04 f s = 0 := by
  induction s generalizing f with
  | nil => simp at z
  | cons h s ih =>
    rw [List.prod_cons,mul_eq_zero] at z
    rw [p254_l04]
    rcases z with rfl | z
    · simp only [add_zero,sub_self]
      clear ih
      induction s with
      | nil => rfl
      | cons k s ih => simpa only [p254_l04,sub_self] using ih
    exact ih z _

theorem signedStep {g : ℝ → ℝ} {u v : ℝ} (ne : u ≠ v)
    (c : ContinuousOn f (uIcc u v))
    (d : ∀ t ∈ Ioo (min u v) (max u v), HasDerivAt f (g t) t) :
    ∃ t ∈ Ioo (min u v) (max u v), f v - f u = (v-u)*g t := by
  rcases ne.lt_or_gt with h|h
  · rw [uIcc_of_le h.le] at c
    simp only [min_eq_left h.le,max_eq_right h.le] at d ⊢
    obtain ⟨t,p,e⟩ := exists_hasDerivAt_eq_slope f g h c d
    exact ⟨t,p,by rw [mul_comm,← (eq_div_iff (sub_pos.mpr h).ne').mp e]⟩
  rw [uIcc_of_ge h.le] at c
  simp only [min_eq_right h.le,max_eq_left h.le] at d ⊢
  obtain ⟨t,p,e⟩ := exists_hasDerivAt_eq_slope f g h c d
  exact ⟨t,p,by linarith [(eq_div_iff (sub_pos.mpr h).ne').mp e]⟩

-- 254:22-26 For the empty list the sole possible evaluation point is x.
theorem exercise_5_3_14_a (A : ℕ → ℝ → ℝ) (s : List ℝ)
    (c : ∀ i < s.length, ContinuousOn (A i) (Icc a b))
    (d : ∀ i < s.length, ∀ y ∈ Ioo a b, HasDerivAt (A i) (A (i+1) y) y)
    (l : a ≤ x + stepLow s) (r : x + stepHigh s ≤ b) :
    (s.prod = 0 ∧ p254_l04 (A 0) s x = 0) ∨
      ∃ t ∈ Icc (x + stepLow s) (x + stepHigh s),
        (s ≠ [] → t ∈ Ioo (x + stepLow s) (x + stepHigh s)) ∧
        p254_l04 (A 0) s x = s.prod * A s.length t := by
  induction s generalizing a b A with
  | nil => exact Or.inr ⟨x,by simp [stepLow,stepHigh],by simp,by simp [p254_l04]⟩
  | cons h s ih =>
    by_cases z : (h::s).prod = 0
    · exact Or.inl ⟨z,by rw [zeroStep _ z]; rfl⟩
    simp only [List.prod_cons,mul_eq_zero,not_or] at z
    simp only [List.length_cons] at c d
    have lo : stepLow (h::s) = min 0 h + stepLow s := by simp [stepLow]
    have hi : stepHigh (h::s) = max 0 h + stepHigh s := by simp [stepHigh]
    rw [lo] at l ⊢
    rw [hi] at r ⊢
    let B := fun (i : ℕ) (y : ℝ) => A i (y+h) - A i y
    have C (i) (k : i < s.length) :
        ContinuousOn (B i) (Icc (a-min 0 h) (b-max 0 h)) := by
      have H := c i (Nat.lt_succ_of_lt k)
      exact (H.comp (continuousOn_id.add continuousOn_const)
        (show MapsTo (fun y => y+h) _ _ from fun y p =>
          ⟨by linarith [p.1,min_le_right 0 h],by linarith [p.2,le_max_right 0 h]⟩)).sub
        (H.mono (Icc_subset_Icc (by linarith [min_le_left 0 h]) (by linarith [le_max_left 0 h])))
    have D (i) (k : i < s.length) (y) (p : y ∈ Ioo (a-min 0 h) (b-max 0 h)) :
        HasDerivAt (B i) (B (i+1) y) y := by
      have H := d i (Nat.lt_succ_of_lt k)
      exact ((H (y+h) ⟨by linarith [p.1,min_le_right 0 h],by linarith [p.2,le_max_right 0 h]⟩
        ).comp_add_const y h).sub (H y
          ⟨by linarith [p.1,min_le_left 0 h],by linarith [p.2,le_max_left 0 h]⟩)
    obtain ⟨y,⟨yl,yr⟩,_,e⟩ := (ih B C D (by linarith) (by linarith)).resolve_left
      (fun p => z.2 p.1)
    have L : x + (min 0 h + stepLow s) ≤ min y (y+h) :=
      le_min (by linarith [min_le_left 0 h]) (by linarith [min_le_right 0 h])
    have R : max y (y+h) ≤ x + (max 0 h + stepHigh s) :=
      max_le (by linarith [le_max_left 0 h]) (by linarith [le_max_right 0 h])
    have k := Nat.lt_succ_self s.length
    obtain ⟨t,⟨tl,tr⟩,p⟩ := signedStep (u := y) (v := y+h) (g := A (s.length+1))
      (by simpa using z.1) ((c _ k).mono (Icc_subset_Icc (l.trans L) (R.trans r)))
      (fun t ht => d _ k t ⟨(l.trans L).trans_lt ht.1,ht.2.trans_le (R.trans r)⟩)
    have T := And.intro (L.trans_lt tl) (tr.trans_le R)
    refine Or.inr ⟨t,⟨T.1.le,T.2.le⟩,fun _ => T,e.trans ?_⟩
    simp only [B,List.length_cons,List.prod_cons,p]
    ring

-- 254:27-33 Any upper bound works, in particular the supremum when finite.
theorem exercise_5_3_14_b (A : ℕ → ℝ → ℝ) (s : List ℝ) (ne : s ≠ [])
    (c : ∀ i < s.length, ContinuousOn (A i) (Icc a b))
    (d : ∀ i < s.length, ∀ y ∈ Ioo a b, HasDerivAt (A i) (A (i+1) y) y)
    (l : a ≤ x + stepLow s) (r : x + stepHigh s ≤ b)
    (u M : ℝ) (bound : ∀ t ∈ Ioo (x + stepLow s) (x + stepHigh s),
      |A s.length t - A s.length u| ≤ M) :
    |p254_l04 (A 0) s x - s.prod * A s.length u| ≤ |s.prod| * M := by
  rcases exercise_5_3_14_a A s c d l r with ⟨h,e⟩ | ⟨t,_,p,e⟩
  · simp [h,e]
  rw [e,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (bound t (p ne)) (abs_nonneg _)

private theorem differenceSub (s : List ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    p254_l04 (fun y => f y - g y) s x = p254_l04 f s x - p254_l04 g s x := by
  induction s generalizing f g with
  | nil => rfl
  | cons h s ih =>
    simp only [p254_l04]
    rw [← ih]
    congr 1
    ext
    ring

private theorem shiftDifference (s : List ℝ) (f : ℝ → ℝ) (x h : ℝ) :
    p254_l04 (fun y => f (y+h)) s x = p254_l04 f s (x+h) := by
  induction s generalizing f with
  | nil => rfl
  | cons k s ih =>
    simp only [p254_l04]
    rw [← ih]
    congr 1
    ext
    simp only [add_right_comm _ k h]

private theorem differenceError (e : f =o[𝓝 a] (fun x => (x-a)^n)) (k : ℕ) (t : ℝ) :
    (fun h => p254_l04 f (List.replicate k h) (a+t*h)) =o[𝓝 0] (fun h => h^n) := by
  induction k generalizing t with
  | zero =>
    have T : Tendsto (fun h : ℝ => a+t*h) (𝓝 0) (𝓝 a) := by
      simpa only [mul_zero,add_zero] using
        (show Continuous (fun h : ℝ => a+t*h) by fun_prop).tendsto 0
    have B := (isBigO_refl (fun h : ℝ => h^n) (𝓝 0)).const_mul_left (t^n)
    exact (e.comp_tendsto T).trans_isBigO (B.congr_left (by simp [mul_pow]))
  | succ k ih =>
    apply ((ih (t+1)).sub (ih t)).congr_left
    intro h
    rw [List.replicate_succ,p254_l04,differenceSub,shiftDifference]
    ring_nf

private theorem differenceTaylor (f : ℝ → ℝ) (n : ℕ) (a h : ℝ) :
    p254_l04 (taylorWithinEval f n univ a) (List.replicate n h) a =
      h^n * iteratedDeriv n f a := by
  let A (i : ℕ) := taylorWithinEval (iteratedDerivWithin i f univ) (n-i) univ a
  let s := List.replicate n h
  have D (i) (k : i < s.length) (x : ℝ) : HasDerivAt (A i) (A (i+1) x) x := by
    simp only [s,List.length_replicate] at k
    unfold A
    rw [iteratedDerivWithin_succ,show n-i = n-(i+1)+1 by omega]
    exact hasDerivAt_taylorWithinEval_succ _ _
  have R := exercise_5_3_14_a (x := a) A s
    (fun i k y _ => (D i k y).continuousAt.continuousWithinAt)
    (fun i k y _ => D i k y) le_rfl le_rfl
  simp only [A,s,List.length_replicate,List.prod_replicate,Nat.sub_self,Nat.sub_zero,
    iteratedDeriv_zero,taylor_within_zero_eval,iteratedDerivWithin_univ] at R
  rcases R with ⟨z,e⟩ | ⟨_,_,_,e⟩
  · rw [e,z,zero_mul]
  exact e

-- 254:34-40 Only the last differentiation is restricted to the center.
theorem exercise_5_3_14_c
    (hd : ∀ i < n, ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ (iteratedDeriv i f) x)
    (ht : DifferentiableAt ℝ (iteratedDeriv n f) a) :
    Tendsto (fun h => p254_l04 f (List.replicate (n+1) h) a / h^(n+1))
      (𝓝[≠] 0) (𝓝 (iteratedDeriv (n+1) f a)) := by
  have e : (fun x => p238_l42 f (n+1) univ a x) =o[𝓝 a] (fun x => (x-a)^(n+1)) := by
    rw [← nhdsWithin_univ (a := a)]
    exact proposition_5_3_4 (convex_univ) (mem_univ a)
      (fun i hi => by simpa only [nhdsWithin_univ,iteratedDerivWithin_univ,
        differentiableWithinAt_univ] using hd i hi)
      (by simpa only [iteratedDerivWithin_univ,differentiableWithinAt_univ] using ht)
  have T := (differenceError e (n+1) 0).tendsto_div_nhds_zero.mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))
  have L := T.add_const (iteratedDeriv (n+1) f a)
  rw [zero_add] at L
  refine L.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hn
  have H : h ≠ 0 := hn
  simp only [zero_mul,add_zero,p238_l42,differenceSub,differenceTaylor]
  field_simp
  ring

-- 254:41-56 The quotient of second differences can converge even when
-- the first derivative fails to be differentiable at the center.
theorem exercise_5_3_14_d :
    let F := fun x : ℝ => x^3 * sin x⁻¹
    Tendsto (fun h => p254_l04 F [h,h] 0 / h^2) (𝓝[≠] 0) (𝓝 0) ∧
    ¬ DifferentiableAt ℝ (deriv F) 0 := by
  have eq : (fun x : ℝ => x^3 * sin x⁻¹) = fun x => x * ripple x := by
    ext; unfold ripple; ring
  rw [eq]
  let F := fun x => x * ripple x
  have small : ripple =o[𝓝 0] (fun h => h) := by
    simpa [ripple] using! example_5_1_7.1.isLittleO
  have e : F =o[𝓝 (0:ℝ)] (fun h => (h-0)^2) := by
    simpa only [F,sq,sub_zero] using (isBigO_refl (fun x : ℝ => x) (𝓝 0)).mul_isLittleO small
  have q : Tendsto (fun h => p254_l04 F [h,h] 0 / h^2) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [zero_mul,add_zero,sub_zero,List.replicate_succ,List.replicate_zero] using
      (differenceError e 2 0).tendsto_div_nhds_zero.mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine ⟨q,fun h => exercise_5_2_2_d.2 ?_⟩
  have D : Differentiable ℝ F := differentiable_id.mul exercise_5_2_2_d.1
  have Z : iteratedDeriv 2 F 0 = 0 := by
    apply tendsto_nhds_unique _ q
    exact exercise_5_3_14_c (n := 1) (by
      intro i hi
      obtain rfl : i = 0 := by omega
      simpa only [iteratedDeriv_zero] using (Eventually.of_forall D : ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ F x))
      (by simpa only [iteratedDeriv_one] using h)
  have H : HasDerivAt (deriv F) 0 0 := by
    rw [show iteratedDeriv 2 F = deriv (deriv F) by
      rw [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]] at Z
    have H : HasDerivAt (deriv F) (deriv (deriv F) 0) 0 := h.hasDerivAt
    rwa [Z] at H
  have J := hasDerivAt_iff_tendsto_slope_zero.mp H
  have R (x : ℝ) : deriv F x = ripple x + x * deriv ripple x := by
    simpa only [one_mul] using! ((hasDerivAt_id' x).mul (exercise_5_2_2_d.1 x).hasDerivAt).deriv
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    rw [continuousAt_iff_punctured_nhds,example_5_1_7.1.deriv]
    have P := J.sub (hasDerivAt_iff_tendsto_slope_zero.mp example_5_1_7.1)
    rw [sub_zero] at P
    apply P.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    simp only [zero_add,R,zero_mul,add_zero,smul_eq_mul]
    field_simp
    ring
  apply (show ContinuousAt (fun t : ℝ => 2*t*sin t⁻¹-cos t⁻¹) x by fun_prop).congr
  filter_upwards [isOpen_ne.eventually_mem hx] with t ht
  rw [(exercise_5_2_2_b _).deriv,if_neg ht]

-- 255:4-17 exercise ReciprocalPowerStep | One step from x to x+1, with x>0.
theorem exercise_5_3_15_a {α : ℝ} (hα : 0 < α) (hx : 0 < x) :
    1 / (x+1)^(α+1) < (1/x^α - 1/(x+1)^α) / α := by
  have h (t : ℝ) (ht : x ≤ t) :
      HasDerivAt (fun z => z^(-α)) (-α * t^(-α-1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl (hx.trans_le ht).ne')
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope (fun z => z^(-α))
    (fun z => -α * z^(-α-1)) (show x < x+1 by linarith)
    (fun z hz => (h z hz.1).continuousAt.continuousWithinAt) (fun z hz => h z hz.1.le)
  have pt := hx.trans ht.1
  rw [add_sub_cancel_left, div_one, show -α-1 = -(α+1) by ring,
    rpow_neg pt.le, rpow_neg hx.le, rpow_neg (by linarith : 0 ≤ x+1)] at e
  have b := one_div_lt_one_div_of_lt (rpow_pos_of_pos pt (α+1))
    (rpow_lt_rpow pt.le ht.2 (by positivity))
  rw [lt_div_iff₀ hα]
  simp only [one_div] at b ⊢
  nlinarith

-- 255:18-22 exercise TelescopingPSeries | Bound all tails after the first term independently of the p-test.
theorem exercise_5_3_15_b (σ : ℝ) (hσ : 1 < σ) :
    conv (fun n => 1 / rank n ^ σ) := by
  let α := σ-1
  have hα : 0 < α := sub_pos.mpr hσ
  let u (n : ℕ) := 1 / rank n ^ α
  have hu (n) : 0 < u n := one_div_pos.mpr (rpow_pos_of_pos (rank_pos n) _)
  have step (n) : 1 / rank (n+1) ^ σ ≤ (u n - u (n+1)) / α := by
    have eq : rank (n+1) = rank n + 1 := by simp [rank]
    simpa only [u,eq,show α+1 = σ by unfold α; ring] using
      (exercise_5_3_15_a hα (rank_pos n)).le
  rw [positiveBridge (fun n => (one_div_pos.mpr (rpow_pos_of_pos (rank_pos n) σ)).le),
    ← summable_nat_add_iff 1]
  apply summable_of_sum_range_le (c := u 0 / α) (fun n =>
    (one_div_pos.mpr (rpow_pos_of_pos (rank_pos (n+1)) σ)).le)
  intro N
  apply (Finset.sum_le_sum (s := Finset.range N) (fun i _ => step i)).trans
  rw [← Finset.sum_div, Finset.sum_range_sub']
  exact div_le_div_of_nonneg_right (sub_le_self _ (hu N).le) hα.le

abbrev SineTolerance := @example_5_3_11
abbrev JetAntidifferentiation := @example_5_3_16
abbrev ArctangentTruncation := @example_5_3_17
abbrev DoubleFactorials := @p250_l98
abbrev PadeConditions := @exercise_5_3_1
abbrev ExponentialTolerance := @exercise_5_3_3
abbrev EvenTaylorSeries := @exercise_5_3_4_a
abbrev OddTaylorSeries := @exercise_5_3_4_b
abbrev InfimalRate := @p251_l39
abbrev DarbouxInterval := @exercise_5_3_7_a
abbrev InteriorSecondMean := @exercise_5_3_7_b
abbrev DerivativeSideLimit := @exercise_5_3_8_a
abbrev SampledLimitFallacy := @exercise_5_3_8_b
abbrev InterpolationNodes := @exercise_5_3_11_b_nodes
abbrev PolynomialRolle := @exercise_5_3_12_a
abbrev MultipleRootDerivative := @exercise_5_3_12_b
abbrev RemoveRepeatedRoots := @exercise_5_3_12_c
abbrev PolynomialTranslation := @exercise_5_3_13_a
abbrev CornerWithoutJet := @exercise_5_3_13_b_obstruction
abbrev FiniteDifference := @p254_l04
abbrev SecondDifference := @p254_l09
abbrev EulerHistoricalNote := @p253_l45
abbrev SignedDifferenceMean := @exercise_5_3_14_a
abbrev DifferenceOscillation := @exercise_5_3_14_b
abbrev RepeatedDifferenceLimit := @exercise_5_3_14_c
abbrev DifferenceConverseFails := @exercise_5_3_14_d
abbrev TangentJet := @example_5_3_12
abbrev LogCosineSeries := @example_5_3_13
abbrev LogCosineExpansion := @example_5_3_14
abbrev LogCosineJet := @example_5_3_15
abbrev PadeExactOrder := @exercise_5_3_1_order
abbrev FactorialBoundUniqueness := @exercise_5_3_5
abbrev ReciprocalPowerStep := @exercise_5_3_15_a
abbrev TelescopingPSeries := @exercise_5_3_15_b

end
end Zorich.MathematicalAnalysis1.Chapter05
