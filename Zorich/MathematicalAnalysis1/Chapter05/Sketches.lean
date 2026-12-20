import Zorich.MathematicalAnalysis1.Chapter05.Convexity
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Real Set Filter Topology Asymptotics
variable {x t : ℝ}

-- 272:4-4 figure InverseCircleArcs | Fig. 5.15: principal arcs and their domains.
abbrev figure_5_15 := And.intro Chapter04.example_4_2_8 Chapter04.example_4_2_9

-- 272:5-5 figure TangentBranches | Fig. 5.16: cotangent by reflection; both repeat with period π away from poles.
theorem figure_5_16 : Function.Periodic tan π ∧ Function.Periodic Chapter04.cotangent π :=
  ⟨tan_periodic,fun x => by unfold Chapter04.cotangent; rw [← sub_sub, tan_sub_pi]⟩

-- 272:6-6 figure InverseTangentArcs | Fig. 5.17: complementary principal branches.
abbrev figure_5_17 := And.intro Chapter04.example_4_2_10 Chapter04.example_4_2_11

-- 272:7-7 figure PowerIntersection | Fig. 5.18: order switches at the common point (1,1).
theorem figure_5_18 (r s : ℝ) (h : r < s) :
    (1:ℝ)^r = 1 ∧ (∀ x : ℝ, 1 < x → x^r < x^s) ∧
    (∀ x : ℝ, 0 < x → x < 1 → x^s < x^r) :=
  ⟨one_rpow _,fun _ u => rpow_lt_rpow_of_exponent_lt u h,
   fun _ u v => rpow_lt_rpow_of_exponent_gt u v h⟩

-- 272:8-273:14 open example example_5_4_23 | Initial base ends with −2, but subsequent factorization and Fig. 5.19 require +2. The two domains disagree at zero.
-- 272:8-15 counterexample WrongLogBase | At t=0 only the second reading gives an admissible real log base.
theorem example_5_4_23_obstruction :
    ∃ t : ℝ, t^2-3*t-2 < 0 ∧ 1 < t^2-3*t+2 := ⟨0,by norm_num⟩

-- 272:8-273:14 correction LogBaseSketch | Use +2; positive base outside [1,2], excluding both roots of base=1.
theorem example_5_4_23_corrected (x : ℝ) :
    (0 < x^2-3*x+2 ↔ x < 1 ∨ 2 < x) ∧
    (x^2-3*x+2 ≠ 1 ↔ (2*x-3)^2 ≠ 5) ∧
    logb (x^2-3*x+2) 2 = 1/logb 2 ((x-1)*(x-2)) := by
  rw [show (x-1)*(x-2) = x^2-3*x+2 by ring]
  refine ⟨?_,not_congr (by constructor <;> intro h <;> linarith),by simp [logb]⟩
  constructor
  · intro h; by_contra! k; nlinarith [k.1,k.2]
  rintro (h|h) <;> nlinarith

-- 273:15-274:4 example SquaredSineSketch | Fig. 5.20: even parity, amplitude bound, quadratic contact.
theorem example_5_4_24 : Function.Even (fun t : ℝ => sin (t^2)) ∧
    (∀ x : ℝ, |sin (x^2)| ≤ 1) ∧ Tendsto (fun x : ℝ => sin (x^2)/x^2) (𝓝[≠] 0) (𝓝 1) := by
  refine ⟨fun x => by simp, fun x => abs_sin_le_one _,example_5_4_19.comp ?_⟩
  refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_nhdsWithin_of_tendsto_nhds
    (s := ({0} : Set ℝ)ᶜ) ((tendsto_id (x := 𝓝 (0:ℝ))).pow 2)),?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact pow_ne_zero _ hx

-- 274:10-12 definition ObliqueAsymptote | Vanishing additive error at the chosen end.
def definition_5_4_4 (L : Filter ℝ) (f : ℝ → ℝ) (c m : ℝ) :=
  Tendsto (fun x => f x-(c+m*x)) L (𝓝 0)

-- 274:16-19 definition VerticalAsymptote | Divergence in modulus on at least one side.
def p274_l16 (f : ℝ → ℝ) (a : ℝ) :=
  Tendsto (fun x => |f x|) (𝓝[<] a) atTop ∨ Tendsto (fun x => |f x|) (𝓝[>] a) atTop

-- 273:29-275:4 example ShiftedArctangentSketch | Fig. 5.21: additive asymptotes with distinct offsets.
theorem example_5_4_25 : let f := fun x : ℝ => x+arctan (x^3-1)
    definition_5_4_4 atBot f (-(π/2)) 1 ∧ definition_5_4_4 atTop f (π/2) 1 := by
  intro f
  have u : Tendsto (fun x : ℝ => x^3) atTop atTop := tendsto_pow_atTop (by decide)
  have v : Tendsto (fun x : ℝ => x^3) atBot atBot := by
    have h := tendsto_neg_atTop_atBot.comp (u.comp tendsto_neg_atBot_atTop)
    exact h.congr fun x => by simp [Function.comp_def]; ring
  have p : Tendsto (fun x : ℝ => x^3-1) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1) u
  have q : Tendsto (fun x : ℝ => x^3-1) atBot atBot := by
    simpa only [sub_eq_add_neg] using tendsto_atBot_add_const_right atBot (-1) v
  constructor
  · simpa [definition_5_4_4,f,Function.comp_def,add_comm,sub_eq_add_neg,add_assoc,add_left_comm] using
      ((tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp q).sub_const (-(π/2))
  simpa [definition_5_4_4,f,Function.comp_def,add_comm,sub_eq_add_neg,add_assoc,add_left_comm] using
    ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp p).sub_const (π/2)

-- 274:20-21 claim LogBaseAsymptotes | Use the factorization in Fig. 5.19, not the conflicting opening display.
theorem p274_l20 :
    let graph := fun x : ℝ => logb (x^2-3*x+2) 2
    definition_5_4_4 atBot graph 0 0 ∧ definition_5_4_4 atTop graph 0 0 ∧
      p274_l16 graph ((3-√5)/2) ∧ p274_l16 graph ((3+√5)/2) := by
  intro graph
  let base (x : ℝ) := x^2-3*x+2
  have factor (x : ℝ) : base x = (x-1)*(x-2) := by unfold base; ring
  have horizontal {L : Filter ℝ} (grows : Tendsto base L atTop) :
      definition_5_4_4 L graph 0 0 := by
    simpa [definition_5_4_4, graph, logb, base, Function.comp_def] using
      (tendsto_log_atTop.comp grows).const_div_atTop (log 2)
  have leftTail (c : ℝ) : Tendsto (fun x : ℝ => x-c) atBot atBot := by
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atBot_add_const_right atBot (-c) tendsto_id
  have rightTail (c : ℝ) : Tendsto (fun x : ℝ => x-c) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-c) tendsto_id
  have vertical (root : ℝ) (baseOne : base root = 1) : p274_l16 graph root := by
    have continuousBase : Continuous base := by unfold base; fun_prop
    have approachesOne : Tendsto base (𝓝 root) (𝓝 1) := by
      simpa only [baseOne] using continuousBase.tendsto root
    -- The other solution of base x = 1 is 3 - root. Avoid it on a small neighborhood.
    have distinct : root ≠ 3 - root := by
      unfold base at baseOne
      intro same
      have midpoint : root = 3/2 := by linarith
      rw [midpoint] at baseOne
      norm_num at baseOne
    have isolated : ∀ᶠ x in 𝓝[≠] root, log (base x) ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (isOpen_ne.eventually_mem distinct),
        mem_nhdsWithin_of_mem_nhds (approachesOne.eventually (lt_mem_nhds zero_lt_one))]
        with x (notRoot : x ≠ root) (notOther : x ≠ 3-root) positive
      apply log_ne_zero_of_pos_of_ne_one positive
      intro alsoOne
      have product : (x-root)*(x-(3-root)) = 0 := by
        unfold base at baseOne alsoOne
        linear_combination alsoOne - baseOne
      exact mul_ne_zero (sub_ne_zero.mpr notRoot) (sub_ne_zero.mpr notOther) product
    have denominator : Tendsto (fun x => |log (base x)|) (𝓝[≠] root) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, isolated.mono fun _ nonzero => abs_pos.mpr nonzero⟩
      simpa only [log_one, abs_zero] using
        (approachesOne.log one_ne_zero).abs.mono_left (nhdsWithin_le_nhds (s := {root}ᶜ))
    have divergence : Tendsto (fun x => |graph x|) (𝓝[≠] root) atTop := by
      have numerator : 0 < log 2 := Real.log_pos (by norm_num)
      simpa only [graph, base, logb, div_eq_mul_inv, abs_mul, abs_inv, abs_of_pos numerator,
        Function.comp_def] using (tendsto_inv_nhdsGT_zero.comp denominator).const_mul_atTop numerator
    exact .inl (divergence.mono_left (nhdsLT_le_nhdsNE root))
  have rootSquare := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  refine ⟨horizontal ?_, horizontal ?_, vertical _ ?_, vertical _ ?_⟩
  · exact ((leftTail 1).atBot_mul_atBot₀ (leftTail 2)).congr fun x => (factor x).symm
  · exact ((rightTail 1).atTop_mul_atTop₀ (rightTail 2)).congr fun x => (factor x).symm
  · unfold base
    linear_combination rootSquare / 4
  · unfold base
    linear_combination rootSquare / 4

-- 274:22-36 claim AsymptoteExtraction | Recover both coefficients by limits at either end.
theorem p274_l22 {L : Filter ℝ} {f : ℝ → ℝ} {m c : ℝ} (h : definition_5_4_4 L f c m)
    (e : L = atTop ∨ L = atBot) :
    Tendsto (fun x => f x/x) L (𝓝 m) ∧ Tendsto (fun x => f x-m*x) L (𝓝 c) := by
  have k : Tendsto (fun x => f x-m*x) L (𝓝 c) := by
    unfold definition_5_4_4 at h
    simpa only [zero_add,show (fun x => f x-(c+m*x)+c) = (fun x => f x-m*x) by ext; ring]
      using h.add_const c
  have j : Tendsto (fun x : ℝ => x⁻¹) L (𝓝 0) ∧ ∀ᶠ x in L, x ≠ 0 := by
    rcases e with rfl|rfl
    · exact ⟨tendsto_inv_atTop_zero,(eventually_gt_atTop 0).mono fun x hx => hx.ne'⟩
    exact ⟨tendsto_inv_atBot_zero,(eventually_lt_atBot 0).mono fun x hx => hx.ne⟩
  refine ⟨?_,k⟩
  have t := (k.mul j.1).add_const m
  rw [mul_zero,zero_add] at t
  apply t.congr'
  filter_upwards [j.2] with x hx
  field_simp
  ring

-- 274:37-275:27 claim PolynomialAsymptoteStep | After removing terms above degree n, divide by xⁿ. The same step works for n=0 and at either end of the line.
theorem p274_l37 {L : Filter ℝ} (e : L = atTop ∨ L = atBot) (n : ℕ) (c : ℕ → ℝ)
    (f : ℝ → ℝ) (h : Tendsto (fun x => f x-∑ i ∈ Finset.range (n+1), c i*x^i) L (𝓝 0)) :
    Tendsto (fun x => f x / x^n) L (𝓝 (c n)) := by
  have j : Tendsto (fun x : ℝ => x⁻¹) L (𝓝 0) ∧ ∀ᶠ x in L, x ≠ 0 := by
    rcases e with rfl|rfl
    · exact ⟨tendsto_inv_atTop_zero,(eventually_gt_atTop 0).mono fun x hx => hx.ne'⟩
    exact ⟨tendsto_inv_atBot_zero,(eventually_lt_atBot 0).mono fun x hx => hx.ne⟩
  have s : Tendsto (fun x : ℝ => ∑ i ∈ Finset.range n, c i*x^i/x^n) L (𝓝 0) := by
    have k : ∀ i ∈ Finset.range n, Tendsto (fun x : ℝ => c i*x^i/x^n) L (𝓝 0) := by
      intro i hi
      have p := Finset.mem_range.mp hi
      have t := (j.1.pow (n-i)).const_mul (c i)
      rw [zero_pow (Nat.sub_pos_of_lt p).ne',mul_zero] at t
      apply t.congr'
      filter_upwards [j.2] with x hx
      rw [inv_pow,eq_div_iff (pow_ne_zero _ hx),show x^n = x^(n-i)*x^i by
        rw [← pow_add,Nat.sub_add_cancel p.le]]
      field_simp
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.range n) k
  have t := ((h.mul (j.1.pow n)).add s).add_const (c n)
  rw [zero_mul,zero_add,zero_add] at t
  apply t.congr'
  filter_upwards [j.2] with x hx
  rw [Finset.sum_range_succ,← Finset.sum_div,inv_pow]
  field_simp
  ring

-- 275:25-28 open claim p275_l28 | The closing polynomial repeats c₁ instead of using the independently recovered intercept c₀.
-- 275:25-28 counterexample RepeatedLinearCoefficient | The line x has slope one and zero intercept. Subtracting 1+x leaves constant error −1.
theorem p275_l28_obstruction :
    Tendsto (fun x : ℝ => x-(0+1*x)) atTop (𝓝 0) ∧
    ¬ Tendsto (fun x : ℝ => x-(1+1*x)) atTop (𝓝 0) := by
  constructor
  · simp
  intro h
  have k : Tendsto (fun x : ℝ => x-(1+1*x)) atTop (𝓝 (-1)) := by
    apply tendsto_const_nhds.congr'; exact Eventually.of_forall fun x => by ring
  exact (by norm_num : (-1:ℝ) ≠ 0) (tendsto_nhds_unique k h)
-- 276:4-16 example PolarSpiral | Fig. 5.22: polar state starts at radius zero and spirals toward (1,1) in parameter space with exact error.
theorem example_5_4_26 (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ 1-exp (-t)*cos (π/2*t) ∧
    ((1-exp (-t)*cos (π/2*t))-1)^2 + ((1-exp (-t)*sin (π/2*t))-1)^2 = exp (-t)^2 := by
  constructor
  · nlinarith [exp_pos (-t),exp_le_one_iff.mpr (neg_nonpos.mpr ht),cos_le_one (π/2*t)]
  linear_combination exp (-t)^2 * sin_sq_add_cos_sq (π/2*t)

def cuspFactor (x : ℝ) := (x^2+x+2)/x^2*exp (-1/x)

lemma cuspDerivative (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun x : ℝ => (x+2)*exp (-1/x)) (cuspFactor x) x := by
  have k := hasDerivAt_id' x
  convert! (k.add_const 2).mul (((hasDerivAt_const x (-1:ℝ)).div k hx).exp) using 1
  unfold cuspFactor
  simp only [Pi.div_apply]
  field_simp
  ring

-- 276:22-277:41 example CuspSignChart | Fig. 5.23 and Table 5.2: the two derivative branches and strict sign.
theorem example_5_4_27 (hx : x ≠ 0) (e : x ≠ -2) :
    0 < cuspFactor x ∧ HasDerivAt (fun t : ℝ => |t+2| * exp (-1/t))
      (if x < -2 then -cuspFactor x else cuspFactor x) x := by
  have p : 0 < x^2+x+2 := by nlinarith [sq_nonneg (x+1/2)]
  refine ⟨by unfold cuspFactor; positivity,?_⟩
  split_ifs with k
  · apply (cuspDerivative x hx).neg.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds k] with t ht
    simp [abs_of_neg (show t+2 < 0 by linarith)]
    ring
  apply (cuspDerivative x hx).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (lt_of_le_of_ne (not_lt.mp k) e.symm)] with t ht
  rw [abs_of_pos (show 0 < t+2 by linarith)]

-- 277:42-44 open claim p277_l42 | Stated one-sided derivative magnitudes 4 exp(−1/2) disagree with the continuous branch factor at −2.
-- 277:42-44 correction CuspMagnitude | The right branch extends to exp(1/2), left branch to its negative.
theorem p277_l42_corrected : ContinuousAt cuspFactor (-2) ∧ cuspFactor (-2) = exp (1/2) :=
  ⟨by unfold cuspFactor; fun_prop (disch := norm_num),by unfold cuspFactor; norm_num⟩

-- 277:42-44 counterexample CuspMismatch | Equality of the proposed and actual magnitudes would imply e=4.
theorem p277_l42_obstruction : cuspFactor (-2) ≠ 4*exp (-1/2) := by
  rw [p277_l42_corrected.2]
  intro e
  have k := congrArg (fun t => t*exp (1/2)) e
  simp only [mul_assoc,← exp_add,show (1:ℝ)/2+1/2 = 1 by norm_num,
    show (-1:ℝ)/2+1/2 = 0 by norm_num,exp_zero,mul_one] at k
  linarith [exp_one_lt_d9]

-- The secant quotient of exp at zero is the coefficient of -1/x in the expansion.
private lemma cuspTail {L : Filter ℝ} (small : Tendsto (fun x : ℝ => x⁻¹) L (𝓝 0))
    (nonzero : ∀ᶠ x in L, x ≠ 0) :
    Tendsto (fun x : ℝ => (x+2)*exp (-1/x) - (1+x)) L (𝓝 0) := by
  have phase : Tendsto (fun x : ℝ => -x⁻¹) L (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [neg_zero] using small.neg, ?_⟩
    exact nonzero.mono fun _ distinct => neg_ne_zero.mpr (inv_ne_zero distinct)
  have firstOrder : Tendsto (fun t => (exp t-1)/t) (𝓝[≠] 0) (𝓝 1) := by
    simpa [smul_eq_mul, div_eq_inv_mul] using
      hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_exp 0)
  have exponential : Tendsto (fun x : ℝ => exp (-x⁻¹)) L (𝓝 1) := by
    simpa only [Real.exp_zero, Function.comp_def] using
      (Real.continuous_exp.tendsto (0 : ℝ)).comp (phase.mono_right nhdsWithin_le_nhds)
  have remainder := ((exponential.const_mul 2).sub (firstOrder.comp phase)).sub_const 1
  norm_num at remainder
  apply remainder.congr'
  filter_upwards [nonzero] with x distinct
  simp only [neg_div, one_div]
  field_simp
  ring

-- 277:45-278:22 claim CuspAsymptotes | The right branch meets the origin tangentially; the tails have opposite offsets.
theorem p277_l45 :
    let graph := fun x : ℝ => |x+2| * exp (-1/x)
    Tendsto graph (𝓝[<] 0) atTop ∧ Tendsto graph (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun x => graph x / x) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (deriv graph) (𝓝[>] 0) (𝓝 0) ∧
      definition_5_4_4 atBot graph (-1) (-1) ∧ definition_5_4_4 atTop graph 1 1 := by
  intro graph
  have prefactor : Tendsto (fun x : ℝ => |x+2|) (𝓝 0) (𝓝 2) := by
    simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).add_const 2).abs
  have decay (n : ℕ) :
      Tendsto (fun x : ℝ => (x⁻¹)^n * exp (-x⁻¹)) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp tendsto_inv_nhdsGT_zero
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have growth := tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.comp
      (tendsto_inv_nhdsLT_zero (𝕜 := ℝ)))
    simpa only [graph, neg_div, one_div, Function.comp_def, mul_comm] using
      growth.atTop_mul_pos (by norm_num : (0:ℝ) < 2) (prefactor.mono_left nhdsWithin_le_nhds)
  · simpa [graph, neg_div, one_div] using
      (prefactor.mono_left nhdsWithin_le_nhds).mul (decay 0)
  · have slopeLimit := (prefactor.mono_left nhdsWithin_le_nhds).mul (decay 1)
    rw [mul_zero] at slopeLimit
    apply slopeLimit.congr
    intro x
    simp only [graph, neg_div, one_div, pow_one]
    rw [div_eq_mul_inv]
    ring
  · have polynomial : Tendsto (fun x : ℝ => x^2+x+2) (𝓝[>] 0) (𝓝 2) := by
      have continuous : Continuous (fun x : ℝ => x^2+x+2) := by fun_prop
      simpa using (continuous.tendsto 0).mono_left nhdsWithin_le_nhds
    have derivativeLimit := polynomial.mul (decay 2)
    rw [mul_zero] at derivativeLimit
    apply derivativeLimit.congr'
    filter_upwards [self_mem_nhdsWithin] with x (positive : 0 < x)
    have aboveBend : -2 < x := by linarith
    have derivative := (example_5_4_27 positive.ne' aboveBend.ne').2.deriv
    rw [if_neg aboveBend.not_gt] at derivative
    unfold graph
    rw [derivative]
    simp only [cuspFactor, div_eq_mul_inv, neg_one_mul, inv_pow, mul_assoc]
  · have left := cuspTail tendsto_inv_atBot_zero ((eventually_lt_atBot 0).mono fun _ h => h.ne)
    unfold definition_5_4_4
    have reflected := left.neg
    rw [neg_zero] at reflected
    apply reflected.congr'
    filter_upwards [eventually_lt_atBot (-2:ℝ)] with x below
    unfold graph
    rw [abs_of_neg (show x+2 < 0 by linarith)]
    ring
  · have right := cuspTail tendsto_inv_atTop_zero ((eventually_gt_atTop 0).mono fun _ h => h.ne')
    unfold definition_5_4_4
    apply right.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x positive
    unfold graph
    rw [abs_of_pos (show 0 < x+2 by linarith), one_mul]

-- 278:4-45 table CuspCurvature | Table 5.3: unreflected second derivative changes sign at 2/3; negate on the left of −2.
theorem table_5_3 (hx : x ≠ 0) :
    HasDerivAt cuspFactor ((2-3*x)/x^4*exp (-1/x)) x ∧
    (0 < (2-3*x)/x^4*exp (-1/x) ↔ x < 2/3) := by
  have d := hasDerivAt_id' x
  constructor
  · convert! ((((d.pow 2).add d).add_const 2).div (d.pow 2) (pow_ne_zero 2 hx)).mul
      (((hasDerivAt_const x (-1:ℝ)).div d hx).exp) using 1
    norm_num [Pi.div_apply,Pi.add_apply,Pi.pow_apply]
    field_simp
    ring
  rw [mul_pos_iff_of_pos_right (exp_pos _),div_pos_iff_of_pos_right (by positivity : 0 < x^4)]
  constructor <;> intro h <;> linarith

def branchX (t : ℝ) := t/(1-t^2)
def branchY (t : ℝ) := (t-2*t^3)/(1-t^2)

-- 278:46-279:32 example RationalTrajectory | Fig. 5.24: parametric derivatives at admissible nonnegative times, exact oblique error and slope.
theorem example_5_4_28 (ht : 0 ≤ t) (ne : t ≠ 1) :
    HasDerivAt branchX ((1+t^2)/(1-t^2)^2) t ∧
    HasDerivAt branchY ((1-5*t^2+2*t^4)/(1-t^2)^2) t ∧
    branchY t+branchX t = 2*t ∧ deriv branchY t/deriv branchX t = (1-5*t^2+2*t^4)/(1+t^2) := by
  have k : 1-t^2 ≠ 0 := by rcases ne.lt_or_gt with h|h <;> nlinarith
  have d := hasDerivAt_id' t
  have dx : HasDerivAt branchX ((1+t^2)/(1-t^2)^2) t := by
    convert! d.div ((d.pow 2).const_sub 1) k using 1
    norm_num
    ring
  have dy : HasDerivAt branchY ((1-5*t^2+2*t^4)/(1-t^2)^2) t := by
    convert! (d.sub ((d.pow 3).const_mul 2)).div ((d.pow 2).const_sub 1) k using 1
    norm_num
    ring
  refine ⟨dx,dy,by unfold branchX branchY; field_simp; ring,?_⟩
  rw [dy.deriv,dx.deriv]; field_simp

-- 279:5-24 table RationalTurningPoints | Table 5.4: squared turning times are (5±√17)/4 and the sign is the product of the two factors.
theorem table_5_4 (t : ℝ) :
    1-5*t^2+2*t^4 = 2*(t^2-(5-√17)/4)*(t^2-(5+√17)/4) := by
  linear_combination (1/8:ℝ)*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)

-- 280:4-19 claim ReflectedBranches | Slope monotonicity switches at squared parameter one; negative times reflect the curve in the origin.
theorem p280_l04 (x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (fun u : ℝ => (1-5*u+2*u^2)/(1+u)) (2*(x-1)*(x+3)/(1+x)^2) x ∧
    branchX (-x) = -branchX x ∧ branchY (-x) = -branchY x := by
  have d := hasDerivAt_id' x
  refine ⟨?_,by unfold branchX; ring,by unfold branchY; ring⟩
  convert! (((d.const_mul 5).const_sub 1).add ((d.pow 2).const_mul 2)).div (d.const_add 1)
    (by positivity) using 1
  norm_num
  ring

private lemma trajectoryExtrema {early late : ℝ} (earlyPositive : 0 < early)
    (beforePole : early < 1) (afterPole : 1 < late)
    (earlySquare : early^2 = (5-√17)/4) (lateSquare : late^2 = (5+√17)/4) :
    IsLocalMax branchY early ∧ IsLocalMin branchY late := by
  have smooth (t : ℝ) (positive : 0 < t) (regular : t ≠ 1) :=
    (example_5_4_28 positive.le regular).2.1
  have slope (t : ℝ) (positive : 0 < t) (regular : t ≠ 1) :
      deriv branchY t = 2*(t^2-early^2)*(t^2-late^2)/(1-t^2)^2 := by
    rw [(smooth t positive regular).deriv, table_5_4, earlySquare, lateSquare]
  have middle (t : ℝ) (between : t ∈ Ioo early late) (regular : t ≠ 1) :
      deriv branchY t ≤ 0 := by
    have positive := earlyPositive.trans between.1
    rw [slope t positive regular]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by norm_num) (sub_nonneg.mpr (pow_le_pow_left₀ earlyPositive.le between.1.le 2)))
      (sub_nonpos.mpr (pow_le_pow_left₀ positive.le between.2.le 2))) (sq_nonneg _)
  constructor
  · refine isLocalMax_of_deriv_Ioo earlyPositive beforePole
      (smooth early earlyPositive beforePole.ne).continuousAt
      (fun t inside => (smooth t inside.1 (inside.2.trans beforePole).ne).differentiableAt.differentiableWithinAt)
      (fun t inside => (smooth t (earlyPositive.trans inside.1) inside.2.ne).differentiableAt.differentiableWithinAt)
      ?_ (fun t inside => middle t ⟨inside.1, inside.2.trans afterPole⟩ inside.2.ne)
    intro t inside
    rw [slope t inside.1 (inside.2.trans beforePole).ne]
    have beforeLate := (inside.2.trans beforePole).trans afterPole
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (sub_nonpos.mpr (pow_le_pow_left₀ inside.1.le inside.2.le 2)))
      (sub_nonpos.mpr (pow_le_pow_left₀ inside.1.le beforeLate.le 2))) (sq_nonneg _)
  · have latePositive := zero_lt_one.trans afterPole
    refine isLocalMin_of_deriv_Ioo afterPole (lt_add_one late)
      (smooth late latePositive afterPole.ne').continuousAt
      (fun t inside => (smooth t (zero_lt_one.trans inside.1) inside.1.ne').differentiableAt.differentiableWithinAt)
      (fun t inside => (smooth t (latePositive.trans inside.1)
        (afterPole.trans inside.1).ne').differentiableAt.differentiableWithinAt)
      (fun t inside => middle t ⟨beforePole.trans inside.1, inside.2⟩ inside.1.ne') ?_
    intro t inside
    rw [slope t (latePositive.trans inside.1) (afterPole.trans inside.1).ne']
    have afterEarly := (beforePole.trans afterPole).trans inside.1
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (sub_nonneg.mpr (pow_le_pow_left₀ earlyPositive.le afterEarly.le 2)))
      (sub_nonneg.mpr (pow_le_pow_left₀ latePositive.le inside.1.le 2))) (sq_nonneg _)

private lemma trajectoryAtPole :
    Tendsto branchX (𝓝[<] 1) atTop ∧ Tendsto branchY (𝓝[<] 1) atBot ∧
    Tendsto branchX (𝓝[>] 1) atBot ∧ Tendsto branchY (𝓝[>] 1) atTop ∧
    Tendsto (fun t => branchY t / branchX t) (𝓝[≠] 1) (𝓝 (-1)) ∧
    Tendsto (fun t => branchY t + branchX t) (𝓝[≠] 1) (𝓝 2) := by
  have numerator : Tendsto (fun t : ℝ => t-2*t^3) (𝓝 1) (𝓝 (-1)) := by
    have continuous : Continuous (fun t : ℝ => t-2*t^3) := by fun_prop
    have limit := continuous.tendsto 1
    norm_num at limit
    exact limit
  have denominator : Tendsto (fun t : ℝ => 1-t^2) (𝓝 1) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (1:ℝ))).pow 2).const_sub 1
  have fromLeft : Tendsto (fun t : ℝ => 1-t^2) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨denominator.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1)] with t inside
    change 0 < 1-t^2
    nlinarith [inside.1, inside.2]
  have fromRight : Tendsto (fun t : ℝ => 1-t^2) (𝓝[>] 1) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨denominator.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (above : 1 < t)
    change 1-t^2 < 0
    nlinarith
  have time := tendsto_id (x := 𝓝 (1:ℝ))
  have nearby : ∀ᶠ t in 𝓝[≠] (1:ℝ), 0 < t ∧ t ≠ 1 :=
    ((lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Tendsto (fun t : ℝ => t/(1-t^2)) (𝓝[<] 1) atTop
    simpa only [id_eq, div_eq_mul_inv, Function.comp_def] using
      (time.mono_left nhdsWithin_le_nhds).pos_mul_atTop zero_lt_one
        (tendsto_inv_nhdsGT_zero.comp fromLeft)
  · change Tendsto (fun t : ℝ => (t-2*t^3)/(1-t^2)) (𝓝[<] 1) atBot
    simpa only [div_eq_mul_inv, Function.comp_def] using
      (numerator.mono_left nhdsWithin_le_nhds).neg_mul_atTop (by norm_num)
        (tendsto_inv_nhdsGT_zero.comp fromLeft)
  · change Tendsto (fun t : ℝ => t/(1-t^2)) (𝓝[>] 1) atBot
    simpa only [id_eq, div_eq_mul_inv, Function.comp_def] using
      (time.mono_left nhdsWithin_le_nhds).pos_mul_atBot zero_lt_one
        (tendsto_inv_nhdsLT_zero.comp fromRight)
  · change Tendsto (fun t : ℝ => (t-2*t^3)/(1-t^2)) (𝓝[>] 1) atTop
    simpa only [div_eq_mul_inv, Function.comp_def] using
      (numerator.mono_left nhdsWithin_le_nhds).neg_mul_atBot (by norm_num)
        (tendsto_inv_nhdsLT_zero.comp fromRight)
  · have quotient := (numerator.div time one_ne_zero).mono_left (nhdsWithin_le_nhds (s := {(1:ℝ)}ᶜ))
    rw [div_one] at quotient
    apply quotient.congr'
    filter_upwards [nearby] with t bounds
    have regular : 1-t^2 ≠ 0 := by
      rcases bounds.2.lt_or_gt with below | above <;> nlinarith [bounds.1]
    unfold branchX branchY
    exact (div_div_div_cancel_right₀ regular (t-2*t^3) t).symm
  · have doubling := (time.const_mul 2).mono_left (nhdsWithin_le_nhds (s := {(1:ℝ)}ᶜ))
    rw [mul_one] at doubling
    apply doubling.congr'
    filter_upwards [nearby] with t bounds
    exact (example_5_4_28 bounds.1.le bounds.2).2.2.1.symm

-- 279:20-280:6 claim TrajectoryLimits | Rational enclosures replace the rounded values in Table 5.4.
theorem p279_l20 :
    let early := √((5-√17)/4)
    let late := √((5+√17)/4)
    early ∈ Ioo (0.468:ℝ) 0.469 ∧ late ∈ Ioo (1.510:ℝ) 1.511 ∧
    IsLocalMax branchY early ∧ IsLocalMin branchY late ∧
    branchY early ∈ Ioo (0.33:ℝ) 0.34 ∧ branchY late ∈ Ioo (4.19:ℝ) 4.21 ∧
    Tendsto branchX atTop (𝓝 0) ∧ Tendsto branchY atTop atTop ∧
    Tendsto branchX (𝓝[<] 1) atTop ∧ Tendsto branchY (𝓝[<] 1) atBot ∧
    Tendsto branchX (𝓝[>] 1) atBot ∧ Tendsto branchY (𝓝[>] 1) atTop ∧
    Tendsto (fun t => branchY t / branchX t) (𝓝[≠] 1) (𝓝 (-1)) ∧
    Tendsto (fun t => branchY t + branchX t) (𝓝[≠] 1) (𝓝 2) := by
  intro early late
  have radical := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)
  have lower : 4.123 < √(17:ℝ) := by nlinarith [Real.sqrt_nonneg (17:ℝ)]
  have upper : √(17:ℝ) < 4.1232 := by nlinarith
  have earlySquare : early^2 = (5-√17)/4 := Real.sq_sqrt (by linarith)
  have lateSquare : late^2 = (5+√17)/4 := Real.sq_sqrt (by positivity)
  have earlyNonnegative : 0 ≤ early := Real.sqrt_nonneg _
  have lateNonnegative : 0 ≤ late := Real.sqrt_nonneg _
  have earlyBounds : early ∈ Ioo (0.468:ℝ) 0.469 := by constructor <;> nlinarith
  have lateBounds : late ∈ Ioo (1.510:ℝ) 1.511 := by constructor <;> nlinarith
  obtain ⟨maximum, minimum⟩ := trajectoryExtrema (early := early) (late := late) (by linarith [earlyBounds.1])
    (by linarith [earlyBounds.2]) (by linarith [lateBounds.1]) earlySquare lateSquare
  have lateX : Tendsto branchX atTop (𝓝 0) := by
    have reciprocal := tendsto_inv_atTop_zero (𝕜 := ℝ)
    have normalized := reciprocal.div ((reciprocal.pow 2).sub_const 1) (by norm_num)
    rw [zero_div] at normalized
    apply normalized.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with t above
    have positive : 0 < t := zero_lt_one.trans above
    unfold branchX
    simp only [Pi.div_apply]
    rw [inv_pow, ← one_div (t^2), div_sub_one (by positivity : t^2 ≠ 0), div_div_eq_mul_div]
    rw [show t⁻¹ * t^2 = t by field_simp]
  have lateY : Tendsto branchY atTop atTop := by
    have unbounded := (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).atTop_add lateX.neg
    apply unbounded.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with t above
    have identity := (example_5_4_28 (zero_lt_one.trans above).le above.ne').2.2.1
    simp only [id_eq]
    linarith
  refine ⟨earlyBounds, lateBounds, maximum, minimum, ?_, ?_, lateX, lateY, trajectoryAtPole⟩
  · have denominator : 0 < 1-early^2 := by linarith
    have cubeLow := mul_le_mul_of_nonneg_left (show 0.219 ≤ early^2 by linarith) earlyNonnegative
    have cubeHigh := mul_le_mul_of_nonneg_left (show early^2 ≤ 0.220 by linarith) earlyNonnegative
    unfold branchY
    constructor
    · rw [lt_div_iff₀ denominator]
      nlinarith only [cubeHigh, earlyBounds.1, earlySquare, lower, upper]
    · rw [div_lt_iff₀ denominator]
      nlinarith only [cubeLow, earlyBounds.2, earlySquare, lower, upper]
  · have denominator : 1-late^2 < 0 := by linarith
    have cubeLow := mul_le_mul_of_nonneg_left (show 2.280 ≤ late^2 by linarith) lateNonnegative
    have cubeHigh := mul_le_mul_of_nonneg_left (show late^2 ≤ 2.281 by linarith) lateNonnegative
    unfold branchY
    constructor
    · rw [lt_div_iff_of_neg denominator]
      nlinarith only [cubeLow, lateBounds.1, lateSquare, lower, upper]
    · rw [div_lt_iff_of_neg denominator]
      nlinarith only [cubeHigh, lateBounds.2, lateSquare, lower, upper]

abbrev InverseCircleArcs := @figure_5_15
abbrev TangentBranches := @figure_5_16
abbrev InverseTangentArcs := @figure_5_17
abbrev PowerIntersection := @figure_5_18
abbrev WrongLogBase := @example_5_4_23_obstruction
abbrev LogBaseSketch := @example_5_4_23_corrected
abbrev SquaredSineSketch := @example_5_4_24
abbrev ObliqueAsymptote := @definition_5_4_4
abbrev VerticalAsymptote := @p274_l16
abbrev ShiftedArctangentSketch := @example_5_4_25
abbrev LogBaseAsymptotes := @p274_l20
abbrev AsymptoteExtraction := @p274_l22
abbrev PolynomialAsymptoteStep := @p274_l37
abbrev RepeatedLinearCoefficient := @p275_l28_obstruction
abbrev PolarSpiral := @example_5_4_26
abbrev CuspSignChart := @example_5_4_27
abbrev CuspMagnitude := @p277_l42_corrected
abbrev CuspMismatch := @p277_l42_obstruction
abbrev CuspAsymptotes := @p277_l45
abbrev CuspCurvature := @table_5_3
abbrev RationalTrajectory := @example_5_4_28
abbrev RationalTurningPoints := @table_5_4
abbrev TrajectoryLimits := @p279_l20
abbrev ReflectedBranches := @p280_l04

end
end Zorich.MathematicalAnalysis1.Chapter05
