import Lebl.BasicAnalysis2.Chapter11.Stone
import Lebl.BasicAnalysis2.Chapter11.Peaks
import Lebl.BasicAnalysis2.Chapter11.Takagi
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter11
open Filter Set Polynomial
open scoped Topology Real

def precision (n : ℕ) := 1/(n+1:ℝ)
theorem sharp (n) : 0 < precision n := by unfold precision; positivity
theorem fade : Tendsto precision atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem realApprox (a b : ℝ) (f : ℝ → ℝ) (c : ContinuousOn f (Icc a b)) :
    ∃ P : ℕ → ℝ[X], TendstoUniformlyOn (fun n x => (P n).eval x) f atTop (Icc a b) := by
  choose P h using fun n => exists_polynomial_near_of_continuousOn a b f c _ (sharp n)
  refine ⟨P,Metric.tendstoUniformlyOn_iff.mpr fun ε e => ?_⟩
  filter_upwards [fade.eventually (gt_mem_nhds e)] with n hn x hx
  rw [dist_comm,Real.dist_eq]
  exact (h n x hx).trans hn

theorem theorem_11_7_1 (a b : ℝ) :
    (∀ f : ℝ → ℝ, ContinuousOn f (Icc a b) → ∃ P : ℕ → ℝ[X],
      TendstoUniformlyOn (fun n x => (P n).eval x) f atTop (Icc a b)) ∧
    (∀ f : ℝ → ℂ, ContinuousOn f (Icc a b) → ∃ P : ℕ → ℂ[X],
      TendstoUniformlyOn (fun n (x : ℝ) => (P n).eval (Complex.ofRealHom x)) f atTop (Icc a b)) := by
  refine ⟨realApprox a b,fun f c => ?_⟩
  obtain ⟨P,h⟩ := realApprox a b _ (Complex.continuous_re.comp_continuousOn c)
  obtain ⟨Q,k⟩ := realApprox a b _ (Complex.continuous_im.comp_continuousOn c)
  refine ⟨fun n => (P n).map Complex.ofRealHom + C Complex.I * (Q n).map Complex.ofRealHom,
    Metric.tendstoUniformlyOn_iff.mpr fun ε e => ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (ε/2) (by positivity),
    Metric.tendstoUniformlyOn_iff.mp k (ε/2) (by positivity)] with n u v x hx
  have t := u x hx
  have w := v x hx
  simp only [Function.comp_apply,Real.dist_eq] at t w
  rw [dist_eq_norm,eval_add,eval_mul,eval_C,eval_map_apply,eval_map_apply]
  change ‖f x-((↑((P n).eval x):ℂ)+Complex.I*↑((Q n).eval x))‖ < ε
  apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
  simpa using add_lt_add t w |>.trans_le (by linarith : ε/2+ε/2 ≤ ε)
abbrev WeierstrassApproximation := theorem_11_7_1 -- 179:12-15 Approximate the two real coordinates separately and recombine their polynomials.

def affineRemainder (a b : ℝ) (f : ℝ → ℂ) (x : ℝ) :=
  f ((b-a)*x+a)-f a-x*(f b-f a)
theorem p179_l16 (a b : ℝ) (f : ℝ → ℂ) : affineRemainder a b f 0 = 0 ∧
    affineRemainder a b f 1 = 0 := by simp [affineRemainder]
abbrev EndpointSubtraction := p179_l16 -- 179:16-25 Subtract the chord after transforming to the unit interval.
def p179_l26 (n : ℕ) := (∫ x in (-1:ℝ)..1, (1-x^2)^n)⁻¹
abbrev Normalization := p179_l26 -- 179:26-35 Reciprocal mass of the unscaled bump.
def p179_l33 (n : ℕ) (x : ℝ) := Normalization n*(1-x^2)^n
abbrev DeltaPolynomial := p179_l33 -- 179:26-51 The plotted approximate identity on the symmetric interval.
theorem p179_l36 (n : ℕ) : (∫ x in (-1:ℝ)..1, DeltaPolynomial n x) = 1 ∧
    Function.Even (DeltaPolynomial n) ∧ ∀ x ∈ Icc (-1:ℝ) 1, 0 ≤ DeltaPolynomial n x := by
  have k : 0 < ∫ x in (-1:ℝ)..1, (1-x^2)^n := by
    have v := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f := fun _ => (0:ℝ)) (g := fun x => (1-x^2)^n) (by norm_num : (-1:ℝ) < 1)
      continuousOn_const (by fun_prop) (fun x hx => pow_nonneg (by nlinarith [hx.1,hx.2]) _)
      ⟨0,by norm_num,by simp⟩
    simpa using v
  refine ⟨by
      unfold DeltaPolynomial p179_l33 Normalization p179_l26
      rw [intervalIntegral.integral_const_mul,inv_mul_cancel₀ k.ne'],
    fun x => by simp [DeltaPolynomial,p179_l33],fun x h =>
      mul_nonneg (inv_pos.mpr k).le (pow_nonneg (by nlinarith [h.1,h.2]) _)⟩
abbrev EvenProbabilityBump := p179_l36 -- 179:36-180:4 The polynomial is even, nonnegative on the working interval and has mass one.
def p180_l06 (g : ℝ → ℂ) (n : ℕ) (x : ℝ) :=
  ∫ t in (0:ℝ)..1, g t * DeltaPolynomial n (x-t)
abbrev WeightedAverage := p180_l06 -- 180:5-43 Integrate the translated polynomial weight against the zero-extended data.
theorem p181_l30 (n : ℕ) (δ x : ℝ) (d : 0 ≤ δ) (l : δ ≤ |x|) (h : |x| ≤ 1) :
    DeltaPolynomial n x ≤ Normalization n*(1-δ^2)^n := by
  have k := (p179_l36 n).2.2 0 (by norm_num)
  simp [DeltaPolynomial,p179_l33] at k
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by nlinarith [sq_abs x])
    (by nlinarith [sq_abs x]) _) k
abbrev AwayFromPeak := p181_l30 -- 181:26-37 Away from the origin the unscaled tails have a geometric bound.

theorem corollary_11_7_2 (a b : ℝ) :
    (∃ D : Set C(Icc a b,ℝ), D.Countable ∧ Dense D) ∧
    (∃ D : Set C(Icc a b,ℂ), D.Countable ∧ Dense D) :=
  ⟨TopologicalSpace.exists_countable_dense _,TopologicalSpace.exists_countable_dense _⟩
abbrev SeparableIntervalSpaces := corollary_11_7_2 -- 182:39-47 Both continuous function spaces are separable.

theorem p149_l70 (a b : ℝ) :
    ∃ P : ℕ → ℝ[X], TendstoUniformlyOn (fun n x => (P n).eval x) Takagi atTop (Icc a b) ∧
      (∀ n, Differentiable ℝ (P n).eval) ∧ (∀ x, ¬ DifferentiableAt ℝ Takagi x) := by
  obtain ⟨P,t⟩ := realApprox a b Takagi example_11_2_15.1.continuousOn
  exact ⟨P,t,fun n => (P n).differentiable,example_11_2_15.2⟩
abbrev SmoothApproximantsRoughLimit := p149_l70 -- 149:70-74 Polynomial sequences can converge uniformly on any compact interval to a nowhere differentiable function.
theorem p182_l48 (n : ℕ) (a : ℕ → ℝ) (ε : ℝ) (h : 0 < ε) :
    ∃ b : ℕ → ℚ, ∀ x ∈ Icc (0:ℝ) 1,
      |∑ k ∈ Finset.range (n+1), (a k-b k)*x^k| < ε := by
  have p : 0 < ε/(n+1:ℝ) := by positivity
  choose b l u using fun k => exists_rat_btwn (show a k-ε/(n+1:ℝ) < a k by linarith)
  refine ⟨b,fun x hx => ?_⟩
  apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ < ∑ _k ∈ Finset.range (n+1), ε/(n+1:ℝ) := by
      refine Finset.sum_lt_sum_of_nonempty (by simp) fun i _ => ?_
      rw [abs_mul,abs_of_nonneg (pow_nonneg hx.1 _),abs_of_pos (sub_pos.mpr (u i))]
      exact (mul_le_of_le_one_right (sub_pos.mpr (u i)).le (pow_le_one₀ hx.1 hx.2)).trans_lt (by linarith [l i])
    _ = ε := by simp; field_simp
abbrev RationalCoefficientBudget := p182_l48 -- 182:48-99 Uniform approximation of any finite list of monomials by rational coefficients.
theorem p182_l105 : Continuous (abs : ℝ → ℝ) ∧ ¬ AnalyticAt ℝ (abs : ℝ → ℝ) 0 :=
  ⟨continuous_abs,fun h => not_differentiableAt_abs_zero h.differentiableAt⟩
abbrev NotOneTaylorSeries := p182_l105 -- 182:105-183:15 The absolute value can be approximated by polynomials but is not analytic at zero.

theorem p183_l63 (a b : ℝ) (f : ℝ → ℝ) (c : ContinuousOn f (Icc a b)) (u : Icc a b) :
    ∃ P : ℕ → ℝ[X], (∀ n, (P n).eval u.val = f u) ∧
      TendstoUniformlyOn (fun n x => (P n).eval x) f atTop (Icc a b) := by
  obtain ⟨Q,h⟩ := realApprox _ _ f c
  refine ⟨fun n => Q n+C (f u-(Q n).eval u.val),fun n => by simp,
    Metric.tendstoUniformlyOn_iff.mpr fun ε e => ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (ε/2) (by positivity)] with n hn x hx
  simp only [eval_add,eval_C,Real.dist_eq]
  have k := hn _ u.property
  have l := hn x hx
  rw [Real.dist_eq,abs_lt] at k l
  rw [abs_lt]; constructor <;> linarith
abbrev InterpolateOnePoint := p183_l63 -- 183:63-67 A constant shift enforces any single interpolation constraint.
theorem corollary_11_7_4 (a : ℝ) (h : 0 ≤ a) :
    ∃ P : ℕ → ℝ[X], (∀ n, (P n).eval 0 = 0) ∧
      TendstoUniformlyOn (fun n x => (P n).eval x) abs atTop (Icc (-a) a) := by
  simpa using p183_l63 (-a) a abs continuous_abs.continuousOn ⟨0,neg_nonpos.mpr h,h⟩
abbrev ApproximateAbsFixZero := corollary_11_7_4 -- 183:16-62 Approximate modulus with vanishing constant terms.

theorem p184_l14 {Ω K : Type*} [RCLike K] (x : Ω → K) :
    AlgebraLaws (range (fun p : K[X] => fun t => p.eval (x t))) := by
  constructor
  · rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
    exact ⟨p+q,funext fun _ => eval_add⟩
  · rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
    exact ⟨p*q,funext fun _ => eval_mul⟩
  rintro c _ ⟨p,rfl⟩
  exact ⟨C c*p,funext fun t => by simp⟩
abbrev PolynomialFunctionAlgebra := @p184_l14 -- 184:14-16 Polynomial evaluations form an algebra on every parameter set, including a real interval inside the complex plane.

theorem example_11_7_8 {K : Type*} [Field K] (S : Set K) :
    (∀ x y : S, x ≠ y → ∃ p : K[X], p.eval x.val ≠ p.eval y.val) ∧
    ∀ x : S, ∃ p : K[X], p.eval x.val ≠ 0 :=
  ⟨fun x y h => ⟨X,by simpa using mt Subtype.ext h⟩,fun _ => ⟨1,by simp⟩⟩
abbrev PolynomialSeparation := @example_11_7_8 -- 184:25-27 The indeterminate separates points and one prevents common zeros.
theorem example_11_7_9 (n m x : ℝ) :
    Real.cos (m*x)*Real.cos (n*x) = (Real.cos ((n+m)*x)+Real.cos ((n-m)*x))/2 ∧
    Real.cos (n*(-x)) = Real.cos (n*x) ∧ Set.InjOn Real.cos (Icc 0 π) := by
  refine ⟨?_,by rw [mul_neg,Real.cos_neg],Real.strictAntiOn_cos.injOn⟩
  rw [add_mul,sub_mul,Real.cos_add,Real.cos_sub]; ring
abbrev CosineProductAndSeparation := example_11_7_9 -- 184:28-41 Multiplication preserves cosine spans; reflection obstructs separation except on a half-period.

theorem p184_l42 :
    AlgebraLaws {f : ℝ → ℝ | ∃ p : ℝ[X], p.eval 0 = 0 ∧ ∀ t, p.eval t = f t} ∧
    AlgebraLaws {f : ℝ → ℝ | ∀ x y, f x = f y} := by
  constructor
  · constructor
    · rintro f g ⟨p,hp,e⟩ ⟨q,hq,d⟩
      exact ⟨p+q,by simp [hp,hq],fun t => by simp [e,d]⟩
    · rintro f g ⟨p,hp,e⟩ ⟨q,hq,d⟩
      exact ⟨p*q,by simp [hp],fun t => by simp [e,d]⟩
    rintro c f ⟨p,hp,e⟩
    exact ⟨C c*p,by simp [hp],fun t => by simp [e]⟩
  exact ⟨fun {_ _} h k x y => congrArg₂ (·+·) (h x y) (k x y),
    fun {_ _} h k x y => congrArg₂ (·*·) (h x y) (k x y),fun c {_} h x y => congrArg (c*·) (h x y)⟩
abbrev TwoRestrictedAlgebras := p184_l42 -- 184:42-47 Zero-constant polynomials and constant functions each satisfy the three closure laws.

theorem example_11_7_10 (P : ℕ → ℝ[X]) (z : ∀ n, (P n).eval 0 = 0) (f : ℝ → ℝ)
    (t : TendstoUniformlyOn (fun n x => (P n).eval x) f atTop (Icc 0 1)) :
    f 0 = 0 ∧ f ≠ (fun _ => 1) := by
  have h := tendsto_nhds_unique (t.tendsto_at (show (0:ℝ) ∈ Icc 0 1 by simp))
    (show Tendsto (fun n => (P n).eval 0) atTop (𝓝 0) by simp [z])
  exact ⟨h,fun k => by simp [k] at h⟩
abbrev ClosedVanishingConstraint := example_11_7_10 -- 184:42-45 A zero constant term prevents approximation of one.
theorem p184_l46 {X : Type*} (u : ℕ → ℝ) (f : X → ℝ)
    (h : TendstoUniformly (fun n _ => u n) f atTop) (x y : X) : f x = f y :=
  tendsto_nhds_unique (h.tendsto_at x) (h.tendsto_at y)
abbrev LimitsOfConstants := @p184_l46 -- 184:46-47 Uniform limits of constants never separate two points.

theorem exercise_11_7_6_a (f : ℝ → ℝ) (h : ContinuousOn f (Icc 0 1)) :
    ∃ P : ℕ → ℝ[X], TendstoUniformlyOn (fun n x => (P n).eval (x^2)) f atTop (Icc 0 1) := by
  have k : MapsTo Real.sqrt (Icc 0 1) (Icc 0 1) :=
    fun x hx => ⟨Real.sqrt_nonneg x,by simpa using Real.sqrt_le_sqrt hx.2⟩
  obtain ⟨P,t⟩ := realApprox _ _ _ (h.comp Real.continuous_sqrt.continuousOn k)
  refine ⟨P,Metric.tendstoUniformlyOn_iff.mpr fun ε e => ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp t ε e] with n b x hx
  simpa [Real.sqrt_sq hx.1] using b (x^2) ⟨sq_nonneg _,pow_le_one₀ hx.1 hx.2⟩
abbrev SquaresOnPositiveInterval := exercise_11_7_6_a -- 189:56-59 Approximate after composing with square root.
theorem exercise_11_7_6_b : Continuous (id : ℝ → ℝ) ∧ ¬ ∃ P : ℕ → ℝ[X],
    TendstoUniformlyOn (fun n x => (P n).eval (x^2)) id atTop (Icc (-1) 1) := by
  refine ⟨continuous_id,?_⟩
  rintro ⟨P,t⟩
  have l := t.tendsto_at (show (-1:ℝ) ∈ Icc (-1) 1 by norm_num)
  have r := t.tendsto_at (show (1:ℝ) ∈ Icc (-1) 1 by norm_num)
  norm_num at l r
  exact (by norm_num : (-1:ℝ) ≠ 1) (tendsto_nhds_unique l r)
abbrev OddObstruction := exercise_11_7_6_b -- 189:60-61 The identity gives contradictory endpoint limits.
theorem exercise_11_7_6_c (P : ℝ[X]) : P.eval ((-1:ℝ)^2) = P.eval ((1:ℝ)^2) := by norm_num
abbrev NoSquareSeparation := exercise_11_7_6_c -- 189:62-62 Failure of separation is the precise obstruction.

theorem exercise_11_7_13_a_corrected (f : ℝ → ℝ) (h : ContinuousOn f (Icc (-1) 1))
    (e : ∀ x ∈ Icc (-1:ℝ) 1, f (-x) = f x) :
    ∃ P : ℕ → ℝ[X], TendstoUniformlyOn (fun n x => (P n).eval (x^2)) f atTop (Icc (-1) 1) := by
  obtain ⟨P,t⟩ := exercise_11_7_6_a f (h.mono (Icc_subset_Icc_left (by norm_num)))
  refine ⟨P,Metric.tendstoUniformlyOn_iff.mpr fun ε k => ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp t ε k] with n b x hx
  have w := b |x| ⟨abs_nonneg _,abs_le.mpr hx⟩
  rw [sq_abs] at w
  rcases le_total 0 x with l|l
  · rwa [abs_of_nonneg l] at w
  · rwa [abs_of_nonpos l,e x hx] at w
abbrev ContinuousEvenApproximation := exercise_11_7_13_a_corrected -- 191:25-27 For continuous even data, reflect a square approximant across zero.
theorem exercise_11_7_13_b_corrected (f : ℝ → ℝ) (h : ContinuousOn f (Icc (-1) 1))
    (e : ∀ x ∈ Icc (-1:ℝ) 1, f (-x) = -f x) :
    ∃ P : ℕ → ℝ[X], (∀ n, Function.Odd (P n).eval) ∧
      TendstoUniformlyOn (fun n x => (P n).eval x) f atTop (Icc (-1) 1) := by
  obtain ⟨Q,t⟩ := realApprox _ _ f h
  refine ⟨fun n => C (1/2)*(Q n-(Q n).comp (-X)),fun n x => by simp [eval_comp]; ring,
    Metric.tendstoUniformlyOn_iff.mpr fun ε k => ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp t ε k] with n b x hx
  have r := b x hx
  have l := b (-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩
  rw [e x hx] at l
  simp only [eval_mul,eval_C,eval_sub,eval_comp,eval_neg,eval_X,Real.dist_eq,abs_lt] at r l ⊢
  constructor <;> linarith
abbrev ContinuousOddApproximation := exercise_11_7_13_b_corrected -- 191:28-29 For continuous odd data, antisymmetrization deletes all even terms.

theorem p191_l37_counterexample : ∃ x : Fin 2 → ℝ, x 0 = x 1 ∧
    (∏ i ∈ Finset.univ.erase (0 : Fin 2), (x 0 - x i)) = 0 := by
  refine ⟨fun _ => 0,rfl,Finset.prod_eq_zero (i := 1) (by simp) (sub_self _)⟩
abbrev RepeatedInterpolationNode := p191_l37_counterexample -- 191:37-38 Two identical nodes make the purported nonzero omitted-index product vanish.
theorem p191_l37_corrected (S : Finset ℝ) (x : ℝ) (hx : x ∈ S) (y : ℝ) (hy : y ∈ S) :
    (∏ z ∈ S.erase x, (y-z)) ≠ 0 ↔ y = x := by
  classical
  constructor
  · intro k; by_contra e
    exact k (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨e,hy⟩) (sub_self _))
  rintro rfl
  exact Finset.prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (Finset.mem_erase.mp hi).1.symm
abbrev CardinalNodeProduct := p191_l37_corrected -- 191:37-38 Remove duplicate nodes first, then omit the chosen node from the product of linear factors.
theorem exercise_11_7_14_b (a b : ℝ) (f : ℝ → ℝ) (h : ContinuousOn f (Icc a b))
    (S : Finset ℝ) (hs : ↑S ⊆ Icc a b) : ∃ P : ℕ → ℝ[X],
    (∀ n x, x ∈ S → (P n).eval x = f x) ∧ TendstoUniformlyOn (fun n x => (P n).eval x) f atTop (Icc a b) := by
  classical
  obtain ⟨Q,t⟩ := realApprox _ _ _ h
  let r (n) (x) := f x-(Q n).eval x
  let R (n) := Lagrange.interpolate S id (r n)
  have u : Tendsto (fun n => (R n).toContinuousMapOn (Icc a b)) atTop (𝓝 0) := by
    have w (x : ℝ) (hx : x ∈ S) : Tendsto (fun n => r n x) atTop (𝓝 0) := by
      simpa [r] using (tendsto_const_nhds (x := f x)).sub (t.tendsto_at (hs hx))
    have k := tendsto_finsetSum S (fun x hx =>
      (w x hx).smul (tendsto_const_nhds (x := (Lagrange.basis S id x).toContinuousMapOn (Icc a b))))
    convert k using 1
    · funext n; ext x; simp [R,Lagrange.interpolate_apply,eval_finsetSum]
    · simp
  refine ⟨fun n => Q n+R n,fun n x hx => ?_,Metric.tendstoUniformlyOn_iff.mpr fun ε e => ?_⟩
  · rw [eval_add,show (R n).eval x = r n x from Lagrange.eval_interpolate_at_node
      (v := id) (r := r n) (fun _ _ _ _ h => h) hx]
    simp [r]
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp t (ε/2) (by positivity),
    Metric.tendsto_nhds.mp u (ε/2) (by positivity)] with n k l x hx
  rw [dist_zero_right] at l
  have w : |(R n).eval x| < ε/2 :=
    ((R n).toContinuousMapOn (Icc a b) |>.norm_coe_le_norm ⟨x,hx⟩).trans_lt l
  have v := k x hx
  rw [Real.dist_eq,abs_lt] at v
  rw [abs_lt] at w
  rw [eval_add,Real.dist_eq,abs_lt]; constructor <;> linarith
abbrev ApproximateWithInterpolation := exercise_11_7_14_b -- 191:34-38 A finite Lagrange correction tends to zero in the uniform norm.
theorem exercise_11_7_14_a (a b : ℝ) (f : ℝ → ℝ) (h : ContinuousOn f (Icc a b))
    (x y : Icc a b) : ∃ P : ℕ → ℝ[X],
    (∀ n, (P n).eval x.val = f x ∧ (P n).eval y.val = f y) ∧
    TendstoUniformlyOn (fun n x => (P n).eval x) f atTop (Icc a b) := by
  classical
  obtain ⟨P,k,t⟩ := exercise_11_7_14_b a b f h {x.val,y.val} (by
    intro z hz; simp at hz; rcases hz with rfl|rfl; exact x.property; exact y.property)
  exact ⟨P,fun n => ⟨k n _ (by simp),k n _ (by simp)⟩,t⟩
abbrev TwoFixedValues := exercise_11_7_14_a -- 191:30-33 The two nodes may even coincide.

end Lebl.BasicAnalysis2.Chapter11
