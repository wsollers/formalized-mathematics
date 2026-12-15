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

-- 248:26-32 open example example_5_3_12 | Need tangent jet 0,1,0,2 and Peano error o(x³), taking the cosine denominator locally nonzero.
-- 248:33-70 open example example_5_3_13 | For positive α compare log cos(1/n^α) with −1/(2n^(2α)), proving convergence exactly for α>1/2.
-- 248:71-249:56 open example example_5_3_14 | Compose the existing cosine and log estimates through degree six to justify O(x⁸); coefficients −1/2,−1/12,−1/45.
-- 249:57-84 open example example_5_3_15 | Recover the zero-through-six log-cosine jet 0,0,−1,0,−2,0,−16 by coefficient uniqueness rather than repeated differentiation.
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

-- 250:50-98 open example example_5_3_18 | Derive the two equivalent odd coefficients ((2n−1)!!)²/(2n+1)! and (2n−1)!!/((2n)!!(2n+1)) with O(x^(2n+3)); the substitution in the derivative is −x².
-- 250:98-98 definition DoubleFactorials | Products over positive odd and even integers, empty product one.
def p250_l98 (n : ℕ) := (∏ i ∈ Finset.range n, (2*i+1),∏ i ∈ Finset.range n, (2*i+2))

-- 251:4-23 open example example_5_3_19 | Need the arctangent-minus-sine over tangent-minus-arcsine limit −1 by cancellation of the common linear terms and opposite cubic coefficients.
-- 251:25-27 exercise PadeConditions | Unique parameters cancel the quadratic and quartic terms; sixth coefficient cannot vanish.
theorem exercise_5_3_1 (a b : ℝ) : (b-1/2-a = 0 ∧ 1/24-b/2 = 0) ↔
    (a = -5/12 ∧ b = 1/12 ∧ -1/720+b/24 ≠ 0) := by
  constructor <;> rintro ⟨p,q⟩
  · exact ⟨by linarith,by linarith,by linarith⟩
  exact ⟨by linarith [q.1],by linarith [q.1]⟩

-- 251:25-27 open exercise exercise_5_3_1_order | Transfer the polynomial cancellations to exact sixth order for the rational approximation of cosine, ruling out higher order.
-- 251:28-30 open exercise exercise_5_3_2 | Show x(1/e−(x/(x+1))^x) tends to −1/(2e) at infinity by a second-order logarithm expansion.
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

-- 251:36-38 open exercise exercise_5_3_5 | Use n!C bounds to force zero at each |x|<1 by geometric decay then extend to both endpoints by continuity.
-- 251:39-40 definition InfimalRate | Infimum of the absolute kth derivative on a nonempty subinterval.
def p251_l39 (f : ℝ → ℝ) (I : Set ℝ) (k : ℕ) := sInf ((fun x => |iteratedDeriv k f x|) '' I)

-- 251:41-48 open exercise exercise_5_3_6_a | Bound μ mₖ(I) by the sum of the order k−1 infima on the two outer intervals by approximating both infima.
-- 251:49-56 open exercise exercise_5_3_6_b | Induct using (a) for 2^(k(k+1)/2)k^k/λ^k with λ the interval length.
-- 251:53-57 open exercise exercise_5_3_6_c | Find a threshold depending only on n for |f′(0)| forcing n−1 distinct zeros of derivative n, via k ordered signs alternating at stage k.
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

-- 252:24-31 open exercise exercise_5_3_9_a | Subtract the two endpoint Taylor formulas on [−a,a] to bound |f′(x)| by M₀/a+(x²+a²)M₂/(2a).
-- 252:32-35 open exercise exercise_5_3_9_b | Optimize at length 2√(M₀/M₂) and for centered whole-line intervals, obtaining constants 2 and √2 respectively; treat M₂=0 separately.
-- 252:36-38 open exercise exercise_5_3_9_c | Supply sharpness sequences for both constants, smoothing the alternating parabolic arcs for a twice differentiable whole-line witness.
-- 252:39-47 open exercise exercise_5_3_9_d | Use 6(b), 9(b) and induction to establish finite intermediate suprema and Mₖ≤2^(k(p−k)/2)M₀^(1−k/p)Mₚ^(k/p).
-- 252:48-57 open exercise exercise_5_3_10 | Resolve the order mismatch in rₙ and prove θ→1/(n+1) for the displayed degree n−1 error, requiring a nonzero derivative of order n+1 at the center.
-- 252:58-253:5 open exercise exercise_5_3_11_a | Repeated Rolle on n+1 distinct zeros must produce a zero of derivative n on the interval.
-- 253:6-12 exercise InterpolationNodes | Use n distinct nodes for both index letters; degree strictly below n.
theorem exercise_5_3_11_b_nodes {n : ℕ} (p : Fin n → ℝ) (h : Function.Injective p) (f : ℝ → ℝ) :
    ∃! P : Polynomial ℝ, P.degree < (Finset.univ : Finset (Fin n)).card ∧
      ∀ i, P.eval (p i) = f (p i) := by
  refine ⟨Lagrange.interpolate Finset.univ p (f ∘ p),
    ⟨Lagrange.degree_interpolate_lt (f ∘ p) h.injOn,fun i =>
      Lagrange.eval_interpolate_at_node (f ∘ p) h.injOn (Finset.mem_univ _)⟩,?_⟩
  exact fun P hp => Lagrange.eq_interpolate_of_eval_eq (f ∘ p) h.injOn hp.1 fun i _ => hp.2 i

-- 253:6-12 open exercise exercise_5_3_11_b | Lagrange remainder ∏(x−xᵢ) f⁽ⁿ⁾(ξ)/n! for n distinct nodes; p and n are mixed in the source.
-- 253:13-15 open exercise exercise_5_3_11_c | Count zeros with positive multiplicities totaling n to obtain an order n−1 zero in the closed node hull.
-- 253:16-28 open exercise exercise_5_3_11_d | Hermite interpolation must allow degree below n, not necessarily exactly n. Need unique matching jets and remainder with each factor raised to the node multiplicity, including one-node Taylor and all-simple Lagrange.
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

-- 253:45-46 open claim p253_l45 | The historical footnote also asserts transcendence of e, still open as p124_l55.
-- 254:4-21 definition FiniteDifference | Apply the last step to the function first; empty list denotes order zero.
def p254_l04 (f : ℝ → ℝ) : List ℝ → ℝ → ℝ
  | [] => f
  | h::hs => p254_l04 (fun x => f (x+h)-f x) hs

-- 254:4-21 claim SecondDifference | Four corners including both unshifted and doubly shifted values.
theorem p254_l09 (f : ℝ → ℝ) (x h k : ℝ) :
    p254_l04 f [k,h] x = f (x+h+k)-f (x+h)-f (x+k)+f x := by simp [p254_l04]; ring

-- 254:22-26 open exercise exercise_5_3_14_a | Iterate the mean value theorem for signed steps with all subset sums in [a,b], obtaining the product times the nth rate inside their hull; separate zero steps.
-- 254:27-33 open exercise exercise_5_3_14_b | Bound deviation from the center derivative times the step product by the interior supremum oscillation times the product of absolute steps.
-- 254:34-40 open exercise exercise_5_3_14_c | Establish the repeated-step quotient limit using pointwise nth differentiability rather than assuming continuity of derivative n.
-- 254:41-56 open exercise exercise_5_3_14_d | For x³ sin(1/x) show the second difference ratio tends to zero while the derivative of the first derivative at zero fails to exist.
-- 255:4-17 open exercise exercise_5_3_15_a | At n=1 the reciprocal of (n−1)^α is undefined; for n≥2 use the mean value theorem to obtain strict comparison by the telescoping difference divided by α.
-- 255:18-22 open exercise exercise_5_3_15_b | Apply (a) with α=σ−1 after separating the first term to prove p-series convergence by telescoping, not by importing the criterion.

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

end
end Zorich.MathematicalAnalysis1.Chapter05
