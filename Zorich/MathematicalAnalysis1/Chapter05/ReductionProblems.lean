import Zorich.MathematicalAnalysis1.Chapter05.AlgebraicPrimitives
import Zorich.MathematicalAnalysis1.Chapter04.Alternants
import Mathlib.RingTheory.Polynomial.UniqueFactorization

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Real Set Polynomial
variable {x y t a b c d k u v A B C D : ℝ}

-- 345:60-346:26 open exercise exercise_5_7_1_a | (5.191) Existence of the proper Ostrogradskii split needs a general polynomial construction. The remainder need not be transcendental if p=0.
-- 346:9-26 counterexample NoResidualLogarithm | The proper fraction 1/x² is already a rational derivative with zero residual numerator.
theorem exercise_5_7_1_a_obstruction (hx : x ≠ 0) :
    HasDerivAt (fun t => -1/t) (1/x^2) x ∧ HasDerivAt (fun _ : ℝ => (0:ℝ)) (0/x) x := by
  simpa using And.intro ((p336_l04 (a := 0) (x := x) (by simpa) 0).2)
    (hasDerivAt_const x (0:ℝ))

-- 346:27-38 exercise DenominatorCancellation | Given Q₁ ∣ qQ₁′ (root multiplicities), cancellation gives the denominator qQ₁.
theorem exercise_5_7_1_b (h : c ≠ 0) (k : d ≠ 0) (e : c*v = d*u) (p : ℝ) :
    (a*c-b*u)/c^2+p/d = (a*d-b*v+p*c)/(d*c) := by
  field_simp; nlinarith [congrArg (fun z => b*z) e]

-- 346:27-38 claim DerivativeDivisor | With Q₁ = gcd(Q,Q′) and q = Q/Q₁, differentiate Q = Q₁q and subtract the part divisible by Q₁. This includes constant Q₁.
theorem p346_l37 {K : Type*} [Field K] [CharZero K] [DecidableEq K] (Q : K[X]) (h : Q ≠ 0) :
    let D := EuclideanDomain.gcd Q Q.derivative
    D ∣ (Q/D)*D.derivative := by
  let D := EuclideanDomain.gcd Q Q.derivative
  have k : D*(Q/D) = Q := (exercise_5_3_12_c Q h).1
  have a : D ∣ Q.derivative := EuclideanDomain.gcd_dvd_right _ _
  have e := congrArg Polynomial.derivative k
  rw [derivative_mul] at e
  change D ∣ (Q/D)*D.derivative
  rw [mul_comm,show D.derivative*(Q/D) = Q.derivative-D*(Q/D).derivative by
    rw [← e,add_sub_cancel_right]]
  exact dvd_sub a (dvd_mul_right _ _)

-- 346:39-42 open exercise exercise_5_7_1_c | The gcd construction gives q and Q₁ without roots. Still need solvability of the cleared linear equations for the two degree-bounded numerators.
-- 346:43-46 exercise OstrogradskiiExample | Rational part 1/(x+1)−1/(x+1)²+(x−1)/(2(x²+1)); the remaining simple-pole terms use the corrected Example 17.
theorem exercise_5_7_1_d (h : x ≠ -1) :
    HasDerivAt (fun t => 1/(t+1)-1/(t+1)^2+(t-1)/(2*(t^2+1)))
      (numerator17 x/denominator17 x-(1/(x+1)+(x-1/2)/(x^2+1))) x := by
  have d := hasDerivAt_id' x
  have r : x+1 ≠ 0 := by intro e; apply h; linarith
  have o := hasDerivAt_const x (1:ℝ)
  convert! ((o.div (d.add_const 1) r).sub (o.div ((d.add_const 1).pow 2)
    (pow_ne_zero 2 r))).add ((d.sub_const 1).div (((d.pow 2).add_const 1).const_mul 2)
    (by change 2*(x^2+1) ≠ 0; positivity)) using 1
  rw [(example_5_5_17_corrected x h).2]; norm_num; field_simp <;> ring

-- 346:47-54 exercise EvenNumeratorExtraction | Even/odd grouping P=A+uB, Q=C+uD, where A,…,D depend only on u² and v. Symmetrize away from both poles.
theorem exercise_5_7_2_a (p : C+u*D ≠ 0) (q : C-u*D ≠ 0)
    (h : (A-u*B)/(C-u*D) = (A+u*B)/(C+u*D)) :
    (A+u*B)/(C+u*D) = (A*C-u^2*B*D)/(C^2-u^2*D^2) := by
  rw [show C^2-u^2*D^2 = (C+u*D)*(C-u*D) by ring]
  field_simp at h ⊢; linarith

-- 346:55-56 exercise OddNumeratorExtraction | Odd dependence extracts one u; at u=cos x it supplies exactly d(sin x).
theorem exercise_5_7_2_b (p : C+u*D ≠ 0) (q : C-u*D ≠ 0)
    (h : (A-u*B)/(C-u*D) = -(A+u*B)/(C+u*D)) :
    (A+u*B)/(C+u*D) = u*((B*C-A*D)/(C^2-u^2*D^2)) := by
  rw [show C^2-u^2*D^2 = (C+u*D)*(C-u*D) by ring]
  field_simp at h ⊢; linarith

-- 346:57-59 exercise SimultaneousSign | In the chart v≠0 use u/v as a fixed parameter and apply even extraction in v. On the circle u/v=cot x.
theorem exercise_5_7_2_c (R : ℝ → ℝ → ℝ) (e : ∀ u v, R (-u) (-v) = R u v) (u v : ℝ)
    (p : v ≠ 0) :
    R ((u/v)*v) v = R u v ∧ ∀ z w, R (z*(-w)) (-w) = R (z*w) w := by
  rw [div_mul_cancel₀ _ p]; exact ⟨rfl,fun z w => by rw [mul_neg,e]⟩

-- 346:60-347:12 open exercise exercise_5_7_3_a | Second Euler substitution repeats x₂ and requires a nonnegative ratio; on a bounded real branch of a downward-opening quadratic this ratio is negative.
-- 347:9-12 counterexample WrongRootRatio | For 1−x² at x=0 the radicand is positive but the root ratio is −1.
theorem exercise_5_7_3_a_obstruction : 1-(-1:ℝ)^2 = 0 ∧ 1-(1:ℝ)^2 = 0 ∧
    0 < 1-(0:ℝ)^2 ∧ ((0:ℝ)-(-1))/(0-1) < 0 := by norm_num

-- 347:4-12 correction EulerInversion | For s=±√a use t=y+sx. For roots r and w take t²=ε(x−r)/(x−w) on its real chart, ε=±1.
theorem exercise_5_7_3_a_corrected (s b c x y t : ℝ) (h : y^2=s^2*x^2+b*x+c)
    (e : t=y+s*x) (p : b+2*s*t ≠ 0) :
    x=(t^2-c)/(b+2*s*t) ∧ y=t-s*x ∧
    ∀ r w ε v : ℝ, x-w ≠ 0 → v^2 ≠ ε → v^2=ε*(x-r)/(x-w) →
      x=(v^2*w-ε*r)/(v^2-ε) := by
  refine ⟨?_,by linarith,?_⟩
  · rw [eq_div_iff p,e]; nlinarith
  intro r w ε v l m z
  rw [eq_div_iff l] at z; rw [eq_div_iff (sub_ne_zero.mpr m)]; nlinarith

-- 347:13-16 exercise SecantParametrization | At a real root take Y=0; at a nonzero intercept the same formula gives the intercept version of Euler substitution.
abbrev exercise_5_7_3_b := @p343_l97

-- 347:17-23 definition UnicursalChart | Rational parametrization of the selected real branch, not merely containment of an image in the curve.
def p347_l17 (P : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) :=
  ∃ A B C D : ℝ[X], ∃ T : Set ℝ, (∀ t ∈ T, B.eval t ≠ 0 ∧ D.eval t ≠ 0) ∧
    S = (fun t => (A.eval t/B.eval t,C.eval t/D.eval t)) '' T ∧
    ∀ z ∈ S, P z.1 z.2 = 0

-- 347:17-23 exercise RationalParametricRate | The transformed integrand is R(A/B,C/D) times this rational Jacobian by the chain rule.
theorem exercise_5_7_3_c (A B : ℝ[X]) (p : B.eval t ≠ 0) :
    HasDerivAt (fun z => A.eval z/B.eval z)
      (((derivative A).eval t*B.eval t-A.eval t*(derivative B).eval t)/B.eval t^2) t :=
  (A.hasDerivAt t).div (B.hasDerivAt t) p

-- Use the coefficient arrays of p339_l49 explicitly, so the original
-- denominator, rather than a new choice of representation, fixes the poles.
def pairPolynomial {n : ℕ} (coefficients : Fin n → Fin n → ℝ) (x y : ℝ) :=
  ∑ i, ∑ j, coefficients i j * x ^ i.val * y ^ j.val

private theorem clearChartPower {n : ℕ} (i : Fin n) (x y : ℝ) (nonzero : y ≠ 0) :
    x ^ i.val * y ^ (n - i.val) = (x / y) ^ i.val * y ^ n := by
  calc
    _ = (x / y) ^ i.val * y ^ i.val * y ^ (n - i.val) := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ nonzero)]
    _ = _ := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le i.isLt.le]

private theorem clearChartPolynomial {n : ℕ} (coefficients : Fin n → Fin n → ℝ)
    (A B C D : ℝ[X]) :
    ∃ cleared : ℝ[X], ∀ t : ℝ, B.eval t ≠ 0 → D.eval t ≠ 0 →
      cleared.eval t = pairPolynomial coefficients (A.eval t / B.eval t) (C.eval t / D.eval t) *
        (B.eval t ^ n * D.eval t ^ n) := by
  refine ⟨∑ i, ∑ j, Polynomial.C (coefficients i j) *
    (A ^ i.val * B ^ (n - i.val)) * (C ^ j.val * D ^ (n - j.val)), ?_⟩
  intro t firstDefined secondDefined
  simp only [pairPolynomial, eval_finsetSum, eval_mul, eval_C, eval_pow, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [clearChartPower i _ _ firstDefined, clearChartPower j _ _ secondDefined]
  ring

-- 347:19-23 A single quotient works throughout the chart. The two
-- clearing factors cancel before the rational Jacobian is included.
theorem p347_l19 {n : ℕ} (P Q : Fin n → Fin n → ℝ) (A B C D : ℝ[X]) :
    let x := fun t => A.eval t / B.eval t
    let y := fun t => C.eval t / D.eval t
    let R := fun u v => pairPolynomial P u v / pairPolynomial Q u v
    ∃ numerator denominator : ℝ[X], ∀ t : ℝ, B.eval t ≠ 0 → D.eval t ≠ 0 →
      (denominator.eval t ≠ 0 ↔ pairPolynomial Q (x t) (y t) ≠ 0) ∧
      (pairPolynomial Q (x t) (y t) ≠ 0 →
        R (x t) (y t) * deriv x t = numerator.eval t / denominator.eval t ∧
        ∀ F branch : ℝ → ℝ, branch (x t) = y t →
          HasDerivAt F (R (x t) (branch (x t))) (x t) →
          HasDerivAt (F ∘ x) (numerator.eval t / denominator.eval t) t) := by
  intro x y R
  obtain ⟨top, topValue⟩ := clearChartPolynomial P A B C D
  obtain ⟨bottom, bottomValue⟩ := clearChartPolynomial Q A B C D
  let jacobianTop := A.derivative * B - A * B.derivative
  refine ⟨top * jacobianTop, bottom * B ^ 2, ?_⟩
  intro t firstDefined secondDefined
  have scaleNonzero := mul_ne_zero (pow_ne_zero n firstDefined) (pow_ne_zero n secondDefined)
  have rate : HasDerivAt x (deriv x t) t :=
    (exercise_5_7_3_c A B firstDefined).differentiableAt.hasDerivAt
  constructor
  · rw [eval_mul, eval_pow, bottomValue t firstDefined secondDefined]
    rw [mul_ne_zero_iff, and_iff_left (pow_ne_zero 2 firstDefined),
      mul_ne_zero_iff, and_iff_left scaleNonzero]
  intro _
  have pullback : R (x t) (y t) * deriv x t =
      (top * jacobianTop).eval t / (bottom * B ^ 2).eval t := by
    have rateValue : deriv x t = jacobianTop.eval t / B.eval t ^ 2 := by
      simpa only [x, jacobianTop, eval_sub, eval_mul] using (exercise_5_7_3_c A B firstDefined).deriv
    rw [rateValue, eval_mul, eval_mul, eval_pow, ← div_mul_div_comm,
      topValue t firstDefined secondDefined, bottomValue t firstDefined secondDefined,
      mul_div_mul_right _ _ scaleNonzero] <;> rfl
  refine ⟨pullback, ?_⟩
  intro F branch onBranch primitive
  rw [← pullback]
  exact p342_l25 R F x y branch onBranch primitive rate

-- 347:24-42 open exercise exercise_5_7_3_d | Rationalize the denominator, split off the rational part, and reduce the radical denominator to polynomial, linear pole and irreducible quadratic pole families; the last displayed constant need not equal a.
-- 347:43-52 exercise BinomialReduction | (5.194) t=x^n with q=(m+1)/n−1, on the positive branch. n=0 already has constant binomial factor.
theorem exercise_5_7_4_a (m n p : ℚ) (a b : ℝ) (hx : 0 < x) (h : n ≠ 0) :
    let q : ℚ := (m+1)/n-1
    x^(m:ℝ)*(a+b*x^(n:ℝ))^(p:ℝ) =
    ((a+b*x^(n:ℝ))^(p:ℝ)*(x^(n:ℝ))^(q:ℝ)/n)*(n*x^((n:ℝ)-1)) := by
  dsimp
  have l : (n:ℝ) ≠ 0 := by exact_mod_cast h
  rw [← rpow_mul hx.le]; push_cast
  have e : x^((n:ℝ)*(((m:ℝ)+1)/n-1))*x^((n:ℝ)-1) = x^(m:ℝ) := by
    rw [← rpow_add hx]; congr 1; field_simp <;> ring
  rw [← e]
  generalize x^((n:ℝ)*(((m:ℝ)+1)/n-1)) = u
  generalize x^((n:ℝ)-1) = v
  field_simp <;> ring

-- 347:53-56 open exercise exercise_5_7_4_b | Chebyshev sufficiency: clear rational exponents by roots of t, a+bt or (a+bt)/t respectively when p, q or p+q is integral; necessity requires nondegenerate data.
-- 347:53-56 counterexample DegenerateBinomial | For a=1,b=0,p=q=1/3 none of the three numbers is integral but the primitive is a power.
theorem exercise_5_7_4_b_obstruction (hx : 0 < x) :
    (∀ n : ℤ, (n:ℝ) ≠ 1/3 ∧ (n:ℝ) ≠ 2/3) ∧
    HasDerivAt (fun t : ℝ => t^((1/3:ℝ)+1)/((1/3:ℝ)+1))
      ((1+0*x)^(1/3:ℝ)*x^(1/3:ℝ)) x := by
  constructor
  · intro n
    rcases le_or_gt n 0 with h|h
    · have z : (n:ℝ) ≤ 0 := by exact_mod_cast h
      constructor <;> linarith
    have z : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    constructor <;> linarith
  simpa using p330_l05 (a := 1/3) hx (by norm_num)

-- 347:57-60 exercise CubicReduction | Odd-degree existence from Chapter 4, followed by the exact quartic identity for x=x₀+t².
theorem exercise_5_7_5_a (P : ℝ[X]) (hp : P.natDegree = 3) :
    (∃ r : ℝ, P.IsRoot r) ∧
    ∀ a b c d r t : ℝ, a*r^3+b*r^2+c*r+d=0 →
    a*(r+t^2)^3+b*(r+t^2)^2+c*(r+t^2)+d =
      t^2*(a*t^4+(3*a*r+b)*t^2+(3*a*r^2+2*b*r+c)) := by
  refine ⟨Chapter04.exercise_4_2_11_a (P := P) (by rw [hp]; decide),?_⟩
  intro a b c d r t h; linear_combination h

-- 347:61-65 exercise PullOutSquare | Cubic chart t≥0; reflect x−r if using the lower branch. Quartic input requires no substitution.
theorem exercise_5_7_5_b (R : ℝ → ℝ → ℝ) (r t q : ℝ) (h : 0 ≤ t) :
    R (r+t^2) (√(t^2*q)) = R (r+t^2) (t*√q) := by rw [sqrt_mul (sq_nonneg t),sqrt_sq h]

-- 348:4-9 open exercise exercise_5_7_5_c | A generic quartic after fractional-linear substitution has denominator of fourth, not second, degree. Simultaneous removal of odd terms still needs separate degeneracy analysis.
-- 348:4-9 counterexample QuarticPole | After x=t/(t+1), clearing the denominator of x⁴+1 leaves a numerator nonzero at −1, ruling out a denominator square.
theorem exercise_5_7_5_c_obstruction (P : ℝ → ℝ) :
    ¬ ∀ t : ℝ, t^4+(t+1)^4 = P t*(t+1)^2 := by intro h; simpa using h (-1)

-- 348:4-9 correction QuarticDenominator | Multiply the two transformed quadratic numerators over the fourth power.
theorem exercise_5_7_5_c_corrected (p q r s z w : ℝ) (h : w ≠ 0) :
    ((z/w)^2+p*(z/w)+q)*((z/w)^2+r*(z/w)+s) =
    ((z^2+p*z*w+q*w^2)*(z^2+r*z*w+s*w^2))/w^4 := by field_simp <;> ring

-- 348:10-22 open exercise exercise_5_7_5_d | Produce a nondegenerate real Möbius chart with even factored quartic under the radical, separating repeated roots and zero constant terms.
-- 348:23-26 exercise RadicalConjugation | After grouping even and odd powers of √y, multiply by the conjugate, off the conjugate poles.
theorem exercise_5_7_5_e (p : 0 < y) (q : C^2-y*D^2 ≠ 0) :
    (A+√y*B)/(C+√y*D) = (A*C-y*B*D)/(C^2-y*D^2)+
      (y*(B*C-A*D)/(C^2-y*D^2))/√y := by
  have e : (C+√y*D)*(C-√y*D) = C^2-y*D^2 := by
    rw [← sq_sub_sq,mul_pow,sq_sqrt p.le]
  have k := left_ne_zero_of_mul (show (C+√y*D)*(C-√y*D) ≠ 0 by rwa [e])
  have u := sqrt_pos.mpr p
  field_simp [q,k,u.ne']; ring_nf; rw [sq_sqrt p.le]; field_simp [show -(y*D^2)+C^2 ≠ 0 by intro e; apply q; linarith]; ring

-- 348:27-28 exercise EvenOddSplit | Addition, reflection and scalar multiplication preserve rationality.
theorem exercise_5_7_5_f (R : ℝ → ℝ) :
    let E := fun x => (R x+R (-x))/2
    let O := fun x => (R x-R (-x))/2
    Function.Even E ∧ Function.Odd O ∧ ∀ x, R x = E x+O x := by
  dsimp only; refine ⟨fun x => ?_,fun x => ?_,fun x => ?_⟩ <;> try simp only [neg_neg]
  all_goals ring

-- 348:29-30 exercise RationalParity | Paired extraction after multiplication by the conjugate, before cancellation of removable factors.
theorem exercise_5_7_5_g (p : C+u*D ≠ 0) (q : C-u*D ≠ 0) :
    (A+u*B)/(C+u*D) = (A*C-u^2*B*D)/(C^2-u^2*D^2)+u*((B*C-A*D)/(C^2-u^2*D^2)) := by
  rw [show C^2-u^2*D^2 = (C+u*D)*(C-u*D) by ring]; field_simp <;> ring

-- 348:31-36 exercise RadicalParity | Apply the parity split to the remaining rational numerator of 1/√y.
theorem exercise_5_7_5_h (p : C+x*D ≠ 0) (q : C-x*D ≠ 0) (r y : ℝ) :
    r+((A+x*B)/(C+x*D))/√y =
    r+((A*C-x^2*B*D)/(C^2-x^2*D^2))/√y+((B*C-A*D)/(C^2-x^2*D^2))/√y*x := by
  rw [exercise_5_7_5_g p q]; ring

-- The two axes are x (true) and the radical (false). Work with polynomial
-- identities until all common factors have been removed, before evaluation.
abbrev PlanePolynomial := MvPolynomial Bool ℝ

def planeValue (x y : ℝ) : PlanePolynomial →+* ℝ :=
  MvPolynomial.eval (fun axis : Bool => if axis then x else y)

private def squareAxis (axis : Bool) : PlanePolynomial →ₐ[ℝ] PlanePolynomial :=
  MvPolynomial.aeval (fun i => if i = axis then MvPolynomial.X i ^ 2 else MvPolynomial.X i)

private def reflectAxis (axis : Bool) : PlanePolynomial →ₐ[ℝ] PlanePolynomial :=
  MvPolynomial.aeval (fun i => if i = axis then -MvPolynomial.X i else MvPolynomial.X i)

private theorem squareAxisValue (axis : Bool) (P : PlanePolynomial) (x y : ℝ) :
    planeValue x y (squareAxis axis P) =
      planeValue (if axis then x^2 else x) (if axis then y else y^2) P := by
  induction P using MvPolynomial.induction_on with
  | C coefficient =>
    simp [planeValue, squareAxis, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  | add P Q first second => rw [map_add, map_add, first, second, map_add]
  | mul_X P i previous =>
    rw [map_mul, map_mul, previous, map_mul]
    cases axis <;> cases i <;> simp [planeValue, squareAxis]

-- Multiplying by the selected variable exchanges the groups; the old
-- odd group picks up one power of the new square variable.
private theorem polynomialParity (axis : Bool) (P : PlanePolynomial) :
    ∃ evenPart oddPart : PlanePolynomial,
      P = squareAxis axis evenPart + MvPolynomial.X axis * squareAxis axis oddPart ∧
      reflectAxis axis P = squareAxis axis evenPart - MvPolynomial.X axis * squareAxis axis oddPart := by
  induction P using MvPolynomial.induction_on with
  | C coefficient =>
    refine ⟨MvPolynomial.C coefficient, 0, ?_⟩
    simp [squareAxis, reflectAxis, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  | add P Q first second =>
    obtain ⟨evenP, oddP, valueP, reflectedP⟩ := first
    obtain ⟨evenQ, oddQ, valueQ, reflectedQ⟩ := second
    refine ⟨evenP + evenQ, oddP + oddQ, ?_, ?_⟩
    · rw [valueP, valueQ, map_add, map_add]; ring
    · rw [map_add, reflectedP, reflectedQ, map_add, map_add]; ring
  | mul_X P i previous =>
    obtain ⟨evenP, oddP, valueP, reflectedP⟩ := previous
    by_cases selected : i = axis
    · subst i
      refine ⟨MvPolynomial.X axis * oddP, evenP, ?_, ?_⟩
      · rw [valueP, map_mul]
        simp only [squareAxis, MvPolynomial.aeval_X, if_true]; ring
      · rw [map_mul, reflectedP, map_mul]
        simp only [squareAxis, reflectAxis, MvPolynomial.aeval_X, if_true]; ring
    refine ⟨evenP * MvPolynomial.X i, oddP * MvPolynomial.X i, ?_, ?_⟩
    · rw [valueP, map_mul, map_mul]
      simp only [squareAxis, MvPolynomial.aeval_X, if_neg selected]; ring
    · rw [map_mul, reflectedP, map_mul, map_mul]
      simp only [squareAxis, reflectAxis, MvPolynomial.aeval_X, if_neg selected]; ring

private theorem reflectTwice (axis : Bool) (P : PlanePolynomial) :
    reflectAxis axis (reflectAxis axis P) = P := by
  induction P using MvPolynomial.induction_on with
  | C coefficient => simp [reflectAxis, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  | add P Q first second => rw [map_add, map_add, first, second]
  | mul_X P i previous =>
    rw [map_mul, map_mul, previous]
    by_cases selected : i = axis <;> simp [reflectAxis, selected]

-- Keep the reduced denominators separate: a reflected pole introduced by
-- conjugation may be removable from just one of the two coefficients.
private theorem rationalParityPolynomials (axis : Bool) (P Q : PlanePolynomial) (proper : Q ≠ 0) :
    let square := squareAxis axis
    ∃ E D O T : PlanePolynomial, IsRelPrime E D ∧ IsRelPrime O T ∧
      square D ≠ 0 ∧ square T ≠ 0 ∧
      P * square D * square T =
        Q * (square E * square T + MvPolynomial.X axis * square O * square D) := by
  intro square
  obtain ⟨evenP, oddP, valueP, _⟩ := polynomialParity axis P
  obtain ⟨evenQ, oddQ, valueQ, reflectedQ⟩ := polynomialParity axis Q
  let variableAxis : PlanePolynomial := MvPolynomial.X axis
  let norm := evenQ^2 - variableAxis * oddQ^2
  let evenTop := evenP * evenQ - variableAxis * oddP * oddQ
  let oddTop := oddP * evenQ - evenP * oddQ
  have squareVariable : square variableAxis = variableAxis^2 := by
    simp [square, squareAxis, variableAxis]
  have normValue : square norm = Q * reflectAxis axis Q := by
    rw [reflectedQ, valueQ]
    simp only [norm, map_sub, map_pow, map_mul, squareVariable]
    dsimp only [square, variableAxis]; ring
  have reflectedNonzero : reflectAxis axis Q ≠ 0 := by
    intro vanishes
    apply proper
    rw [← reflectTwice axis Q, vanishes, map_zero]
  have normNonzero : square norm ≠ 0 := by rw [normValue]; exact mul_ne_zero proper reflectedNonzero
  have normPolynomial : norm ≠ 0 := fun vanishes => normNonzero (by rw [vanishes, map_zero])
  have product : P * reflectAxis axis Q = square evenTop + variableAxis * square oddTop := by
    rw [valueP, reflectedQ]
    simp only [evenTop, oddTop, map_sub, map_mul, squareVariable]
    dsimp only [square, variableAxis]; ring
  obtain ⟨E, D, evenFactor, evenReduced, evenNumerator, evenDenominator⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors' evenTop norm normPolynomial
  obtain ⟨O, T, oddFactor, oddReduced, oddNumerator, oddDenominator⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors' oddTop norm normPolynomial
  have evenNonzero : square evenFactor * square D ≠ 0 := by
    rw [← map_mul, evenDenominator]; exact normNonzero
  have oddNonzero : square oddFactor * square T ≠ 0 := by
    rw [← map_mul, oddDenominator]; exact normNonzero
  refine ⟨E, D, O, T, evenReduced, oddReduced, right_ne_zero_of_mul evenNonzero,
    right_ne_zero_of_mul oddNonzero, ?_⟩
  have evenCross : square evenTop * square D = square E * square norm := by
    rw [← evenNumerator, ← evenDenominator, map_mul, map_mul]; ring
  have oddCross : square oddTop * square T = square O * square norm := by
    rw [← oddNumerator, ← oddDenominator, map_mul, map_mul]; ring
  apply mul_right_cancel₀ normNonzero
  change P * square D * square T * square norm =
    Q * (square E * square T + variableAxis * square O * square D) * square norm
  calc
    _ = Q * (square evenTop + variableAxis * square oddTop) * square D * square T := by
      rw [← product, normValue]; ring
    _ = _ := by
      linear_combination Q * square T * evenCross + Q * variableAxis * square D * oddCross

-- 348:23-36 Exercise 5(e–h). First group in the radical, then in x.
-- After multiplication by y, the odd radical term is divided by √y.
theorem p348_l23 (P Q : PlanePolynomial) (proper : Q ≠ 0) :
    ∃ rationalTop rationalBottom evenTop evenBottom oddTop oddBottom : PlanePolynomial,
      IsRelPrime rationalTop rationalBottom ∧ IsRelPrime evenTop evenBottom ∧
      IsRelPrime oddTop oddBottom ∧ rationalBottom ≠ 0 ∧ evenBottom ≠ 0 ∧ oddBottom ≠ 0 ∧
      ∀ x y : ℝ, 0 < y → planeValue x (√y) Q ≠ 0 → planeValue x y rationalBottom ≠ 0 →
        planeValue (x^2) y evenBottom ≠ 0 → planeValue (x^2) y oddBottom ≠ 0 →
        planeValue x (√y) P / planeValue x (√y) Q =
          planeValue x y rationalTop / planeValue x y rationalBottom +
          (planeValue (x^2) y evenTop / planeValue (x^2) y evenBottom) / √y +
          (planeValue (x^2) y oddTop / planeValue (x^2) y oddBottom) / √y * x := by
  obtain ⟨A, B, oddTop, oddBottom, reducedA, _, definedB, definedOdd, radicalSplit⟩ :=
    rationalParityPolynomials false P Q proper
  have oddNonzero : oddBottom ≠ 0 := fun vanishes => definedOdd (by rw [vanishes, map_zero])
  obtain ⟨C, D, E, F, reducedC, reducedE, definedD, definedF, variableSplit⟩ :=
    rationalParityPolynomials true (MvPolynomial.X false * oddTop) oddBottom oddNonzero
  refine ⟨A, B, C, D, E, F, reducedA, reducedC, reducedE,
    fun vanishes => definedB (by rw [vanishes, map_zero]),
    fun vanishes => definedD (by rw [vanishes, map_zero]),
    fun vanishes => definedF (by rw [vanishes, map_zero]), ?_⟩
  -- Cancel the intermediate denominator as a polynomial, not as a value
  -- at the evaluation point, where it might vanish.
  let lift := squareAxis false
  let X₁ : PlanePolynomial := MvPolynomial.X true
  let X₂ : PlanePolynomial := MvPolynomial.X false
  let inSquares := fun R => lift (squareAxis true R)
  have lifted := congrArg lift variableSplit
  simp only [map_mul, map_add, show lift (MvPolynomial.X false) = X₂^2 by
    simp [lift, squareAxis, X₂], show lift (MvPolynomial.X true) = X₁ by
    simp [lift, squareAxis, X₁]] at lifted
  have cleared : P * lift B * inSquares D * inSquares F * X₂ =
      Q * (lift A * inSquares D * inSquares F * X₂ +
        lift B * (inSquares C * inSquares F + X₁ * inSquares E * inSquares D)) := by
    apply mul_right_cancel₀ definedOdd
    dsimp only [inSquares, lift, X₁, X₂] at lifted ⊢
    linear_combination
      squareAxis false (squareAxis true D) * squareAxis false (squareAxis true F) *
        MvPolynomial.X false * radicalSplit + Q * squareAxis false B * lifted
  intro x y positive originalDefined firstDefined secondDefined thirdDefined
  have identity := congrArg (planeValue x (√y)) cleared
  dsimp only [inSquares, lift, X₁, X₂] at identity
  simp only [map_mul, map_add, squareAxisValue, Bool.false_eq_true, if_false, if_true,
    sq_sqrt positive.le, show planeValue x (√y) (MvPolynomial.X false) = √y by simp [planeValue],
    show planeValue x (√y) (MvPolynomial.X true) = x by simp [planeValue]] at identity
  field_simp [(sqrt_pos.mpr positive).ne']
  linear_combination identity

-- Exercise 2 uses the same grouping as Exercise 5, but the symmetry
-- allows the result to be evaluated everywhere the reduced input is defined.
def reflectCoordinates (both : Bool) : PlanePolynomial →ₐ[ℝ] PlanePolynomial :=
  MvPolynomial.aeval (fun i => if i || both then -MvPolynomial.X i else MvPolynomial.X i)

private theorem reflectCoordinatesValue (both : Bool) (P : PlanePolynomial) (u v : ℝ) :
    planeValue u v (reflectCoordinates both P) = planeValue (-u) (if both then -v else v) P := by
  induction P using MvPolynomial.induction_on with
  | C coefficient =>
    simp [planeValue, reflectCoordinates, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  | add P Q first second => rw [map_add, map_add, first, second, map_add]
  | mul_X P i previous =>
    rw [map_mul, map_mul, previous, map_mul]
    cases both <;> cases i <;> simp [planeValue, reflectCoordinates]

-- Equality of rational functions is the cleared polynomial identity.
def quotientSymmetry (P Q : PlanePolynomial) (both odd : Bool) :=
  P * reflectCoordinates both Q =
    (if odd then -1 else 1) * reflectCoordinates both P * Q

private theorem reducedSymmetry {P Q top bottom factor : PlanePolynomial}
    (reduced : IsRelPrime top bottom) (numerator : factor * top = P)
    (denominator : factor * bottom = Q) (proper : Q ≠ 0) {both odd : Bool}
    (symmetry : quotientSymmetry P Q both odd) (u v : ℝ) (defined : planeValue u v bottom ≠ 0) :
    let reflected := planeValue (-u) (if both then -v else v)
    reflected bottom ≠ 0 ∧ reflected top / reflected bottom =
      (if odd then -1 else 1) * (planeValue u v top / planeValue u v bottom) := by
  intro reflected
  have factorNonzero : factor ≠ 0 :=
    left_ne_zero_of_mul (show factor * bottom ≠ 0 by rwa [denominator])
  have involution (R : PlanePolynomial) :
      reflectCoordinates both (reflectCoordinates both R) = R := by
    induction R using MvPolynomial.induction_on with
    | C coefficient => simp [reflectCoordinates, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    | add R S first second => rw [map_add, map_add, first, second]
    | mul_X R i previous =>
      rw [map_mul, map_mul, previous]
      cases both <;> cases i <;> simp [reflectCoordinates]
  have reflectedNonzero : reflectCoordinates both factor ≠ 0 := by
    intro zero
    apply factorNonzero
    rw [← involution factor, zero, map_zero]
  have cleared : quotientSymmetry top bottom both odd := by
    unfold quotientSymmetry at symmetry ⊢
    rw [← numerator, ← denominator, map_mul, map_mul] at symmetry
    apply mul_left_cancel₀ (mul_ne_zero factorNonzero reflectedNonzero)
    linear_combination symmetry
  unfold quotientSymmetry at cleared
  obtain ⟨multiple, divides⟩ := reduced.symm.dvd_of_dvd_mul_left
    (show bottom ∣ top * reflectCoordinates both bottom by rw [cleared]; exact dvd_mul_left _ _)
  have otherDefined : reflected bottom ≠ 0 := by
    intro vanishes
    apply defined
    have back := congrArg (reflectCoordinates both) divides
    rw [involution, map_mul] at back
    rw [back, map_mul, reflectCoordinatesValue, show planeValue (-u) (if both then -v else v)
      bottom = 0 from vanishes, zero_mul]
  refine ⟨otherDefined, ?_⟩
  have atPoint := congrArg (planeValue u v) cleared
  simp only [map_mul, reflectCoordinatesValue] at atPoint
  dsimp only [reflected] at otherDefined ⊢
  cases odd <;> simp at atPoint ⊢ <;> field_simp <;> nlinarith

private theorem parityChart (top bottom : PlanePolynomial) (odd : Bool) :
    ∃ N D : PlanePolynomial, ∀ u v : ℝ, planeValue u v bottom ≠ 0 →
      planeValue (-u) v bottom ≠ 0 →
      planeValue (-u) v top / planeValue (-u) v bottom =
        (if odd then -1 else 1) * (planeValue u v top / planeValue u v bottom) →
      planeValue (u^2) v D ≠ 0 ∧ planeValue u v top / planeValue u v bottom =
        (if odd then u else 1) * (planeValue (u^2) v N / planeValue (u^2) v D) := by
  obtain ⟨evenTop, oddTop, numerator, _⟩ := polynomialParity true top
  obtain ⟨evenBottom, oddBottom, denominator, _⟩ := polynomialParity true bottom
  let coordinate : PlanePolynomial := MvPolynomial.X true
  refine ⟨if odd then oddTop * evenBottom - evenTop * oddBottom
      else evenTop * evenBottom - coordinate * oddTop * oddBottom,
    evenBottom^2 - coordinate * oddBottom^2, ?_⟩
  intro u v defined reflectedDefined symmetry
  have group (P E O : PlanePolynomial)
      (split : P = squareAxis true E + MvPolynomial.X true * squareAxis true O) (t : ℝ) :
      planeValue t v P = planeValue (t^2) v E + t * planeValue (t^2) v O := by
    rw [split, map_add, map_mul, squareAxisValue, squareAxisValue]
    simp [planeValue]
  rw [group bottom _ _ denominator u] at defined
  rw [group bottom _ _ denominator (-u), neg_sq, neg_mul, ← sub_eq_add_neg] at reflectedDefined
  rw [group top _ _ numerator (-u), group bottom _ _ denominator (-u), neg_sq,
    neg_mul, neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg,
    group top _ _ numerator u, group bottom _ _ denominator u] at symmetry
  have evaluation : planeValue (u^2) v coordinate = u^2 := by simp [planeValue, coordinate]
  constructor
  · rw [map_sub, map_pow, map_mul, map_pow, evaluation, ← mul_pow, sq_sub_sq]
    exact mul_ne_zero defined reflectedDefined
  rw [group top _ _ numerator u, group bottom _ _ denominator u]
  cases odd
  · simp only [Bool.false_eq_true, if_false, one_mul, map_sub, map_mul, map_pow, evaluation] at symmetry ⊢
    exact exercise_5_7_2_a defined reflectedDefined symmetry
  · simp only [if_true, neg_one_mul, map_sub, map_mul, map_pow, evaluation] at symmetry ⊢
    exact exercise_5_7_2_b defined reflectedDefined (by rw [neg_div]; exact symmetry)

-- Use either coordinate as scale. The second chart avoids introducing
-- a pole at sin x = 0 when using the tangent substitution.
private theorem rayPolynomial (P : PlanePolynomial) (swap : Bool) :
    ∃ R : PlanePolynomial, ∀ s t : ℝ, planeValue s t R =
      planeValue (if swap then s*t else s) (if swap then s else s*t) P := by
  let scale : PlanePolynomial := MvPolynomial.X true
  let product := scale * MvPolynomial.X false
  let pull : PlanePolynomial →ₐ[ℝ] PlanePolynomial :=
    MvPolynomial.aeval (fun i => if i = swap then product else scale)
  refine ⟨pull P, ?_⟩
  intro s t
  induction P using MvPolynomial.induction_on with
  | C coefficient =>
    simp [pull, planeValue, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  | add P Q first second => rw [map_add, map_add, first, second, map_add]
  | mul_X P i previous =>
    rw [map_mul, map_mul, previous, map_mul]
    cases swap <;> cases i <;> simp [pull, product, scale, planeValue]

-- 346:54-59 Exercise 2(a–c). The reduced denominator fixes the maximal
-- chart. Both substitutions include the Jacobian for pulling back a primitive.
theorem p346_l54 (P Q : PlanePolynomial) (proper : Q ≠ 0) :
    ∃ top bottom factor : PlanePolynomial, IsRelPrime top bottom ∧
      factor * top = P ∧ factor * bottom = Q ∧
      (∀ odd : Bool, quotientSymmetry P Q false odd →
        ∃ N D : PlanePolynomial, (∀ u v : ℝ, planeValue u v bottom ≠ 0 →
          planeValue (u^2) v D ≠ 0 ∧ planeValue u v top / planeValue u v bottom =
            (if odd then u else 1) * (planeValue (u^2) v N / planeValue (u^2) v D)) ∧
        (odd = true → ∀ x : ℝ, planeValue (cos x) (sin x) bottom ≠ 0 →
          let t := sin x
          planeValue (1 - t^2) t D ≠ 0 ∧
          ∀ G : ℝ → ℝ, HasDerivAt G (planeValue (1 - t^2) t N / planeValue (1 - t^2) t D) t →
            HasDerivAt (G ∘ sin) (planeValue (cos x) t top / planeValue (cos x) t bottom) x)) ∧
      (quotientSymmetry P Q true false →
        ∃ A B N D : PlanePolynomial,
          (∀ u v : ℝ, v ≠ 0 → planeValue u v bottom ≠ 0 →
            planeValue (v^2) (u/v) B ≠ 0 ∧ planeValue u v top / planeValue u v bottom =
              planeValue (v^2) (u/v) A / planeValue (v^2) (u/v) B) ∧
          ∀ x : ℝ, cos x ≠ 0 → planeValue (cos x) (sin x) bottom ≠ 0 →
            let t := tan x
            let z := 1 / (1 + t^2)
            planeValue z t D ≠ 0 ∧ ∀ G : ℝ → ℝ,
              HasDerivAt G ((planeValue z t N / planeValue z t D) / (1 + t^2)) t →
              HasDerivAt (G ∘ tan)
                (planeValue (cos x) (sin x) top / planeValue (cos x) (sin x) bottom) x) := by
  obtain ⟨top, bottom, factor, reduced, numerator, denominator⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors' P Q proper
  refine ⟨top, bottom, factor, reduced, numerator, denominator, ?_, ?_⟩
  · intro odd symmetry
    obtain ⟨N, D, chart⟩ := parityChart top bottom odd
    have formula (u v : ℝ) (defined : planeValue u v bottom ≠ 0) :
        planeValue (u^2) v D ≠ 0 ∧ planeValue u v top / planeValue u v bottom =
          (if odd then u else 1) * (planeValue (u^2) v N / planeValue (u^2) v D) := by
      obtain ⟨otherDefined, reflected⟩ :=
        reducedSymmetry reduced numerator denominator proper symmetry u v defined
      exact chart u v defined otherDefined reflected
    refine ⟨N, D, formula, ?_⟩
    rintro rfl x defined
    obtain ⟨noPole, value⟩ := formula (cos x) (sin x) defined
    rw [cos_sq'] at noPole value
    refine ⟨noPole, ?_⟩
    intro G rate
    rw [value, if_pos rfl, mul_comm]
    exact rate.comp x (hasDerivAt_sin x)
  intro symmetry
  have ray (swap : Bool) :
      ∃ N D : PlanePolynomial, ∀ s t : ℝ,
        let point := planeValue (if swap then s*t else s) (if swap then s else s*t)
        point bottom ≠ 0 → planeValue (s^2) t D ≠ 0 ∧
          point top / point bottom = planeValue (s^2) t N / planeValue (s^2) t D := by
    obtain ⟨rayTop, topValue⟩ := rayPolynomial top swap
    obtain ⟨rayBottom, bottomValue⟩ := rayPolynomial bottom swap
    obtain ⟨N, D, chart⟩ := parityChart rayTop rayBottom false
    refine ⟨N, D, ?_⟩
    intro s t point defined
    have reflected := reducedSymmetry reduced numerator denominator proper symmetry
      (if swap then s*t else s) (if swap then s else s*t) defined
    have atPoint := chart s t
    rw [bottomValue, bottomValue, topValue, topValue, neg_mul] at atPoint
    cases swap <;> simp [point] at atPoint reflected defined ⊢ <;>
      exact atPoint defined reflected.1 reflected.2
  obtain ⟨A, B, ratioChart⟩ := ray true
  obtain ⟨N, D, tangentChart⟩ := ray false
  refine ⟨A, B, N, D, ?_, ?_⟩
  · intro u v nonzero defined
    have coordinate : v * (u/v) = u := by field_simp
    simpa [coordinate] using ratioChart v (u/v) (by simpa [coordinate] using defined)
  intro x cosineNonzero defined
  have coordinate : cos x * tan x = sin x := by rw [tan_eq_sin_div_cos]; field_simp
  have atPoint := tangentChart (cos x) (tan x)
  obtain ⟨square, _, tangentRate⟩ := p340_l26 cosineNonzero
  simp only [Bool.false_eq_true, if_false, coordinate, square] at atPoint
  obtain ⟨noPole, value⟩ := atPoint defined
  intro t z
  refine ⟨noPole, ?_⟩
  intro G rate
  rw [value]
  convert! rate.comp x tangentRate using 1
  exact (div_mul_cancel₀ _ (by positivity : 1 + t^2 ≠ 0)).symm

-- 348:37-46 open exercise exercise_5_7_5_i | The odd part uses t² as variable and a quadratic radical. Complete the reduction modulo elementary terms, including A normalization to ±1.
-- 348:47-65 open exercise exercise_5_7_5_j | The four real changes of variable as written fail for m₁<0; need sign-dependent charts, permitted intervals and 0<k<1.
-- 348:47-65 counterexample NegativeLeadingParameter | m₁=−2,m₂=−1 satisfy the size condition, but √m₁ has no real value.
theorem exercise_5_7_5_j_obstruction : |(-2:ℝ)| > |(-1:ℝ)| ∧ 0 < |(-1:ℝ)| ∧
    ¬ ∃ z : ℝ, z^2 = -2 := by
  refine ⟨by norm_num,by norm_num,?_⟩; rintro ⟨z,h⟩; nlinarith [sq_nonneg z]

def ellipticPoly (k x : ℝ) := (1-x^2)*(1-k^2*x^2)

theorem kernelRate (p : 0 < ellipticPoly k x) :
    HasDerivAt (p345_l05 k) (x*(2*k^2*x^2-(1+k^2))/p345_l05 k x) x := by
  have d := hasDerivAt_pow 2 x
  convert! ((d.const_sub 1).mul ((d.const_mul (k^2)).const_sub 1)).sqrt p.ne' using 1
  unfold p345_l05; norm_num; ring

-- 348:66-71 exercise EllipticPowerRecurrence | Differentiate x^(2n+1) times the radical; solve for degree 2n+4 when 0<k<1.
theorem exercise_5_7_5_k_power (n : ℕ) (p : 0 < ellipticPoly k x) :
    HasDerivAt (fun t => t^(2*n+1)*p345_l05 k t)
      (x^(2*n)*((2*n+1:ℝ)-(2*n+2:ℝ)*(1+k^2)*x^2+(2*n+3:ℝ)*k^2*x^4)/p345_l05 k x) x := by
  have e : 0 < p345_l05 k x := sqrt_pos.mpr p
  have s : p345_l05 k x^2 = (1-x^2)*(1-k^2*x^2) := sq_sqrt p.le
  convert! (hasDerivAt_pow (2*n+1) x).mul (kernelRate p) using 1
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,pow_succ x (2*n)]
  field_simp <;> ring_nf; rw [s]; ring

-- 348:72-77 exercise EllipticPoleRecurrence | Differentiate x√P/(x²−a)^m. The numerator at x²=a is −2maP, so nonbranch poles lower by one.
theorem exercise_5_7_5_k_pole (m : ℕ) (p : 0 < ellipticPoly k x) (q : x^2-a ≠ 0) :
    HasDerivAt (fun t => t*p345_l05 k t/(t^2-a)^m)
      ((((ellipticPoly k x+x^2*(2*k^2*x^2-(1+k^2)))*(x^2-a)-2*m*x^2*ellipticPoly k x))/
        ((x^2-a)^(m+1)*p345_l05 k x)) x := by
  have e : 0 < p345_l05 k x := sqrt_pos.mpr p
  have s : p345_l05 k x^2 = ellipticPoly k x := sq_sqrt p.le
  convert! ((hasDerivAt_id' x).mul (kernelRate p)).div
    (((hasDerivAt_pow 2 x).sub_const a).pow m) (pow_ne_zero m q) using 1
  cases m <;> simp only [Pi.pow_apply,Pi.mul_apply,Pi.one_apply,Nat.cast_zero,Nat.cast_succ,Nat.add_sub_cancel,pow_zero,pow_succ] <;>
    field_simp <;> ring_nf <;> rw [s] <;> ring

-- At a simple root of T(z) = z(1-z)(1-k²z), the old leading term
-- vanishes. Cancel z-a once and use (1-2m)T'(a) instead.
private theorem exceptionalRoot (modulus : k ∈ Ioo 0 1)
    (exceptional : a = 0 ∨ a = 1 ∨ a = 1 / k^2) :
    a * (1 - a) * (1 - k^2 * a) = 0 ∧ 1 - 2 * (1 + k^2) * a + 3 * k^2 * a^2 ≠ 0 := by
  have squarePositive := sq_pos_of_pos modulus.1
  have squareSmall : k^2 < 1 := by nlinarith [modulus.1, modulus.2]
  rcases exceptional with rfl | rfl | rfl
  · norm_num
  · constructor
    · simp
    · linarith
  · constructor
    · rw [mul_one_div_cancel squarePositive.ne', sub_self, mul_zero]
    · have reciprocalLarge : 1 < 1 / k^2 := (one_lt_div squarePositive).mpr squareSmall
      have slope : 1 - 2 * (1 + k^2) * (1 / k^2) + 3 * k^2 * (1 / k^2)^2 = 1 / k^2 - 1 := by
        linear_combination (3 * (1 / k^2) - 2) * (mul_one_div_cancel squarePositive.ne')
      rw [slope]
      exact sub_ne_zero.mpr reciprocalLarge.ne'

-- 348:66-77 Lower a pole of order m+1 to order at most m. At m=0
-- the remainder is a linear combination of the two basic power integrands.
theorem p348_l66 (m : ℕ) (modulus : k ∈ Ioo 0 1)
    (exceptional : a = 0 ∨ a = 1 ∨ a = 1 / k^2) :
    let order := (m : ℝ) + 1
    let coefficient := (1 - 2 * order) * (1 - 2 * (1 + k^2) * a + 3 * k^2 * a^2)
    let remainder := fun z => (2 - 2 * order) * (3 * k^2 * a - (1 + k^2)) +
      (3 - 2 * order) * k^2 * (z - a)
    coefficient ≠ 0 ∧ ∀ x : ℝ, 0 < ellipticPoly k x → x^2 - a ≠ 0 →
      HasDerivAt (fun t => t * p345_l05 k t / (t^2 - a)^(m+1))
        (coefficient / ((x^2 - a)^(m+1) * p345_l05 k x) +
          remainder (x^2) / ((x^2 - a)^m * p345_l05 k x)) x := by
  intro order coefficient remainder
  obtain ⟨root, simple⟩ := exceptionalRoot modulus exceptional
  have orderPositive : 1 ≤ order := by
    dsimp [order]
    exact le_add_of_nonneg_left (Nat.cast_nonneg m)
  refine ⟨mul_ne_zero (by linarith : 1 - 2 * order ≠ 0) simple, ?_⟩
  intro x realBranch offPole
  have radicalPositive : 0 < p345_l05 k x := sqrt_pos.mpr realBranch
  have numerator :
      (ellipticPoly k x + x^2 * (2*k^2*x^2 - (1+k^2))) * (x^2 - a) -
          2 * order * x^2 * ellipticPoly k x =
        (x^2 - a) * (coefficient + (x^2 - a) * remainder (x^2)) := by
    dsimp only [ellipticPoly, coefficient, remainder]
    linear_combination -2 * order * root
  convert! exercise_5_7_5_k_pole (m+1) realBranch offPole using 1
  rw [Nat.cast_succ, show (m : ℝ) + 1 = order from rfl, numerator,
    pow_succ (x^2 - a) (m+1), pow_succ (x^2 - a) m]
  field_simp

-- 348:78-88 open exercise exercise_5_7_5_l | The exceptional real poles now lower; conjugate poles and assembly of the full Legendre reduction remain.
-- 348:89-93 exercise CubicLegendreChart | For x=√3 tan² φ−1, k²=(2+√3)/4, the transformed radical after clearing cos⁴ φ is the first-kind kernel at 2φ.
theorem exercise_5_7_5_m (h : cos x ≠ 0) :
    (1+(√3*tan x^2-1)^3)*cos x^4 =
      3*√3*tan x^2*(1-((2+√3)/4)*sin (2*x)^2) := by
  rw [sin_two_mul,tan_eq_sin_div_cos]
  field_simp
  ring_nf; norm_num [sq_sqrt]
  rw [show √(3:ℝ)^3 = 3*√3 by rw [pow_succ, sq_sqrt (by norm_num)]]
  linear_combination 12*√3*sin x^2*(sin x^2+cos x^2+1)*(sin_sq_add_cos_sq x)

-- 348:94-100 exercise TrigonometricLegendreCharts | Respectively sin x=sin φ/√2 and cos(x/2)=cos(α/2) sin φ, with signs fixed on each branch.
theorem exercise_5_7_5_n (x α φ : ℝ) :
    (sin x = sin φ/√2 → cos (2*x) = cos φ^2) ∧
    (cos (x/2) = cos (α/2)*sin φ → cos α-cos x = 2*cos (α/2)^2*cos φ^2) := by
  constructor
  · intro h; rw [cos_two_mul_eq_one_sub,h,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith [sin_sq_add_cos_sq φ]
  intro h
  have q : cos α = 2*cos (α/2)^2-1 := by simpa [mul_div_cancel₀] using cos_two_mul (α/2)
  have p : cos x = 2*cos (x/2)^2-1 := by simpa [mul_div_cancel₀] using cos_two_mul (x/2)
  rw [q,p,h]; linear_combination -2*cos (α/2)^2*(sin_sq_add_cos_sq φ)

private theorem legendreRadicandPositive (modulus : k ∈ Ioo 0 1) (angle : ℝ) :
    0 < 1 - k^2 * sin angle^2 := by
  have squareSmall : k^2 < 1 := by nlinarith [modulus.1, modulus.2]
  exact sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_right (sq_nonneg k)
    (sin_sq_le_one angle)) squareSmall)

-- Normalize both integrals at zero. The first-kind kernel stays regular
-- even when the doubled angle crosses π/2.
private theorem normalizedLegendreIntegrals (modulus : k ∈ Ioo 0 1) :
    ∃ F E, p345_l44 k F E := by
  let radical := fun t : ℝ => √(1 - k^2 * sin t^2)
  have continuousRadical : Continuous radical := by unfold radical; fun_prop
  have continuousKernel : Continuous (fun t => 1 / radical t) :=
    continuous_const.div continuousRadical fun t =>
      (sqrt_pos.mpr (legendreRadicandPositive modulus t)).ne'
  refine ⟨fun t => ∫ s in (0 : ℝ)..t, 1 / radical s, fun t => ∫ s in (0 : ℝ)..t, radical s,
    modulus, by simp, by simp, ?_, ?_⟩
  · exact p327_l36 ordConnected_univ (mem_univ 0) continuousKernel.continuousOn
  · exact p327_l36 ordConnected_univ (mem_univ 0) continuousRadical.continuousOn

-- 348:89-93 Exercise 5(m). The positive tangent selects the increasing
-- chart on the whole interval x > -1, with no change of sign at φ = π/4.
theorem p348_l89 :
    let k := √((2 + √3) / 4)
    ∃ F E, p345_l44 k F E ∧
      definition_5_7_1 (Ioi (-1))
        (fun x => F (2 * arctan (√((x + 1) / √3))) / √(√3))
        (fun x => 1 / √(1 + x^3)) := by
  intro k
  have modulusSquare : k^2 = (2 + √3) / 4 := sq_sqrt (by positivity)
  have modulus : k ∈ Ioo 0 1 := by
    have rootSmall : √(3 : ℝ) < 2 := by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    exact ⟨by unfold k; positivity, by nlinarith⟩
  obtain ⟨F, E, normalized⟩ := normalizedLegendreIntegrals modulus
  refine ⟨F, E, normalized, ?_⟩
  intro x inBranch
  have argumentPositive : 0 < (x + 1) / √3 :=
    div_pos (by linarith [mem_Ioi.mp inBranch]) (by positivity)
  let u := √((x + 1) / √3)
  have tangentPositive : 0 < u := sqrt_pos.mpr argumentPositive
  have coordinate : √3 * u^2 - 1 = x := by
    rw [show u^2 = (x + 1) / √3 from sq_sqrt argumentPositive.le]
    field_simp <;> ring
  let angle := 2 * arctan u
  have kernelPositive := legendreRadicandPositive modulus angle
  have chart := exercise_5_7_5_m (cos_arctan_pos u).ne'
  rw [tan_arctan, coordinate, ← modulusSquare,
    show cos (arctan u)^4 = (1 / (1 + u^2))^2 by
      rw [← cos_sq_arctan]; ring] at chart
  have radical :
      √(1 + x^3) = √(√3) * √3 * u * (1 + u^2) * √(1 - k^2 * sin angle^2) := by
    have productPositive : 0 < √(√3) * √3 * u * (1 + u^2) * √(1 - k^2 * sin angle^2) := by
      positivity
    apply (sqrt_eq_iff_mul_self_eq_of_pos productPositive).mpr
    rw [← sq, mul_pow, mul_pow, mul_pow, mul_pow, sq_sqrt (sqrt_nonneg 3),
      sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sq_sqrt kernelPositive.le]
    field_simp at chart
    unfold angle
    linear_combination -chart
  have tangentRate : HasDerivAt (fun t : ℝ => √((t + 1) / √3))
      ((1 / √3) / (2 * u)) x :=
    (((hasDerivAt_id' x).add_const 1).div_const (√3)).sqrt argumentPositive.ne'
  have angleRate := ((example_5_2_11 u).comp x tangentRate).const_mul 2
  have firstKindRate := hasDerivWithinAt_univ.mp (normalized.2.2.2.1 angle (mem_univ _))
  apply HasDerivAt.hasDerivWithinAt
  convert! (firstKindRate.comp x angleRate).div_const (√(√3)) using 1
  dsimp only
  rw [radical]
  field_simp <;> ring

-- The inverse sine reverses orientation on alternate components.
def orientPrimitive (direction primitive : ℝ → ℝ) (x : ℝ) :=
  if 0 < direction x then primitive x else -primitive x

private theorem orientPrimitiveRate {direction primitive : ℝ → ℝ}
    (continuousDirection : ContinuousAt direction x) (nonzero : direction x ≠ 0)
    (rate : HasDerivAt primitive (direction x / |direction x| * d) x) :
    HasDerivAt (orientPrimitive direction primitive) d x := by
  rcases lt_or_gt_of_ne nonzero with negative | positive
  · rw [abs_of_neg negative, div_neg_eq_neg_div, div_self nonzero, neg_one_mul] at rate
    have reflected := rate.neg
    rw [neg_neg] at reflected
    apply reflected.congr_of_eventuallyEq
    filter_upwards [continuousDirection.eventually (gt_mem_nhds negative)] with t below
    simp [orientPrimitive, not_lt.mpr (le_of_lt (show direction t < 0 from below))]
  rw [abs_of_pos positive, div_self nonzero, one_mul] at rate
  apply rate.congr_of_eventuallyEq
  filter_upwards [continuousDirection.eventually (lt_mem_nhds positive)] with t above
  simp [orientPrimitive, show 0 < direction t from above]

private theorem firstKindArcsinRate {F E : ℝ → ℝ} (normalized : p345_l44 k F E)
    (inside : u^2 < 1) :
    HasDerivAt (fun t => F (arcsin t)) (1 / √(1 - k^2 * u^2) * (1 / √(1 - u^2))) u := by
  have bound := (sq_lt_one_iff_abs_lt_one u).mp inside
  have firstKind := hasDerivWithinAt_univ.mp (normalized.2.2.2.1 (arcsin u) (mem_univ _))
  dsimp only at firstKind
  rw [sin_arcsin (abs_lt.mp bound).1.le (abs_lt.mp bound).2.le] at firstKind
  exact firstKind.comp u (example_5_2_9 bound)

private theorem halfAngleGap (α x : ℝ) :
    cos α - cos x = 2 * (|cos (α/2)|^2 - cos (x/2)^2) := by
  rw [sq_abs, cos_sq, cos_sq, show 2 * (α/2) = α by ring, show 2 * (x/2) = x by ring]
  ring

-- 348:94-100 Exercise 5(n). The limiting modulus one gives a cosecant;
-- at zero the strict positivity domain is empty.
theorem p348_l94 :
    (∃ F E, p345_l44 (1 / √2) F E ∧
      definition_5_7_1 {x | 0 < cos (2*x)}
        (orientPrimitive cos (fun x => F (arcsin (√2 * sin x)) / √2))
        (fun x => 1 / √(cos (2*x)))) ∧
    ∀ α : ℝ, let k := |cos (α/2)|
      (k = 0 ∧ {x | cos x < cos α} = ∅) ∨
      (k = 1 ∧ definition_5_7_1 {x | cos x < cos α}
        (orientPrimitive (fun x => sin (x/2)) (fun x => √2 * log |tan (x/2/2)|))
        (fun x => 1 / √(cos α - cos x))) ∨
      ∃ F E, p345_l44 k F E ∧ definition_5_7_1 {x | cos x < cos α}
        (orientPrimitive (fun x => sin (x/2)) (fun x => -√2 * F (arcsin (cos (x/2) / k))))
        (fun x => 1 / √(cos α - cos x)) := by
  have rootSquare : √(2 : ℝ)^2 = 2 := sq_sqrt (by norm_num)
  have rootPositive : 0 < √(2 : ℝ) := by positivity
  constructor
  · have modulus : (1 / √2 : ℝ) ∈ Ioo 0 1 :=
      ⟨by positivity, (div_lt_one rootPositive).mpr (by nlinarith)⟩
    obtain ⟨F, E, normalized⟩ := normalizedLegendreIntegrals modulus
    refine ⟨F, E, normalized, ?_⟩
    intro x realBranch
    change 0 < cos (2*x) at realBranch
    have chart : 1 - (√2 * sin x)^2 = cos (2*x) := by
      rw [mul_pow, rootSquare, cos_two_mul_eq_one_sub]
    have inside : (√2 * sin x)^2 < 1 := by linarith
    have kernel : 1 - (1 / √2)^2 * (√2 * sin x)^2 = cos x^2 := by
      rw [cos_sq']; field_simp
    have nonzero : cos x ≠ 0 := by
      rw [cos_two_mul] at realBranch
      intro vanishes
      rw [vanishes] at realBranch
      norm_num at realBranch
    apply HasDerivAt.hasDerivWithinAt
    refine orientPrimitiveRate continuous_cos.continuousAt nonzero ?_
    convert! ((firstKindArcsinRate normalized inside).comp x
      ((hasDerivAt_sin x).const_mul (√2))).div_const (√2) using 1
    dsimp only
    rw [kernel, sqrt_sq_eq_abs, chart]
    field_simp <;> ring
  intro α k
  have gap (x : ℝ) : cos α - cos x = 2 * (k^2 - cos (x/2)^2) := halfAngleGap α x
  rcases (abs_nonneg (cos (α/2))).eq_or_lt with zero | positive
  · left
    have vanishes : k = 0 := zero.symm
    refine ⟨vanishes, eq_empty_of_forall_notMem fun x impossible => ?_⟩
    have difference := gap x
    rw [vanishes] at difference
    exact (not_lt.mpr (by nlinarith [sq_nonneg (cos (x/2))] : cos α ≤ cos x)) impossible
  right
  change 0 < k at positive
  rcases (abs_cos_le_one (α/2)).eq_or_lt with unit | small
  · left
    refine ⟨unit, ?_⟩
    intro x realBranch
    change cos x < cos α at realBranch
    have difference : cos α - cos x = 2 * sin (x/2)^2 := by
      rw [gap, show k = 1 from unit, cos_sq']; ring
    have nonzero : sin (x/2) ≠ 0 := by
      intro vanishes
      rw [vanishes] at difference
      linarith
    apply HasDerivAt.hasDerivWithinAt
    refine orientPrimitiveRate (by fun_prop) nonzero ?_
    convert! ((example_5_7_9 nonzero).comp x ((hasDerivAt_id' x).div_const 2)).const_mul
      (√2) using 1
    dsimp only
    rw [difference, sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), sqrt_sq_eq_abs]
    field_simp [(abs_pos.mpr nonzero).ne'] <;> ring_nf <;> norm_num [sq_abs, sq_sqrt] <;> ring
  right
  obtain ⟨F, E, normalized⟩ := normalizedLegendreIntegrals (k := k) ⟨positive, small⟩
  refine ⟨F, E, normalized, ?_⟩
  intro x realBranch
  change cos x < cos α at realBranch
  have inside : (cos (x/2) / k)^2 < 1 := by
    rw [div_pow, div_lt_one (sq_pos_of_pos positive)]
    linarith [gap x]
  have nonzero : sin (x/2) ≠ 0 := by
    intro vanishes
    have identity := sin_sq_add_cos_sq (x/2)
    rw [vanishes] at identity
    have squareSmall : k^2 < 1 := (sq_lt_one_iff₀ positive.le).mpr small
    nlinarith [gap x]
  have kernel : 1 - k^2 * (cos (x/2) / k)^2 = sin (x/2)^2 := by
    rw [show k^2 * (cos (x/2) / k)^2 = cos (x/2)^2 by field_simp]
    linarith [sin_sq_add_cos_sq (x/2)]
  have radical : √(cos α - cos x) = √2 * k * √(1 - (cos (x/2) / k)^2) := by
    have factor : cos α - cos x = 2 * (k^2 * (1 - (cos (x/2) / k)^2)) := by
      rw [gap]; field_simp <;> ring
    rw [factor, sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), sqrt_mul (sq_nonneg k),
      sqrt_sq positive.le, mul_assoc]
  have coordinateRate := ((hasDerivAt_cos (x/2)).comp x
    ((hasDerivAt_id' x).div_const 2)).div_const k
  apply HasDerivAt.hasDerivWithinAt
  refine orientPrimitiveRate (by fun_prop) nonzero ?_
  convert! ((firstKindArcsinRate normalized inside).comp x coordinateRate).const_mul
    (-√2) using 1
  dsimp only
  rw [kernel, sqrt_sq_eq_abs, radical]
  field_simp [(abs_pos.mpr nonzero).ne'] <;> ring_nf <;> norm_num [sq_sqrt] <;> ring

abbrev NoResidualLogarithm := @exercise_5_7_1_a_obstruction
abbrev DenominatorCancellation := @exercise_5_7_1_b
abbrev DerivativeDivisor := @p346_l37
abbrev OstrogradskiiExample := @exercise_5_7_1_d
abbrev EvenNumeratorExtraction := @exercise_5_7_2_a
abbrev OddNumeratorExtraction := @exercise_5_7_2_b
abbrev SimultaneousSign := @exercise_5_7_2_c
abbrev RationalTrigonometricParity := @p346_l54
abbrev WrongRootRatio := @exercise_5_7_3_a_obstruction
abbrev EulerInversion := @exercise_5_7_3_a_corrected
abbrev SecantParametrization := @exercise_5_7_3_b
abbrev UnicursalChart := @p347_l17
abbrev RationalParametricRate := @exercise_5_7_3_c
abbrev RationalParametricIntegral := @p347_l19
abbrev BinomialReduction := @exercise_5_7_4_a
abbrev DegenerateBinomial := @exercise_5_7_4_b_obstruction
abbrev CubicReduction := @exercise_5_7_5_a
abbrev PullOutSquare := @exercise_5_7_5_b
abbrev QuarticPole := @exercise_5_7_5_c_obstruction
abbrev QuarticDenominator := @exercise_5_7_5_c_corrected
abbrev RadicalConjugation := @exercise_5_7_5_e
abbrev EvenOddSplit := @exercise_5_7_5_f
abbrev RationalParity := @exercise_5_7_5_g
abbrev RadicalParity := @exercise_5_7_5_h
abbrev RationalRadicalDecomposition := @p348_l23
abbrev NegativeLeadingParameter := @exercise_5_7_5_j_obstruction
abbrev EllipticPowerRecurrence := @exercise_5_7_5_k_power
abbrev EllipticPoleRecurrence := @exercise_5_7_5_k_pole
abbrev ExceptionalPoleRecurrence := @p348_l66
abbrev CubicLegendreChart := @exercise_5_7_5_m
abbrev CubicLegendrePrimitive := @p348_l89
abbrev TrigonometricLegendreCharts := @exercise_5_7_5_n
abbrev TrigonometricLegendrePrimitives := @p348_l94

end
end Zorich.MathematicalAnalysis1.Chapter05
