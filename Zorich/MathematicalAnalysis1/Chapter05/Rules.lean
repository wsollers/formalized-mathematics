import Zorich.MathematicalAnalysis1.Chapter05.FirstExamples
import Zorich.MathematicalAnalysis1.Chapter04.Inverses
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Polynomial

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Set Filter Topology Real Chapter03
variable {X Y : Set ℝ} {f g : ℝ → ℝ} {x u v : ℝ}

-- 211:18-44 notation Differentiation | Note 7: evaluate the differential at one to recover its coefficient.
theorem p211_l18 (u : ℝ) : definition_5_1_02 u 1 = u := by simp [definition_5_1_02]

-- 211:21-212:39 theorem SumRate | Rule 1(a) on the common domain.
theorem theorem_5_2_1_a (a : HasDerivWithinAt f u X x) (b : HasDerivWithinAt g v X x) :
    HasDerivWithinAt (f+g) (u+v) X x := a.add b

-- 211:28-212:53 theorem ProductRate | Rule 1(b) does not require nonzero factors.
theorem theorem_5_2_1_b (a : HasDerivWithinAt f u X x) (b : HasDerivWithinAt g v X x) :
    HasDerivWithinAt (f*g) (u*g x+f x*v) X x := a.mul b

-- 211:30-212:121 theorem QuotientRate | Rule 1(c), retaining local nonvanishing and the reciprocal-product limit.
theorem theorem_5_2_1_c (a : HasDerivWithinAt f u X x) (b : HasDerivWithinAt g v X x)
    (h : g x ≠ 0) : (∀ᶠ y in 𝓝[X] x, g y ≠ 0) ∧
    Tendsto (fun y => 1/(g x*g y)) (𝓝[X] x) (𝓝 (1/g x^2)) ∧
    HasDerivWithinAt (f/g) ((u*g x-f x*v)/g x^2) X x := by
  rw [sq]
  exact ⟨b.continuousWithinAt.eventually_ne h,
    tendsto_const_nhds.div (b.continuousWithinAt.const_mul _) (mul_ne_zero h h),
    by simpa [sq] using a.div b h⟩

-- 212:122-213:13 corollary LinearCombinationRate | Finite linear combinations include constant multiples.
theorem corollary_5_2_1 (n : ℕ) (a d : Fin n → ℝ) (F : Fin n → ℝ → ℝ)
    (h : ∀ i, HasDerivWithinAt (F i) (d i) X x) :
    HasDerivWithinAt (fun y => ∑ i, a i*F i y) (∑ i, a i*d i) X x :=
  HasDerivWithinAt.fun_sum fun i _ => (h i).const_mul _

-- 213:14-24 corollary FiniteProductRate | Erase just the differentiated index in each summand.
theorem corollary_5_2_2 (n : ℕ) (d : Fin n → ℝ) (F : Fin n → ℝ → ℝ)
    (h : ∀ i, HasDerivWithinAt (F i) (d i) X x) :
    HasDerivWithinAt (fun y => ∏ i, F i y)
      (∑ i, (∏ j ∈ Finset.univ.erase i, F j x)*d i) X x :=
  HasDerivWithinAt.fun_finsetProd fun i _ => h i

-- 213:25-48 corollary DifferentialArithmetic | Corollary 3(a–c) as identities on every displacement.
theorem corollary_5_2_3 (u v a b h : ℝ) :
    let D := definition_5_1_02
    D (u+v) h = D u h + D v h ∧ D (u*b+a*v) h = b*D u h + a*D v h ∧
    (b ≠ 0 → D ((u*b-a*v)/b^2) h = (b*D u h-a*D v h)/b^2) := by
  dsimp [definition_5_1_02]
  refine ⟨by ring, by ring, fun _ => by ring⟩

-- 213:49-214:34 example AffineVelocity | (5.26–28) Each affine coordinate row transforms velocities by its linear part alone.
theorem example_5_2_1 (a b c : ℝ) (h : HasDerivAt f u x) (k : HasDerivAt g v x) :
    HasDerivAt (fun t => a*f t+b*g t+c) (a*u+b*v) x :=
  ((h.const_mul a).add (k.const_mul b)).add_const _

-- 214:35-55 example TangentRate | Tangent away from cosine zeros.
theorem example_5_2_2 (h : cos x ≠ 0) : HasDerivAt tan (1/cos x^2) x := hasDerivAt_tan h

-- 214:56-76 example CotangentRate | Cotangent on its full punctured domain.
theorem example_5_2_3 (h : sin x ≠ 0) :
    HasDerivAt Chapter04.cotangent (-(1/sin x^2)) x := by
  change HasDerivAt (tan ∘ fun z => π/2-z) _ x
  simpa [cos_pi_div_two_sub] using
    (hasDerivAt_tan (by simpa [cos_pi_div_two_sub] using h : cos (π/2-x) ≠ 0)).comp x ((hasDerivAt_id' x).const_sub (π/2))

-- 214:77-215:7 example PolynomialRate | Differentiate monomials coefficientwise, including the constant term.
theorem example_5_2_4 (n : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (fun z => ∑ k ∈ Finset.range (n+1), c k*z^k)
      (∑ k ∈ Finset.range (n+1), c k*(k*x^(k-1))) x :=
  HasDerivAt.fun_sum fun k _ => (hasDerivAt_pow k x).const_mul _

-- 215:9-216:32 theorem DifferentialChain | Compose differentials even when the intermediate displacement vanishes.
theorem theorem_5_2_2 (a : HasDerivWithinAt f u X x) (b : HasDerivWithinAt g v Y (f x))
    (m : MapsTo f X Y) : HasFDerivWithinAt (g ∘ f)
      ((definition_5_1_02 v).comp (definition_5_1_02 u)) X x :=
  b.hasFDerivWithinAt.comp x a.hasFDerivWithinAt m

-- 216:33-35 corollary ScalarChain | Product in the order outer times inner.
theorem corollary_5_2_4 (a : HasDerivWithinAt f u X x) (b : HasDerivWithinAt g v Y (f x))
    (m : MapsTo f X Y) : HasDerivWithinAt (g ∘ f) (v*u) X x := b.comp x a m

-- 216:36-52 counterexample ZeroIntermediateStep | A constant inner function blocks cancellation for every nonzero step.
theorem p216_l36 (h : ℝ) (hh : h ≠ 0) : HasDerivAt (fun _ : ℝ => (1:ℝ)) 0 x ∧
    p198_l12 (fun _ => 1) x h = 0 := ⟨hasDerivAt_const _ _,by simp [p198_l12]⟩

def stages (F : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => id
  | n+1 => F n ∘ stages F n

-- 216:53-62 corollary IteratedChain | Stage k acts on the value after exactly k previous steps.
theorem corollary_5_2_5 (F : ℕ → ℝ → ℝ) (d : ℕ → ℝ) (n : ℕ)
    (h : ∀ i < n, HasDerivAt (F i) (d i) (stages F i x)) :
    HasDerivAt (stages F n) (∏ i ∈ Finset.range n, d i) x := by
  induction n with
  | zero => simpa [stages] using hasDerivAt_id x
  | succ n ih =>
    rw [Finset.prod_range_succ,mul_comm]
    exact (h n (by omega)).comp x (ih fun i hi => h i (by omega))

-- 216:63-217:10 example PowerRate | Arbitrary real exponent on the positive ray.
theorem example_5_2_5 (a : ℝ) (h : 0 < x) :
    HasDerivAt (fun t : ℝ => t^a) (a*x^(a-1)) x := hasDerivAt_rpow_const (.inl h.ne')

-- 217:11-23 example LogarithmicRate | Logarithmic derivative where the value is nonzero.
theorem example_5_2_6 (a : HasDerivAt f u x) (p : f x ≠ 0) :
    HasDerivAt (fun z => log |f z|) (u/f x) x := by simpa [log_abs] using a.log p

-- 217:24-39 example ErrorTransfer | First-order absolute error and the relative error multiplier.
theorem example_5_2_7 (a : HasDerivAt f u x) (p : f x ≠ 0) (h : ℝ) :
    |u*h| / |f x| = |u/f x| * |h| ∧
    Asymptotics.IsLittleO (𝓝 0) (fun z => p198_l12 f x z - z*u) (fun z => z) :=
  ⟨by rw [abs_mul,abs_div]; ring,hasDerivAt_iff_isLittleO_nhds_zero.mp a⟩

-- 217:40-55 claim SlideRule | Equal logarithmic steps yield equal relative changes, with linear coefficient one.
theorem p217_l40 (x h : ℝ) : (exp (x+h)-exp x)/exp x = exp h-1 ∧
    HasDerivAt (fun h => exp h-1) 1 0 :=
  ⟨by rw [exp_add]; field_simp [exp_ne_zero] <;> ring,by simpa using (hasDerivAt_exp 0).sub_const 1⟩

-- 218:4-16 example VariablePower | Differentiate simultaneously in positive base and exponent.
theorem example_5_2_8 (a : HasDerivAt f u x) (b : HasDerivAt g v x) (p : 0 < f x) :
    HasDerivAt (fun z => f z ^ g z) (u*g x*f x^(g x-1)+v*f x^g x*log (f x)) x := a.rpow b p

-- 218:18-54 theorem InverseRate | Reciprocal slope from inverse continuity on Y and a nonzero forward derivative on X.
theorem theorem_5_2_3 (i : x ∈ X) (m : MapsTo f X Y) (n : MapsTo g Y X)
    (k : InvOn g f X Y) (a : HasDerivWithinAt f u X x) (p : u ≠ 0)
    (b : ContinuousWithinAt g Y (f x)) : HasDerivWithinAt g u⁻¹ Y (f x) := by
  have t : Tendsto g (approach Y (f x)) (approach X x) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa [k.1 i] using (b.mono (sdiff_subset (s := Y) (t := {f x}))).tendsto
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact ⟨n hy.1,fun e => hy.2 ((k.2 hy.1).symm.trans (congrArg f e))⟩
  apply definition_5_1_1.mpr
  apply (((definition_5_1_1.mp a).comp t).inv₀ p).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp [Function.comp_def,k.2 hy.1,k.1 i,inv_div]

-- 218:55-219:11 claim InverseDifferentials | Nonzero coefficient iff the linear map is bijective; the inverse is multiplication by its reciprocal.
theorem p218_l55 : (Function.Bijective (definition_5_1_02 u) ↔ u ≠ 0) ∧
    (u ≠ 0 → Function.LeftInverse (definition_5_1_02 u⁻¹) (definition_5_1_02 u)) := by
  have k (a : ℝ) (ha : a ≠ 0) :
      Function.LeftInverse (definition_5_1_02 a⁻¹) (definition_5_1_02 a) := by
    intro t; simp [definition_5_1_02,mul_assoc,ha]
  refine ⟨⟨fun h e => ?_,fun h => ⟨(k u h).injective,?_⟩⟩, k u⟩
  · exact zero_ne_one (h.1 (a₁ := 0) (a₂ := 1) (by simp [e,definition_5_1_02]))
  intro t; exact ⟨t/u,by simp [definition_5_1_02,h]⟩

-- 219:12-32 example ArcsineRate | Positive root from the principal sine branch.
theorem example_5_2_9 (h : |x| < 1) : HasDerivAt arcsin (1/√(1-x^2)) x :=
  hasDerivAt_arcsin (abs_lt.mp h).1.ne' (abs_lt.mp h).2.ne

-- 219:33-54 example ArccosineRate | Negative reciprocal on the open principal branch.
theorem example_5_2_10 (h : |x| < 1) : HasDerivAt arccos (-(1/√(1-x^2))) x :=
  hasDerivAt_arccos (abs_lt.mp h).1.ne' (abs_lt.mp h).2.ne

-- 219:55-70 example ArctangentRate | Inverse tangent is differentiable everywhere.
theorem example_5_2_11 (x : ℝ) : HasDerivAt arctan (1/(1+x^2)) x := hasDerivAt_arctan x

-- 219:71-86 example ArccotangentRate | Use the decreasing inverse with values between zero and π.
theorem example_5_2_12 (x : ℝ) : HasDerivAt Chapter04.arccot (-(1/(1+x^2))) x :=
  (hasDerivAt_arctan x).const_sub _

-- 220:4-25 example ExponentialInverseRate | Rates of inverse positive-base exponential and logarithm multiply to one.
theorem example_5_2_13 (a x : ℝ) (h : 0 < a) (k : a ≠ 1) :
    (a^x*log a)*(1/(a^x*log a)) = 1 := by
  have hn := log_ne_zero_of_pos_of_ne_one h k
  field_simp

abbrev Differentiation := @p211_l18
abbrev SumRate := @theorem_5_2_1_a
abbrev ProductRate := @theorem_5_2_1_b
abbrev QuotientRate := @theorem_5_2_1_c
abbrev LinearCombinationRate := @corollary_5_2_1
abbrev FiniteProductRate := @corollary_5_2_2
abbrev DifferentialArithmetic := @corollary_5_2_3
abbrev AffineVelocity := @example_5_2_1
abbrev TangentRate := @example_5_2_2
abbrev CotangentRate := @example_5_2_3
abbrev PolynomialRate := @example_5_2_4
abbrev DifferentialChain := @theorem_5_2_2
abbrev ScalarChain := @corollary_5_2_4
abbrev ZeroIntermediateStep := @p216_l36
abbrev IteratedChain := @corollary_5_2_5
abbrev PowerRate := @example_5_2_5
abbrev LogarithmicRate := @example_5_2_6
abbrev ErrorTransfer := @example_5_2_7
abbrev SlideRule := @p217_l40
abbrev VariablePower := @example_5_2_8
abbrev InverseRate := @theorem_5_2_3
abbrev InverseDifferentials := @p218_l55
abbrev ArcsineRate := @example_5_2_9
abbrev ArccosineRate := @example_5_2_10
abbrev ArctangentRate := @example_5_2_11
abbrev ArccotangentRate := @example_5_2_12
abbrev ExponentialInverseRate := @example_5_2_13

end
end Zorich.MathematicalAnalysis1.Chapter05
