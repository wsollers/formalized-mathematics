import Zorich.MathematicalAnalysis1.Chapter05.Mean
import Zorich.MathematicalAnalysis1.Chapter05.Taylor
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Real Set Topology Filter
variable {a b c x p q : ℝ} {f : ℝ → ℝ}

-- 255:26-256:13 proposition DerivativeSignChart | Both strict implications, weak equivalences and constancy criterion on an open interval.
theorem proposition_5_4_1 (h : DifferentiableOn ℝ f (Ioo a b)) :
    ((∀ x ∈ Ioo a b, 0 < deriv f x) → StrictMonoOn f (Ioo a b)) ∧
    ((∀ x ∈ Ioo a b, deriv f x < 0) → StrictAntiOn f (Ioo a b)) ∧
    (MonotoneOn f (Ioo a b) ↔ ∀ x ∈ Ioo a b, 0 ≤ deriv f x) ∧
    (AntitoneOn f (Ioo a b) ↔ ∀ x ∈ Ioo a b, deriv f x ≤ 0) ∧
    ((∀ x ∈ Ioo a b, deriv f x = 0) ↔ ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, f x = f y) := by
  have k := corollary_5_3_1 (convex_Ioo a b) h.continuousOn (by simpa using h)
  rw [isOpen_Ioo.interior_eq] at k
  have m : MonotoneOn f (Ioo a b) ↔ ∀ x ∈ Ioo a b, 0 ≤ deriv f x :=
    ⟨fun u x hx => by rw [← derivWithin_of_isOpen isOpen_Ioo hx]; exact u.derivWithin_nonneg,k.1⟩
  have n : AntitoneOn f (Ioo a b) ↔ ∀ x ∈ Ioo a b, deriv f x ≤ 0 :=
    ⟨fun u x hx => by rw [← derivWithin_of_isOpen isOpen_Ioo hx]; exact u.derivWithin_nonpos,k.2.2.1⟩
  refine ⟨k.2.1,k.2.2.2,m,n,?_⟩
  constructor
  · intro e x hx y hy
    have l := m.mpr fun t ht => (e t ht).ge
    have r := n.mpr fun t ht => (e t ht).le
    rcases le_total x y with u|u
    · exact le_antisymm (l hx hy u) (r hx hy u)
    exact le_antisymm (r hy hx u) (l hy hx u)
  intro e x hx
  exact le_antisymm (n.mp (fun i hi j hj _ => (e i hi j hj).ge) x hx)
    (m.mp (fun i hi j hj _ => (e i hi j hj).le) x hx)

-- 256:14-17 example CubicChart | The cubic increases on both exterior rays and decreases between the turning points.
theorem example_5_4_1 : let g := fun x : ℝ => x^3-3*x+2
    StrictMonoOn g (Iio (-1)) ∧ StrictAntiOn g (Ioo (-1) 1) ∧ StrictMonoOn g (Ioi 1) := by
  intro g
  have h (t : ℝ) : deriv g t = 3*t^2-3 := by
    simpa [g,Pi.sub_def] using (((hasDerivAt_pow 3 t).sub ((hasDerivAt_id' t).const_mul 3)).add_const 2).deriv
  have k : Continuous g := by unfold g; fun_prop
  refine ⟨strictMonoOn_of_deriv_pos (convex_Iio _) k.continuousOn ?_,
    strictAntiOn_of_deriv_neg (convex_Ioo _ _) k.continuousOn ?_,
    strictMonoOn_of_deriv_pos (convex_Ioi _) k.continuousOn ?_⟩ <;>
    intro t ht <;> simp at ht <;> rw [h] <;> nlinarith

-- 256:21-25 proposition CriticalPoint | A local extremum is singular or stationary.
theorem proposition_5_4_2 (h : IsLocalExtr f x) :
    ¬ DifferentiableAt ℝ f x ∨ HasDerivAt f 0 x :=
  or_iff_not_imp_left.mpr fun k => by rw [← h.deriv_eq_zero]; exact (not_not.mp k).hasDerivAt

lemma increasingNotExtreme (u : StrictMono f) (a : ℝ) : ¬ IsLocalExtr f a := by
  rintro (h|h)
  · obtain ⟨t,k,p⟩ := (h.filter_mono (nhdsWithin_le_nhds (s := Iio a)) |>.and self_mem_nhdsWithin).exists
    exact (u p).not_ge k
  obtain ⟨t,k,p⟩ := (h.filter_mono (nhdsWithin_le_nhds (s := Ioi a)) |>.and self_mem_nhdsWithin).exists
  exact (u p).not_ge k

-- 255:59-256:27 counterexample CubicStationary | Strictly increasing cube has stationary zero and no extremum.
theorem example_5_4_2 : StrictMono (fun x : ℝ => x^3) ∧ HasDerivAt (fun x : ℝ => x^3) 0 0 ∧
    ¬ IsLocalExtr (fun x : ℝ => x^3) 0 := by
  have h := (by decide : Odd 3).strictMono_pow (R := ℝ)
  exact ⟨h,by simpa using hasDerivAt_pow 3 (0:ℝ),increasingNotExtreme h _⟩

-- 256:28-36 open example example_5_4_3 | Both displayed branches exclude zero. Without an assigned value the bend is not a member and the pointwise question is undefined.
-- 256:28-36 counterexample MissingBendValue | Assigning one instead gives a strict maximum.
theorem example_5_4_3_obstruction :
    ∀ᶠ z in 𝓝[≠] (0:ℝ), (if z = 0 then 1 else if 0 < z then z else 2*z) < 1 := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))]
    with z (hz : z ≠ 0) (h : z < 1)
  split_ifs <;> grind

-- 256:28-36 correction IncreasingCorner | Zero completion gives incompatible slopes and no extremum.
theorem example_5_4_3_corrected : let g := fun z : ℝ => if 0 < z then z else 2*z
    ¬ DifferentiableAt ℝ g 0 ∧ ¬ IsLocalExtr g 0 := by
  intro g
  have h : StrictMono g := by intro x y k; unfold g; split_ifs <;> linarith
  refine ⟨fun k => ?_,increasingNotExtreme h 0⟩
  apply not_differentiableAt_abs_zero
  have e : (abs : ℝ → ℝ) = fun z => 3*z-2*g z := by
    ext z; unfold g; split_ifs with q
    · rw [abs_of_pos q]; ring
    rw [abs_of_nonpos (le_of_not_gt q)]; ring
  rw [e]; fun_prop

-- 256:37-257:7 example SquareEndpoint | The maximum on [−2,1] is four at the left endpoint.
theorem example_5_4_4 : IsGreatest ((fun x : ℝ => x^2) '' Icc (-2) 1) 4 := by
  refine ⟨⟨-2,by norm_num,by norm_num⟩,?_⟩
  rintro _ ⟨x,⟨l,r⟩,rfl⟩; nlinarith

lemma oneSide (h : ContinuousAt f c) (l : a < c) (r : c < b)
    (d : ∀ x ∈ Ioo a b, x ≠ c → DifferentiableAt ℝ f x)
    {x : ℝ} (hx : x ∈ Ioo a b) (ne : x ≠ c) :
    ∃ t ∈ uIoo c x, f x - f c = deriv f t*(x-c) := by
  have k : ContinuousOn f (Icc a b ∩ Ioo a b) := by
    intro z hz
    by_cases e : z = c
    · subst z; exact h.continuousWithinAt
    exact (d z hz.2 e).continuousAt.continuousWithinAt
  rcases ne.lt_or_gt with p|p
  · rw [uIoo_of_ge p.le]
    obtain ⟨t,i,j⟩ := theorem_5_3_1 p (k.mono (by intro y hy; constructor <;> constructor <;>
      linarith [hx.1,hy.1,hy.2])) (fun y hy => (d y ⟨hx.1.trans hy.1,hy.2.trans r⟩ hy.2.ne).differentiableWithinAt)
    exact ⟨t,i,by linear_combination -j⟩
  rw [uIoo_of_le p.le]
  exact theorem_5_3_1 p (k.mono (by intro y hy; constructor <;> constructor <;>
    linarith [hx.2,hy.1,hy.2])) (fun y hy => (d y ⟨l.trans hy.1,hy.2.trans hx.2⟩ hy.1.ne').differentiableWithinAt)

-- 257:11-258:11 proposition FirstSignTest | All four sign patterns (a–d) via the signed difference on the two punctured sides.
theorem proposition_5_4_3 (h : ContinuousAt f c) (l : a < c) (r : c < b)
    (d : ∀ x ∈ Ioo a b, x ≠ c → DifferentiableAt ℝ f x)
    (P Q : Prop) [Decidable P] [Decidable Q]
    (hL : ∀ t ∈ Ioo a c, if P then 0 < deriv f t else deriv f t < 0)
    (hR : ∀ t ∈ Ioo c b, if Q then 0 < deriv f t else deriv f t < 0) :
    (∀ x ∈ Ioo a c, if P then f x < f c else f c < f x) ∧
    (∀ x ∈ Ioo c b, if Q then f c < f x else f x < f c) := by
  constructor
  · intro x hx
    obtain ⟨t,ht,e⟩ := oneSide h l r d ⟨hx.1,hx.2.trans r⟩ hx.2.ne
    rw [uIoo_of_ge hx.2.le] at ht
    have k := hL t ⟨hx.1.trans ht.1,ht.2⟩
    split_ifs at * <;> nlinarith [hx.2]
  intro x hx
  obtain ⟨t,ht,e⟩ := oneSide h l r d ⟨l.trans hx.1,hx.2⟩ hx.1.ne'
  rw [uIoo_of_le hx.1.le] at ht
  have k := hR t ⟨ht.1,ht.2.trans hx.2⟩
  split_ifs at * <;> nlinarith [hx.1]

-- 257:29-43 example OscillatingMinimum | The quadratic envelope forces a strict minimum; the derivative away from zero has an oscillating cosine term.
theorem example_5_4_5 (x : ℝ) (hx : x ≠ 0) : 0 < 2*x^2+ripple x ∧
    HasDerivAt (fun t => 2*t^2+ripple t) (4*x+2*x*sin x⁻¹-cos x⁻¹) x := by
  refine ⟨by nlinarith [(abs_le.mp (figure_5_5 x)).1,sq_pos_of_ne_zero hx],?_⟩
  convert! ((hasDerivAt_pow 2 x).const_mul 2).add (exercise_5_2_2_b x) using 1
  simp [hx] <;> ring

-- Adding full turns preserves the phase while making its reciprocal arbitrarily small.
lemma smallReciprocalPhase (θ : ℝ) {ε : ℝ} (radiusPositive : 0 < ε) :
    ∃ x ∈ Ioo 0 ε, sin x⁻¹ = sin θ ∧ cos x⁻¹ = cos θ := by
  obtain ⟨n, enoughTurns⟩ := exists_nat_gt ((ε⁻¹ - θ) / (2 * π))
  have phaseLarge : ε⁻¹ < θ + (n : ℝ) * (2 * π) := by
    linarith only [(div_lt_iff₀ two_pi_pos).mp enoughTurns]
  have phasePositive := lt_trans (inv_pos.mpr radiusPositive) phaseLarge
  refine ⟨(θ + (n : ℝ) * (2 * π))⁻¹,
    ⟨inv_pos.mpr phasePositive, (inv_lt_comm₀ phasePositive radiusPositive).mpr phaseLarge⟩,
    ?_, ?_⟩
  · rw [inv_inv, sin_add_nat_mul_two_pi]
  · rw [inv_inv, cos_add_nat_mul_two_pi]

-- 257:36-43 claim OscillatingDerivativeSigns | Both signs occur on each side of the minimum.
theorem p257_l36 (ε : ℝ) (radiusPositive : 0 < ε) :
    let g := fun t : ℝ => 2*t^2 + ripple t
    ∃ u ∈ Ioo 0 ε, ∃ v ∈ Ioo 0 ε,
      deriv g u < 0 ∧ deriv g (-u) < 0 ∧ 0 < deriv g v ∧ 0 < deriv g (-v) := by
  intro g
  -- Below 1/4 the term 4x cannot outweigh a cosine of magnitude one.
  have smallRadius : 0 < min ε (1/4) := lt_min radiusPositive (by norm_num)
  obtain ⟨u, uSmall, sinEven, cosEven⟩ := smallReciprocalPhase 0 smallRadius
  obtain ⟨v, vSmall, sinOdd, cosOdd⟩ := smallReciprocalPhase π smallRadius
  have uBound : u < 1/4 := uSmall.2.trans_le (min_le_right _ _)
  have vBound : v < 1/4 := vSmall.2.trans_le (min_le_right _ _)
  have derivativeAt (x : ℝ) (nonzero : x ≠ 0) :
      deriv g x = 4*x + 2*x*sin x⁻¹ - cos x⁻¹ :=
    (example_5_4_5 x nonzero).2.deriv
  refine ⟨u, ⟨uSmall.1, uSmall.2.trans_le (min_le_left _ _)⟩,
    v, ⟨vSmall.1, vSmall.2.trans_le (min_le_left _ _)⟩, ?_, ?_, ?_, ?_⟩
  · rw [derivativeAt u uSmall.1.ne', sinEven, cosEven, sin_zero, cos_zero, mul_zero, add_zero]
    linarith only [uBound]
  · rw [derivativeAt (-u) (neg_lt_zero.mpr uSmall.1).ne, inv_neg, sin_neg, cos_neg,
      sinEven, cosEven, sin_zero, cos_zero, neg_zero, mul_zero, add_zero]
    linarith only [uSmall.1]
  · rw [derivativeAt v vSmall.1.ne', sinOdd, cosOdd, sin_pi, cos_pi, mul_zero, add_zero]
    linarith only [vSmall.1]
  · rw [derivativeAt (-v) (neg_lt_zero.mpr vSmall.1).ne, inv_neg, sin_neg, cos_neg,
      sinOdd, cosOdd, sin_pi, cos_pi, neg_zero, mul_zero, add_zero]
    linarith only [vBound]

-- 258:12-41 proposition FirstNonzeroDerivativeTest | The first nonzero derivative has order n+1.
theorem proposition_5_4_4 {n : ℕ}
    (lowerDerivatives : ∀ i < n, ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ (iteratedDeriv i f) x)
    (lastDerivative : DifferentiableAt ℝ (iteratedDeriv n f) a)
    (vanishing : ∀ i < n, iteratedDeriv (i+1) f a = 0)
    (nonzero : iteratedDeriv (n+1) f a ≠ 0) :
    (Odd (n+1) → ¬ IsLocalExtr f a) ∧
    (Even (n+1) →
      (0 < iteratedDeriv (n+1) f a → ∀ᶠ x in 𝓝[≠] a, f a < f x) ∧
      (iteratedDeriv (n+1) f a < 0 → ∀ᶠ x in 𝓝[≠] a, f x < f a)) := by
  have lowerPolynomial (x : ℝ) (k : ℕ) (orderBound : k ≤ n) :
      taylorWithinEval f k univ a x = f a := by
    induction k with
    | zero => exact taylor_within_zero_eval f univ a x
    | succ k previous =>
      rw [taylorWithinEval_succ, iteratedDerivWithin_univ, vanishing k orderBound,
        smul_zero, add_zero, previous (Nat.le_of_succ_le orderBound)]
  have remainder := proposition_5_3_4 (f := f) (n := n) convex_univ (mem_univ a)
    (by simpa only [nhdsWithin_univ, iteratedDerivWithin_univ, differentiableWithinAt_univ]
          using lowerDerivatives)
    (by simpa only [iteratedDerivWithin_univ, differentiableWithinAt_univ] using lastDerivative)
  rw [nhdsWithin_univ] at remainder
  let coefficient := iteratedDeriv (n+1) f a / (n+1).factorial
  let ratio (x : ℝ) := (f x - f a) / (x-a)^(n+1)
  -- Dividing (5.82) by the leading power leaves the coefficient plus a vanishing error.
  have ratioLimit : Tendsto ratio (𝓝[≠] a) (𝓝 coefficient) := by
    have errorLimit := remainder.tendsto_div_nhds_zero.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
    have sumLimit := errorLimit.add_const coefficient
    rw [zero_add] at sumLimit
    apply sumLimit.congr'
    filter_upwards [self_mem_nhdsWithin] with x (distinct : x ≠ a)
    have displacement : x-a ≠ 0 := sub_ne_zero.mpr distinct
    unfold p238_l42 coefficient ratio
    rw [taylorWithinEval_succ, lowerPolynomial x n le_rfl, iteratedDerivWithin_univ,
      smul_eq_mul, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  have recover (x : ℝ) (distinct : x ≠ a) : ratio x * (x-a)^(n+1) = f x - f a :=
    div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr distinct))
  have factorialPositive : (0 : ℝ) < (n+1).factorial := by positivity
  have positiveRatio (positive : 0 < iteratedDeriv (n+1) f a) :
      ∀ᶠ x in 𝓝[≠] a, 0 < ratio x :=
    ratioLimit.eventually (lt_mem_nhds (div_pos positive factorialPositive))
  have negativeRatio (negative : iteratedDeriv (n+1) f a < 0) :
      ∀ᶠ x in 𝓝[≠] a, ratio x < 0 :=
    ratioLimit.eventually (gt_mem_nhds (div_neg_of_neg_of_pos negative factorialPositive))
  constructor
  · intro oddOrder extremum
    have oneSide : ∀ᶠ x in 𝓝 a, ∀ᶠ y in 𝓝 a,
        (f a ≤ f x ∧ f a ≤ f y) ∨ (f x ≤ f a ∧ f y ≤ f a) := by
      rcases extremum with minimum | maximum
      · filter_upwards [minimum] with x aboveX
        filter_upwards [minimum] with y aboveY
        exact .inl ⟨aboveX, aboveY⟩
      · filter_upwards [maximum] with x belowX
        filter_upwards [maximum] with y belowY
        exact .inr ⟨belowX, belowY⟩
    have sameSign : ∀ᶠ x in 𝓝[≠] a, 0 < ratio x * iteratedDeriv (n+1) f a := by
      rcases nonzero.lt_or_gt with negative | positive
      · exact (negativeRatio negative).mono fun _ sign => mul_pos_of_neg_of_neg sign negative
      · exact (positiveRatio positive).mono fun _ sign => mul_pos sign positive
    obtain ⟨x, ⟨leftSign, (left : x < a)⟩, comparison⟩ :=
      (((sameSign.filter_mono (nhdsLT_le_nhdsNE a)).and self_mem_nhdsWithin).and
        (oneSide.filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨y, ⟨rightSign, (right : a < y)⟩, bounds⟩ :=
      (((sameSign.filter_mono (nhdsGT_le_nhdsNE a)).and self_mem_nhdsWithin).and
        (comparison.filter_mono nhdsWithin_le_nhds)).exists
    have leftProduct := mul_neg_of_pos_of_neg leftSign (oddOrder.pow_neg_iff.mpr (sub_neg.mpr left))
    have rightProduct := mul_pos rightSign (pow_pos (sub_pos.mpr right) (n+1))
    rw [mul_right_comm, recover x left.ne] at leftProduct
    rw [mul_right_comm, recover y right.ne'] at rightProduct
    rcases bounds with ⟨aboveX, aboveY⟩ | ⟨belowX, belowY⟩
    · rcases nonzero.lt_or_gt with negative | positive
      · exact rightProduct.not_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr aboveY) negative.le)
      · exact leftProduct.not_ge (mul_nonneg (sub_nonneg.mpr aboveX) positive.le)
    · rcases nonzero.lt_or_gt with negative | positive
      · exact leftProduct.not_ge (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr belowX) negative.le)
      · exact rightProduct.not_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr belowY) positive.le)
  · intro evenOrder
    constructor
    · intro positive
      filter_upwards [self_mem_nhdsWithin, positiveRatio positive] with x (distinct : x ≠ a) sign
      rw [← sub_pos, ← recover x distinct]
      exact mul_pos sign (evenOrder.pow_pos (sub_ne_zero.mpr distinct))
    · intro negative
      filter_upwards [self_mem_nhdsWithin, negativeRatio negative] with x (distinct : x ≠ a) sign
      rw [← sub_neg, ← recover x distinct]
      exact mul_neg_of_neg_of_pos sign (evenOrder.pow_pos (sub_ne_zero.mpr distinct))

-- 258:42-259:15 figure OpticalTravelTime | Fig. 5.10: two straight segments on opposite sides of the interface with speeds c₁,c₂.
def figure_5_10 (a h k u v t : ℝ) := √(h^2+t^2)/u + √(k^2+(a-t)^2)/v

private lemma travelTimeRate {h k u v : ℝ} (firstHeight : 0 < h) (secondHeight : 0 < k)
    (firstSpeed : 0 < u) (secondSpeed : 0 < v) (a x : ℝ) : HasDerivAt (figure_5_10 a h k u v)
      (x / √(h^2+x^2) / u - (a-x) / √(k^2+(a-x)^2) / v) x := by
  have position := hasDerivAt_id' x
  have incoming := (((position.pow 2).const_add (h^2)).sqrt
    (by change h^2+x^2 ≠ 0; positivity)).div_const u
  have outgoing := ((((position.const_sub a).pow 2).const_add (k^2)).sqrt
    (by change k^2+(a-x)^2 ≠ 0; positivity)).div_const v
  convert! incoming.add outgoing using 1
  norm_num
  field_simp
  ring

-- 259:16-42 example SnellStationarity | A least-time interface point equates the two signed sines divided by their propagation speeds.
theorem example_5_4_6 {h k u v : ℝ} (hh : 0 < h) (hk : 0 < k) (hu : 0 < u) (hv : 0 < v)
    (m : IsMinOn (figure_5_10 a h k u v) univ x) :
    x / √(h^2+x^2) / u = (a-x) / √(k^2+(a-x)^2) / v :=
  sub_eq_zero.mp ((m.isLocalMin univ_mem).hasDerivAt_eq_zero (travelTimeRate hh hk hu hv a x))

private lemma signedSineIncreasing {h : ℝ} (height : 0 < h) :
    StrictMono (fun x : ℝ => x / √(h^2+x^2)) := by
  apply strictMono_of_deriv_pos
  intro x
  have position := hasDerivAt_id' x
  have distance := ((position.pow 2).const_add (h^2)).sqrt (by change h^2+x^2 ≠ 0; positivity)
  simp only [Pi.pow_apply] at distance
  have distancePositive : 0 < √(h^2+x^2) := by positivity
  rw [(position.fun_div distance distancePositive.ne').deriv]
  apply div_pos _ (sq_pos_of_pos distancePositive)
  norm_num
  field_simp
  nlinarith [sq_sqrt (show 0 ≤ h^2+x^2 by positivity), sq_pos_of_pos height]

-- 259:36-42 claim SnellMinimum | The unique stationary point minimizes travel time, with the sine ratio defined off normal incidence.
theorem p259_l36 {h k u v : ℝ} (firstHeight : 0 < h) (secondHeight : 0 < k)
    (firstSpeed : 0 < u) (secondSpeed : 0 < v) (a : ℝ) :
    let time := figure_5_10 a h k u v
    ∃ x : ℝ, (∀ y, IsMinOn time univ y ↔ y = x) ∧
      (∀ y, deriv time y = 0 ↔ y = x) ∧
      (a ≠ 0 → (x / √(h^2+x^2)) / ((a-x) / √(k^2+(a-x)^2)) = u/v) := by
  intro time
  have rate (y : ℝ) : HasDerivAt time
      (y / √(h^2+y^2) / u - (a-y) / √(k^2+(a-y)^2) / v) y :=
    travelTimeRate firstHeight secondHeight firstSpeed secondSpeed a y
  have increasing : StrictMono (deriv time) := by
    intro x y order
    rw [(rate x).deriv, (rate y).deriv]
    exact sub_lt_sub (div_lt_div_of_pos_right (signedSineIncreasing firstHeight order) firstSpeed)
      (div_lt_div_of_pos_right (signedSineIncreasing secondHeight (sub_lt_sub_left order a)) secondSpeed)
  -- Outside this interval even the incoming leg costs more than the trip via zero.
  let bound := time 0 * u
  have lowerBound (y : ℝ) : |y| ≤ time y * u := by
    apply (div_le_iff₀ firstSpeed).mp
    have horizontal : |y| ≤ √(h^2+y^2) := by
      rw [← sqrt_sq_eq_abs]
      exact sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg h))
    exact le_add_of_le_of_nonneg (div_le_div_of_nonneg_right horizontal firstSpeed.le)
      (div_nonneg (sqrt_nonneg _) secondSpeed.le)
  have center : (0 : ℝ) ∈ Icc (-bound) bound := abs_le.mp (lowerBound 0)
  have continuousTime : Continuous time := continuous_iff_continuousAt.mpr fun y => (rate y).continuousAt
  obtain ⟨x, _, minimum⟩ := isCompact_Icc.exists_isMinOn ⟨0, center⟩ continuousTime.continuousOn
  have leastTime : IsMinOn time univ x := by
    refine isMinOn_iff.mpr fun y _ => ?_
    by_cases inside : y ∈ Icc (-bound) bound
    · exact isMinOn_iff.mp minimum y inside
    apply (isMinOn_iff.mp minimum 0 center).trans
    apply le_of_not_ge
    intro cheaper
    exact inside (abs_le.mp ((lowerBound y).trans (mul_le_mul_of_nonneg_right cheaper firstSpeed.le)))
  have stationary := (leastTime.isLocalMin univ_mem).deriv_eq_zero
  refine ⟨x, fun y => ⟨fun other => increasing.injective
    ((other.isLocalMin univ_mem).deriv_eq_zero.trans stationary.symm), ?_⟩,
    fun y => ⟨fun zero => increasing.injective (zero.trans stationary.symm), ?_⟩, ?_⟩
  · rintro rfl
    exact leastTime
  · rintro rfl
    exact stationary
  intro oblique
  have balance := example_5_4_6 firstHeight secondHeight firstSpeed secondSpeed leastTime
  have secondSine : (a-x) / √(k^2+(a-x)^2) ≠ 0 := by
    intro zero
    rw [zero, zero_div] at balance
    have firstDistance : 0 < √(h^2+x^2) := by positivity
    have secondDistance : 0 < √(k^2+(a-x)^2) := by positivity
    rw [div_eq_iff secondDistance.ne', zero_mul] at zero
    rw [div_eq_iff firstSpeed.ne', zero_mul, div_eq_iff firstDistance.ne', zero_mul] at balance
    exact oblique (by linarith)
  rw [div_eq_div_iff secondSine secondSpeed.ne', mul_comm u]
  exact (div_eq_div_iff firstSpeed.ne' secondSpeed.ne').mp balance

-- 259:43-61 example PositiveBernoulli | Tangent comparison is strict off one for positive exponents other than one.
theorem example_5_4_7 (hx : 0 < x) (hn : x ≠ 1) :
    (0 < p → p < 1 → x^p-p*x+p-1 < 0) ∧ (1 < p → 0 < x^p-p*x+p-1) := by
  have e : -1 ≤ x-1 := by linarith
  have k := sub_ne_zero.mpr hn
  constructor
  · intro l r
    have z := rpow_one_add_lt_one_add_mul_self e k l r
    rw [show 1+(x-1) = x by ring] at z; nlinarith
  intro l
  have z := one_add_mul_self_lt_rpow_one_add e k l
  rw [show 1+(x-1) = x by ring] at z; nlinarith

-- 259:43-61 claim NegativeBernoulli | Strict lower tangent inequality for negative exponent on positive inputs other than one.
theorem p259_l46 (hx : 0 < x) (hn : x ≠ 1) (hp : p < 0) : 0 < x^p-p*x+p-1 := by
  have k := mul_lt_mul_of_neg_left (log_lt_sub_one_of_pos hx hn) hp
  rw [rpow_def_of_pos hx]
  linarith [add_one_le_exp (log x * p)]
-- 260:7-35 claim WeightedYoung | (5.86) Positive conjugate weights.
theorem p260_l07 (ha : 0 < a) (hb : 0 < b) (h : p.HolderConjugate q) :
    a^(1/p)*b^(1/q) ≤ 1/p*a+1/q*b :=
  geom_mean_le_arith_mean2_weighted (by have := h.pos; positivity)
    (by have := h.symm.pos; positivity) ha.le hb.le (by simpa using h.one_div_add_one_div)

-- 260:7-35 claim YoungComparison | Substituting x = a/b and α = 1/p preserves strictness off the diagonal.
theorem p260_l08 (positiveA : 0 < a) (positiveB : 0 < b)
    (nonzero : p ≠ 0) (nonunit : p ≠ 1) (conjugate : 1/p + 1/q = 1) :
    (1 < p → a^(1/p)*b^(1/q) ≤ 1/p*a + 1/q*b) ∧
    (p < 1 → 1/p*a + 1/q*b ≤ a^(1/p)*b^(1/q)) ∧
    (a^(1/p)*b^(1/q) = 1/p*a + 1/q*b ↔ a = b) := by
  have combinePowers : b^(1/p)*b^(1/q) = b := by
    rw [← Real.rpow_add positiveB, conjugate, Real.rpow_one]
  by_cases equal : a = b
  · subst a
    rw [combinePowers, ← add_mul, conjugate, one_mul]
    simp
  have positiveRatio := div_pos positiveA positiveB
  have ratioNotOne : a/b ≠ 1 := mt (div_eq_one_iff_eq positiveB.ne').mp equal
  have rescale : (a/b)^(1/p) * b = a^(1/p)*b^(1/q) := by
    calc
      _ = (a/b)^(1/p) * (b^(1/p)*b^(1/q)) := by rw [combinePowers]
      _ = _ := by
        rw [Real.div_rpow positiveA.le positiveB.le, ← mul_assoc,
          div_mul_cancel₀ _ (Real.rpow_pos_of_pos positiveB _).ne']
  have comparison :
      ((a/b)^(1/p) - 1/p*(a/b) + 1/p - 1) * b =
        a^(1/p)*b^(1/q) - (1/p*a + 1/q*b) := by
    rw [sub_mul, add_mul, sub_mul, rescale, mul_assoc (1/p) (a/b),
      div_mul_cancel₀ _ positiveB.ne', show 1/q = 1 - 1/p by linarith only [conjugate]]
    ring
  have tangent := example_5_4_7 (p := 1/p) positiveRatio ratioNotOne
  rcases nonunit.lt_or_gt with belowOne | aboveOne
  · have positiveGap : 0 < (a/b)^(1/p) - 1/p*(a/b) + 1/p - 1 := by
      rcases nonzero.lt_or_gt with negative | positive
      · exact p259_l46 positiveRatio ratioNotOne (one_div_neg.mpr negative)
      · exact tangent.2 ((one_lt_div positive).mpr belowOne)
    have reverse := mul_pos positiveGap positiveB
    rw [comparison, sub_pos] at reverse
    exact ⟨fun above => (belowOne.not_ge above.le).elim, fun _ => reverse.le,
      iff_of_false reverse.ne' equal⟩
  · have positive := zero_lt_one.trans aboveOne
    have negativeGap := tangent.1 (one_div_pos.mpr positive) ((div_lt_one positive).mpr aboveOne)
    have forward := mul_neg_of_neg_of_pos negativeGap positiveB
    rw [comparison, sub_neg] at forward
    exact ⟨fun _ => forward.le, fun below => (aboveOne.not_ge below.le).elim,
      iff_of_false forward.ne equal⟩

-- 260:36-261:16 claim FiniteHolder | (5.88) Nonnegative vectors including zero norms.
theorem p260_l36 {n : ℕ} (X Y : Fin n → ℝ) (hx : ∀ i, 0 ≤ X i) (hy : ∀ i, 0 ≤ Y i)
    (h : p.HolderConjugate q) :
    ∑ i, X i*Y i ≤ (∑ i, X i^p)^(1/p)*(∑ i, Y i^q)^(1/q) :=
  inner_le_Lp_mul_Lq_of_nonneg Finset.univ h (fun i _ => hx i) (fun i _ => hy i)

-- §3.2 Definition 10 excludes a zero base for a negative exponent.
-- For 0 < p < 1 it is q, not p, that is negative.
def powerDomain (p x : ℝ) := 0 ≤ x ∧ (p < 0 → 0 < x)

def proportionalVectors {ι : Type*} (X Y : ι → ℝ) :=
  (∃ scale : ℝ, 0 ≤ scale ∧ ∀ i, X i = scale * Y i) ∨
  (∃ scale : ℝ, 0 ≤ scale ∧ ∀ i, Y i = scale * X i)

private theorem youngIncludingAxes (first : powerDomain p a) (second : powerDomain q b)
    (pNonzero : p ≠ 0) (qNonzero : q ≠ 0) (nonunit : p ≠ 1)
    (conjugate : 1/p + 1/q = 1) :
    (1 < p → a^(1/p)*b^(1/q) ≤ 1/p*a + 1/q*b) ∧
    (p < 1 → 1/p*a + 1/q*b ≤ a^(1/p)*b^(1/q)) ∧
    (a^(1/p)*b^(1/q) = 1/p*a + 1/q*b ↔ a = b) := by
  rcases first.1.eq_or_lt with zeroA | positiveA
  · subst a
    have positiveP := lt_of_le_of_ne (not_lt.mp fun negative => lt_irrefl _ (first.2 negative)) pNonzero.symm
    rw [zero_rpow (one_div_ne_zero pNonzero), zero_mul, mul_zero, zero_add]
    refine ⟨fun above => mul_nonneg (by linarith [(div_lt_one positiveP).mpr above]) second.1,
      fun below => mul_nonpos_of_nonpos_of_nonneg
        (by linarith [(one_lt_div positiveP).mpr below]) second.1, ?_⟩
    rw [eq_comm, mul_eq_zero, or_iff_right (one_div_ne_zero qNonzero), eq_comm]
  rcases second.1.eq_or_lt with zeroB | positiveB
  · subst b
    have positiveQ := lt_of_le_of_ne (not_lt.mp fun negative => lt_irrefl _ (second.2 negative)) qNonzero.symm
    rw [zero_rpow (one_div_ne_zero qNonzero), mul_zero, mul_zero, add_zero]
    refine ⟨fun above => (mul_pos (one_div_pos.mpr (zero_lt_one.trans above)) positiveA).le,
      ?_, ?_⟩
    · intro below
      have negativeP : p < 0 := by
        rcases pNonzero.lt_or_gt with negative | positive
        · exact negative
        linarith [(one_lt_div positive).mpr below, one_div_pos.mpr positiveQ]
      exact (mul_neg_of_neg_of_pos (one_div_neg.mpr negativeP) positiveA).le
    rw [eq_comm, mul_eq_zero, or_iff_right (one_div_ne_zero pNonzero)]
  exact p260_l08 positiveA positiveB pNonzero nonunit conjugate

section FinitePowers
variable {ι : Type*} [Fintype ι]

private theorem sumComparison {f g : ι → ℝ} (pointwise : ∀ i, f i ≤ g i) :
    (∑ i, f i) ≤ ∑ i, g i ∧ ((∑ i, f i) = ∑ i, g i ↔ ∀ i, f i = g i) := by
  refine ⟨Finset.sum_le_sum fun i _ => pointwise i, ?_, fun equal => Finset.sum_congr rfl
    fun i _ => equal i⟩
  intro equal i
  have zeroGap : ∑ i, (g i - f i) = 0 := by rw [Finset.sum_sub_distrib, equal, sub_self]
  exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sub_nonneg.mpr (pointwise j))).mp zeroGap i (Finset.mem_univ _))).symm

private theorem normalizedProportional (X Y : ι → ℝ)
    (sumX : 0 < ∑ i, X i) (sumY : 0 < ∑ i, Y i) :
    (∀ i, X i / (∑ j, X j) = Y i / (∑ j, Y j)) ↔ proportionalVectors X Y := by
  constructor
  · intro equal
    refine Or.inl ⟨(∑ j, X j) / (∑ j, Y j), (div_pos sumX sumY).le, fun i => ?_⟩
    rw [div_mul_eq_mul_div₀, eq_div_iff sumY.ne', mul_comm (∑ j, X j)]
    exact (div_eq_div_iff sumX.ne' sumY.ne').mp (equal i)
  rintro (⟨scale, _, scaled⟩ | ⟨scale, _, scaled⟩) i
  · rw [div_eq_div_iff sumX.ne' sumY.ne', scaled i, show ∑ j, X j = scale * ∑ j, Y j by
      simp only [scaled, Finset.mul_sum]]
    ring
  · rw [div_eq_div_iff sumX.ne' sumY.ne', scaled i, show ∑ j, Y j = scale * ∑ j, X j by
      simp only [scaled, Finset.mul_sum]]
    ring

-- 260:36-261:16 Normalize the two power vectors separately. Equality
-- forces equality in every Young comparison, not just in their sum.
theorem p260_l37 (X Y : ι → ℝ) (first : ∀ i, powerDomain p (X i))
    (second : ∀ i, powerDomain q (Y i)) (pNonzero : p ≠ 0) (qNonzero : q ≠ 0)
    (nonunit : p ≠ 1) (conjugate : 1/p + 1/q = 1) :
    let product := ∑ i, X i * Y i
    let bound := (∑ i, X i^p)^(1/p) * (∑ i, Y i^q)^(1/q)
    (1 < p → product ≤ bound) ∧ (p < 1 → bound ≤ product) ∧
      (product = bound ↔ proportionalVectors (fun i => X i^p) (fun i => Y i^q)) := by
  intro product bound
  let totalX := ∑ i, X i^p
  let totalY := ∑ i, Y i^q
  have firstPower (i : ι) := rpow_nonneg (first i).1 p
  have secondPower (i : ι) := rpow_nonneg (second i).1 q
  have nonnegativeX : 0 ≤ totalX := Finset.sum_nonneg fun i _ => firstPower i
  have nonnegativeY : 0 ≤ totalY := Finset.sum_nonneg fun i _ => secondPower i
  rcases nonnegativeX.eq_or_lt with zero | positiveX
  · have vanishes (i : ι) : X i = 0 :=
      (rpow_eq_zero (first i).1 pNonzero).mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => firstPower j)).mp zero.symm i (Finset.mem_univ _))
    have zeroProduct : product = 0 := by simp [product, vanishes]
    have zeroBound : bound = 0 := by
      change totalX^(1/p) * totalY^(1/q) = 0
      rw [← zero, zero_rpow (one_div_ne_zero pNonzero), zero_mul]
    rw [zeroProduct, zeroBound]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl, iff_of_true rfl
      (Or.inl ⟨0, le_rfl, fun i => by simp [vanishes, zero_rpow pNonzero]⟩)⟩
  rcases nonnegativeY.eq_or_lt with zero | positiveY
  · have vanishes (i : ι) : Y i = 0 :=
      (rpow_eq_zero (second i).1 qNonzero).mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => secondPower j)).mp zero.symm i (Finset.mem_univ _))
    have zeroProduct : product = 0 := by simp [product, vanishes]
    have zeroBound : bound = 0 := by
      change totalX^(1/p) * totalY^(1/q) = 0
      rw [← zero, zero_rpow (one_div_ne_zero qNonzero), mul_zero]
    rw [zeroProduct, zeroBound]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl, iff_of_true rfl
      (Or.inr ⟨0, le_rfl, fun i => by simp [vanishes, zero_rpow qNonzero]⟩)⟩
  have positiveBound : 0 < bound :=
    mul_pos (rpow_pos_of_pos positiveX _) (rpow_pos_of_pos positiveY _)
  let weightX := fun i => X i^p / totalX
  let weightY := fun i => Y i^q / totalY
  let contribution := fun i => X i * Y i / bound
  let average := fun i => 1/p * weightX i + 1/q * weightY i
  have comparison (i : ι) :
      (1 < p → contribution i ≤ average i) ∧ (p < 1 → average i ≤ contribution i) ∧
      (contribution i = average i ↔ weightX i = weightY i) := by
    have domainX : powerDomain p (weightX i) :=
      ⟨div_nonneg (firstPower i) positiveX.le, fun negative =>
        div_pos (rpow_pos_of_pos ((first i).2 negative) _) positiveX⟩
    have domainY : powerDomain q (weightY i) :=
      ⟨div_nonneg (secondPower i) positiveY.le, fun negative =>
        div_pos (rpow_pos_of_pos ((second i).2 negative) _) positiveY⟩
    have rescale : (weightX i)^(1/p) * (weightY i)^(1/q) = contribution i := by
      unfold weightX weightY
      rw [div_rpow (firstPower i) positiveX.le, div_rpow (secondPower i) positiveY.le,
        one_div, one_div, rpow_rpow_inv (first i).1 pNonzero, rpow_rpow_inv (second i).1 qNonzero,
        div_mul_div_comm]
      simp only [contribution, bound, totalX, totalY, one_div]
    rw [← rescale]
    exact youngIncludingAxes domainX domainY pNonzero qNonzero nonunit conjugate
  have contributionSum : (∑ i, contribution i) = product / bound := by
    simp only [contribution, product, Finset.sum_div]
  have averageSum : (∑ i, average i) = 1 := by
    have normalizedX : (∑ i, weightX i) = 1 := by
      unfold weightX; rw [← Finset.sum_div]; exact div_self positiveX.ne'
    have normalizedY : (∑ i, weightY i) = 1 := by
      unfold weightY; rw [← Finset.sum_div]; exact div_self positiveY.ne'
    unfold average
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, normalizedX, normalizedY,
      mul_one, mul_one, conjugate]
  have equalTerms : ((∑ i, contribution i) = ∑ i, average i) ↔
      ∀ i, contribution i = average i := by
    rcases nonunit.lt_or_gt with below | above
    · have reverse := (sumComparison fun i => (comparison i).2.1 below).2
      exact ⟨fun equal i => (reverse.mp equal.symm i).symm,
        fun terms => (reverse.mpr fun i => (terms i).symm).symm⟩
    exact (sumComparison fun i => (comparison i).1 above).2
  refine ⟨fun above => ?_, fun below => ?_, ?_⟩
  · have forward := (sumComparison fun i => (comparison i).1 above).1
    rwa [contributionSum, averageSum, div_le_one positiveBound] at forward
  · have reverse := (sumComparison fun i => (comparison i).2.1 below).1
    rwa [averageSum, contributionSum, one_le_div positiveBound] at reverse
  rw [contributionSum, averageSum, div_eq_one_iff_eq positiveBound.ne'] at equalTerms
  rw [equalTerms, ← normalizedProportional _ _ positiveX positiveY]
  exact forall_congr' fun i => (comparison i).2.2

end FinitePowers

-- 261:17-119 claim FiniteMinkowski | (5.90) Includes the n=3,p=2 triangle inequality for nonnegative coordinates.
theorem p261_l17 {n : ℕ} (X Y : Fin n → ℝ) (hx : ∀ i, 0 ≤ X i) (hy : ∀ i, 0 ≤ Y i)
    (h : 1 < p) : (∑ i, (X i+Y i)^p)^(1/p) ≤ (∑ i, X i^p)^(1/p)+(∑ i, Y i^p)^(1/p) :=
  Lp_add_le_of_nonneg Finset.univ h.le (fun i _ => hx i) (fun i _ => hy i)

section Minkowski
variable {ι : Type*} [Fintype ι]

def powerLength (p : ℝ) (X : ι → ℝ) := (∑ i, X i^p)^(1/p)

private theorem powerLengthScale {X : ι → ℝ} (nonnegative : ∀ i, 0 ≤ X i)
    (pNonzero : p ≠ 0) {scale : ℝ} (positiveScale : 0 ≤ scale) :
    powerLength p (fun i => scale * X i) = scale * powerLength p X := by
  unfold powerLength
  simp_rw [fun i => mul_rpow (z := p) positiveScale (nonnegative i)]
  rw [← Finset.mul_sum, mul_rpow (rpow_nonneg positiveScale p)
    (Finset.sum_nonneg fun i _ => rpow_nonneg (nonnegative i) p), one_div,
    rpow_rpow_inv positiveScale pNonzero]

private theorem lengthAddOfScale {X Y : ι → ℝ} (nonnegative : ∀ i, 0 ≤ Y i)
    (pNonzero : p ≠ 0) {scale : ℝ} (positiveScale : 0 ≤ scale) (scaled : ∀ i, X i = scale * Y i) :
    powerLength p (X + Y) = powerLength p X + powerLength p Y := by
  have addScale : X + Y = fun i => (scale + 1) * Y i := by
    funext i; rw [Pi.add_apply, scaled, add_mul, one_mul]
  rw [addScale, powerLengthScale nonnegative pNonzero (add_nonneg positiveScale zero_le_one),
    show X = fun i => scale * Y i from funext scaled,
    powerLengthScale nonnegative pNonzero positiveScale, add_mul, one_mul]

-- The common zeros contribute nothing. Remove them before taking the
-- (p−1)-st power, which may have a negative exponent.
private theorem supportSum (Z f : ι → ℝ) (vanishes : ∀ i, ¬ 0 < Z i → f i = 0) :
    (∑ i : {i // 0 < Z i}, f i) = ∑ i, f i := by
  have omitted : (∑ i : {i // ¬ 0 < Z i}, f i) = 0 :=
    Finset.sum_eq_zero fun i _ => vanishes i i.property
  simpa only [omitted, add_zero] using Fintype.sum_subtype_add_sum_subtype (fun i => 0 < Z i) f

private theorem holderAgainstSum (X Z : ι → ℝ) (domain : ∀ i, powerDomain p (X i))
    (dominated : ∀ i, X i ≤ Z i) (pNonzero : p ≠ 0) (nonunit : p ≠ 1)
    (qNonzero : q ≠ 0) (conjugate : 1/p + 1/q = 1) (exponents : (p - 1) * q = p) :
    let contribution := ∑ i, X i * Z i^(p-1)
    let bound := powerLength p X * (∑ i, Z i^p)^(1/q)
    (1 < p → contribution ≤ bound) ∧ (p < 1 → bound ≤ contribution) ∧
      (contribution = bound → proportionalVectors X Z) := by
  intro contribution bound
  have commonZero (i : ι) (outside : ¬ 0 < Z i) : X i = 0 ∧ Z i = 0 := by
    have lower := (domain i).1
    have upper := not_lt.mp outside
    constructor <;> linarith [dominated i]
  let active := {i // 0 < Z i}
  let weight := fun i : active => Z i^(p-1)
  have power (i : active) : weight i ^ q = Z i^p := by
    unfold weight; rw [← rpow_mul i.property.le, exponents]
  have comparison := p260_l37 (fun i : active => X i) weight (fun i => domain i)
    (fun i => ⟨rpow_nonneg i.property.le _, fun _ => rpow_pos_of_pos i.property _⟩)
    pNonzero qNonzero nonunit conjugate
  have dot : (∑ i : active, X i * weight i) = contribution :=
    supportSum Z (fun i => X i * Z i^(p-1)) fun i outside => by
      rw [(commonZero i outside).1, zero_mul]
  have firstSum : (∑ i : active, X i^p) = ∑ i, X i^p :=
    supportSum Z (fun i => X i^p) fun i outside => by
      rw [(commonZero i outside).1, zero_rpow pNonzero]
  have secondSum : (∑ i : active, weight i^q) = ∑ i, Z i^p := by
    simp_rw [power]
    exact supportSum Z (fun i => Z i^p) fun i outside => by
      rw [(commonZero i outside).2, zero_rpow pNonzero]
  dsimp only at comparison
  rw [dot, firstSum, secondSum] at comparison
  refine ⟨comparison.1, comparison.2.1, ?_⟩
  intro equal
  have proportional := comparison.2.2.mp equal
  simp only [proportionalVectors, power] at proportional
  rcases proportional with ⟨scale, sign, scaled⟩ | ⟨scale, sign, scaled⟩
  · left
    refine ⟨scale^(p⁻¹), rpow_nonneg sign _, ?_⟩
    intro i
    by_cases present : 0 < Z i
    · have root := congrArg (fun t : ℝ => t^(p⁻¹)) (scaled ⟨i, present⟩)
      simpa only [mul_rpow sign (rpow_nonneg present.le p), rpow_rpow_inv (domain i).1 pNonzero,
        rpow_rpow_inv present.le pNonzero] using root
    rw [(commonZero i present).1, (commonZero i present).2, mul_zero]
  right
  refine ⟨scale^(p⁻¹), rpow_nonneg sign _, ?_⟩
  intro i
  by_cases present : 0 < Z i
  · have root := congrArg (fun t : ℝ => t^(p⁻¹)) (scaled ⟨i, present⟩)
    simpa only [mul_rpow sign (rpow_nonneg (domain i).1 p), rpow_rpow_inv present.le pNonzero,
      rpow_rpow_inv (domain i).1 pNonzero] using root
  rw [(commonZero i present).1, (commonZero i present).2, mul_zero]

-- 261:17-119 Apply Hölder twice against the same weight. Equality
-- leaves no slack in either comparison, so X is collinear with X+Y.
theorem p261_l18 (X Y : ι → ℝ) (first : ∀ i, powerDomain p (X i))
    (second : ∀ i, powerDomain p (Y i)) (pNonzero : p ≠ 0) (nonunit : p ≠ 1) :
    (1 < p → powerLength p (X + Y) ≤ powerLength p X + powerLength p Y) ∧
    (p < 1 → powerLength p X + powerLength p Y ≤ powerLength p (X + Y)) ∧
    (powerLength p (X + Y) = powerLength p X + powerLength p Y ↔ proportionalVectors X Y) := by
  have sufficient : proportionalVectors X Y →
      powerLength p (X + Y) = powerLength p X + powerLength p Y := by
    rintro (⟨scale, sign, scaled⟩ | ⟨scale, sign, scaled⟩)
    · exact lengthAddOfScale (fun i => (second i).1) pNonzero sign scaled
    rw [add_comm X Y, add_comm (powerLength p X)]
    exact lengthAddOfScale (fun i => (first i).1) pNonzero sign scaled
  by_cases zeroX : ∀ i, X i = 0
  · have proportional : proportionalVectors X Y :=
      Or.inl ⟨0, le_rfl, fun i => by rw [zeroX, zero_mul]⟩
    have equal := sufficient proportional
    exact ⟨fun _ => equal.le, fun _ => equal.ge, iff_of_true equal proportional⟩
  obtain ⟨j, nonzero⟩ := not_forall.mp zeroX
  have positiveX := lt_of_le_of_ne (first j).1 (Ne.symm nonzero)
  let Z := X + Y
  have firstBound (i : ι) : X i ≤ Z i := le_add_of_nonneg_right (second i).1
  have secondBound (i : ι) : Y i ≤ Z i := le_add_of_nonneg_left (first i).1
  have nonnegative (i : ι) := (first i).1.trans (firstBound i)
  have positiveZ := positiveX.trans_le (firstBound j)
  let q := p / (p - 1)
  have difference := sub_ne_zero.mpr nonunit
  have qNonzero : q ≠ 0 := div_ne_zero pNonzero difference
  have conjugate : 1/p + 1/q = 1 := by unfold q; field_simp <;> ring
  have exponents : (p - 1) * q = p := by unfold q; field_simp
  let total := ∑ i, Z i^p
  have totalPositive : 0 < total := Finset.sum_pos' (fun i _ => rpow_nonneg (nonnegative i) p)
    ⟨j, Finset.mem_univ _, rpow_pos_of_pos positiveZ _⟩
  let common := total^(1/q)
  have commonPositive : 0 < common := rpow_pos_of_pos totalPositive _
  let contribution := fun W : ι → ℝ => ∑ i, W i * Z i^(p-1)
  have split : contribution X + contribution Y = powerLength p Z * common := by
    have rescale : powerLength p Z * common = total := by
      change total^(1/p) * total^(1/q) = total
      rw [← rpow_add totalPositive, conjugate, rpow_one]
    rw [rescale]
    unfold contribution total
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← add_mul, show X i + Y i = Z i from rfl]
    by_cases zero : Z i = 0
    · rw [zero, zero_mul, zero_rpow pNonzero]
    rw [rpow_sub_one zero]; field_simp
  have left := holderAgainstSum X Z first firstBound pNonzero nonunit qNonzero conjugate exponents
  have right := holderAgainstSum Y Z second secondBound pNonzero nonunit qNonzero conjugate exponents
  change (1 < p → contribution X ≤ powerLength p X * common) ∧
    (p < 1 → powerLength p X * common ≤ contribution X) ∧
    (contribution X = powerLength p X * common → proportionalVectors X Z) at left
  change (1 < p → contribution Y ≤ powerLength p Y * common) ∧
    (p < 1 → powerLength p Y * common ≤ contribution Y) ∧
    (contribution Y = powerLength p Y * common → proportionalVectors Y Z) at right
  refine ⟨fun above => ?_, fun below => ?_, ?_, sufficient⟩
  · apply le_of_mul_le_mul_right _ commonPositive
    rw [add_mul]; exact split.ge.trans (add_le_add (left.1 above) (right.1 above))
  · apply le_of_mul_le_mul_right _ commonPositive
    rw [add_mul]; exact (add_le_add (left.2.1 below) (right.2.1 below)).trans split.le
  intro equal
  change powerLength p Z = _ at equal
  rw [equal, add_mul] at split
  have tight : contribution X = powerLength p X * common := by
    rcases nonunit.lt_or_gt with below | above
    · linarith only [split, left.2.1 below, right.2.1 below]
    linarith only [split, left.1 above, right.1 above]
  have multiple : ∃ scale : ℝ, ∀ i, Z i = scale * X i := by
    rcases left.2.2 tight with ⟨scale, _, scaled⟩ | ⟨scale, _, scaled⟩
    · have notZero : scale ≠ 0 := by
        intro zero
        exact nonzero (by rw [scaled, zero, zero_mul])
      refine ⟨scale⁻¹, fun i => ?_⟩
      rw [scaled, inv_mul_cancel_left₀ notZero]
    exact ⟨scale, scaled⟩
  obtain ⟨scale, scaled⟩ := multiple
  have relation (i : ι) : Y i = (scale - 1) * X i := by
    have value : X i + Y i = scale * X i := scaled i
    linarith
  have sign : 0 ≤ scale - 1 := nonneg_of_mul_nonneg_left
    (by rw [← relation]; exact (second j).1) positiveX
  exact Or.inr ⟨scale - 1, sign, relation⟩

end Minkowski

-- 262:5-11 example SineExtrema | At cosine zeros the value must be ±1, giving the corresponding global extremum.
theorem example_5_4_8 (h : cos x = 0) :
    (sin x = 1 ∧ IsLocalMax sin x) ∨ (sin x = -1 ∧ IsLocalMin sin x) := by
  have e := sin_sq_add_cos_sq x
  rw [h] at e
  rcases mul_eq_zero.mp (show (sin x-1)*(sin x- -1) = 0 by nlinarith) with k|k <;>
    replace k := sub_eq_zero.mp k
  · exact .inl ⟨k,.of_forall fun t => k.symm ▸ sin_le_one t⟩
  exact .inr ⟨k,.of_forall fun t => k.symm ▸ neg_one_le_sin t⟩

abbrev DerivativeSignChart := @proposition_5_4_1
abbrev CubicChart := @example_5_4_1
abbrev CriticalPoint := @proposition_5_4_2
abbrev CubicStationary := @example_5_4_2
abbrev MissingBendValue := @example_5_4_3_obstruction
abbrev IncreasingCorner := @example_5_4_3_corrected
abbrev SquareEndpoint := @example_5_4_4
abbrev FirstSignTest := @proposition_5_4_3
abbrev OscillatingMinimum := @example_5_4_5
abbrev OscillatingDerivativeSigns := @p257_l36
abbrev FirstNonzeroDerivativeTest := @proposition_5_4_4
abbrev OpticalTravelTime := @figure_5_10
abbrev SnellStationarity := @example_5_4_6
abbrev SnellMinimum := @p259_l36
abbrev PositiveBernoulli := @example_5_4_7
abbrev NegativeBernoulli := @p259_l46
abbrev WeightedYoung := @p260_l07
abbrev YoungComparison := @p260_l08
abbrev FiniteHolder := @p260_l36
abbrev HolderComparison := @p260_l37
abbrev FiniteMinkowski := @p261_l17
abbrev MinkowskiComparison := @p261_l18
abbrev SineExtrema := @example_5_4_8

end
end Zorich.MathematicalAnalysis1.Chapter05
