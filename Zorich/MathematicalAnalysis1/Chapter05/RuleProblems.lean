import Zorich.MathematicalAnalysis1.Chapter05.Higher
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Filter Topology Set Real
open scoped ContDiff

-- 231:71-73 open exercise exercise_5_2_1 | Exact degree is impossible when the prescribed top derivative is zero. Use degree at most n.
-- 231:71-73 counterexample VanishingTopJet | For n=1 an affine polynomial of exact degree one cannot have derivative zero.
theorem exercise_5_2_1_obstruction (a b : ℝ) (h : a ≠ 0) :
    ¬ HasDerivAt (fun x => a*x+b) 0 0 := by
  intro e
  exact h (by simpa using ((((hasDerivAt_id' (0:ℝ)).const_mul a).add_const b).unique e))

-- 231:71-73 correction PrescribedJet | Shift the polynomial with coefficients αᵢ/i! by x₀.
theorem exercise_5_2_1_corrected (a : ℝ) (n : ℕ) (α : ℕ → ℝ) (k : ℕ) (h : k ≤ n) :
    iteratedDeriv k (fun x => ∑ i ∈ Finset.range (n+1), α i/i.factorial*(x-a)^i) a = α k := by
  let P := fun z : ℝ => ∑ i ∈ Finset.range (n+1), α i/i.factorial*z^i
  change iteratedDeriv k (fun x => P (x-a)) a = _
  simp only [iteratedDeriv_comp_sub_const,sub_self]
  simp [P,example_5_2_25,h]
  field_simp

def flat (x : ℝ) := expNegInvGlue (x^2)

-- 231:74-81 exercise FlatDerivative | Square the input to the smooth one-sided exponential; derivative zero at zero.
theorem exercise_5_2_2_a (x : ℝ) :
    flat x = (if x = 0 then 0 else exp (-1/x^2)) ∧
    HasDerivAt flat (2*x*(x^2)⁻¹^2*flat x) x := by
  have d := (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (x^2)).comp x
    ((hasDerivAt_id' x).pow 2)
  constructor
  · by_cases hx : x = 0
    · simp [flat,hx]
    simp [flat,expNegInvGlue,hx,not_le.mpr (sq_pos_of_ne_zero hx),div_eq_mul_inv]
  change HasDerivAt (fun x => expNegInvGlue (x^2)) _ x
  simpa [flat,Function.comp_def,mul_assoc,mul_comm,mul_left_comm] using d

-- 231:82-88 exercise RippleDerivative | The derivative exists everywhere, with a distinct center value.
theorem exercise_5_2_2_b (x : ℝ) : HasDerivAt ripple
    (if x = 0 then 0 else 2*x*sin x⁻¹-cos x⁻¹) x := by
  split
  · subst x; exact example_5_1_7.1
  next h =>
    convert! ((hasDerivAt_id' x).pow 2).mul (hasDerivAt_inv h).sin using 1
    norm_num <;> field_simp <;> ring

-- 231:89-90 exercise SmoothFlat | Global smoothness of the squared-input function.
theorem exercise_5_2_2_c_smooth : ContDiff ℝ ∞ flat := by unfold flat; fun_prop

-- 231:91-92 exercise RippleDiscontinuity | The reciprocal even multiples of π approach zero with derivative −1.
theorem exercise_5_2_2_d : Differentiable ℝ ripple ∧ ¬ Continuous (deriv ripple) := by
  refine ⟨fun x => (exercise_5_2_2_b x).differentiableAt,fun c => ?_⟩
  have e := c.continuousAt (x := 0)
  rw [ContinuousAt,example_5_1_7.1.deriv] at e
  obtain ⟨δ,d,p⟩ := Metric.tendsto_nhds_nhds.mp e (1/2) (by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_gt (δ⁻¹/(2*π))
  have k := (div_lt_iff₀ (show 0 < 2*π by positivity)).mp hn
  have l := lt_trans (inv_pos.mpr d) k
  have q := p (show dist ((n:ℝ)*(2*π))⁻¹ 0 < δ by
    rw [Real.dist_eq,sub_zero,abs_of_pos (inv_pos.mpr l)]; exact (inv_lt_comm₀ l d).mpr k)
  have s : sin (n*(2*π)) = 0 := by simpa using sin_add_nat_mul_two_pi 0 n
  have hn0 : n ≠ 0 := by rintro rfl; norm_num at l
  norm_num [hn0,Real.dist_eq,(exercise_5_2_2_b _).deriv,l.ne',s,cos_nat_mul_two_pi] at q

private theorem flatRightSmooth :
    ContDiff ℝ ∞ (fun x : ℝ => if x ≤ 0 then 0 else flat x) := by
    rw [contDiff_iff_contDiffAt]
    intro a
    by_cases h : 0 < a
    · apply exercise_5_2_2_c_smooth.contDiffAt.congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds h] with x hx using if_neg (not_le.mpr hx)
    have ha : a < 1 := by linarith
    have p : ContDiffAt ℝ ∞ (fun x : ℝ => expNegInvGlue x * expNegInvGlue (x^2/(1-x))) a := by
      have hn : 1-a ≠ 0 := by linarith
      fun_prop
    apply p.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ha] with x (hx : x < 1)
    by_cases k : x ≤ 0
    · simp [k,expNegInvGlue.zero_of_nonpos k]
    have l := lt_of_not_ge k
    have r : 0 < 1-x := by linarith
    simp only [flat,expNegInvGlue,if_neg k,if_neg (not_le.mpr (sq_pos_of_ne_zero l.ne')),
      if_neg (not_le.mpr (div_pos (sq_pos_of_ne_zero l.ne') r)),← exp_add]
    congr 1; field_simp; ring

-- 231:89-90 exercise FlatJet | Compare the smooth right truncation with zero on the open left ray and with flat on the open right ray. Pass both jet equalities to the join.
theorem exercise_5_2_2_c (n : ℕ) : iteratedDeriv n flat 0 = 0 := by
  let g := fun x : ℝ => if x ≤ 0 then 0 else flat x
  have h : Continuous (iteratedDeriv n g) := flatRightSmooth.continuous_iteratedDeriv n (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
  have p : EqOn g (fun _ => 0) (Iio 0) := fun x hx => if_pos (le_of_lt hx)
  have q : EqOn flat g (Ioi 0) := fun x hx => (if_neg (not_le.mpr hx)).symm
  have a : iteratedDeriv n g 0 = 0 := by
    apply tendsto_nhds_unique (h.continuousWithinAt (x := 0) (s := Iio 0)).tendsto
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [p.iteratedDeriv_of_isOpen isOpen_Iio n hx, iteratedDeriv_fun_const_zero]
  refine Eq.trans ?_ a
  have c := exercise_5_2_2_c_smooth.continuous_iteratedDeriv n (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
  apply tendsto_nhds_unique (c.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply (h.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx using (q.iteratedDeriv_of_isOpen isOpen_Ioi n hx).symm

-- 231:93-104 exercise SmoothWindow | Two one-sided flat factors, vanishing also at the two endpoints.
theorem exercise_5_2_2_e : ContDiff ℝ ∞ (fun x : ℝ => if -1 < x ∧ x < 1 then
    exp (-(1/(1+x)^2)-1/(1-x)^2) else 0) := by
  have side := flatRightSmooth
  have eq : (fun x : ℝ => if -1 < x ∧ x < 1 then exp (-(1/(1+x)^2)-1/(1-x)^2) else 0) =
      fun x => (if 1+x ≤ 0 then 0 else flat (1+x)) * (if 1-x ≤ 0 then 0 else flat (1-x)) := by
    ext x
    rw [(exercise_5_2_2_a _).1,(exercise_5_2_2_a _).1]
    split_ifs <;> first | linarith | simp_all [sub_eq_add_neg,exp_add,div_eq_mul_inv] <;> grind
  rw [eq]
  exact (side.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => 1+x))).mul
    (side.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => 1-x)))

-- 232:4-22 open exercise exercise_5_2_3 | Need induction for the reciprocal-variable identity at order n: the top derivative of x^(n−1)f(1/x) has factor (−1)^n/x^(n+1). The domain excludes zero.

variable {f : ℝ → ℝ}

-- 232:23-24 exercise EvenRate | Even functions have odd derivatives.
theorem exercise_5_2_4_a (h : Differentiable ℝ f) (e : ∀ x, f (-x) = f x) (x : ℝ) :
    deriv f (-x) = -deriv f x := by
  have k := (h (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
  simp only [Function.comp_def,e,mul_neg_one] at k
  linarith [k.unique (h x).hasDerivAt]

-- 232:25-25 exercise OddRate | Odd functions have even derivatives.
theorem exercise_5_2_4_b (h : Differentiable ℝ f) (e : ∀ x, f (-x) = -f x) (x : ℝ) :
    deriv f (-x) = deriv f x := by
  have k := (h (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
  simp only [Function.comp_def,e,mul_neg_one] at k
  linarith [k.unique (h x).hasDerivAt.neg]

-- 232:26-26 exercise OddRateCriterion | The reflection difference is constant and vanishes at zero.
theorem exercise_5_2_4_c (h : Differentiable ℝ f) :
    (∀ x, deriv f (-x) = -deriv f x) ↔ (∀ x, f (-x) = f x) := by
  refine ⟨fun e x => ?_,exercise_5_2_4_a h⟩
  have p (z : ℝ) : HasDerivAt (fun z => f (-z)-f z) 0 z := by
    simpa [e,Function.comp_def,Pi.sub_def] using
      ((h (-z)).hasDerivAt.comp z (hasDerivAt_neg z)).sub (h z).hasDerivAt
  apply sub_eq_zero.mp
  simpa using is_const_of_deriv_eq_zero (fun z => (p z).differentiableAt) (fun z => (p z).deriv) x 0

-- 232:27-30 exercise ContinuousFactor | Factor the increment by a function continuous at the center, and recover the coefficient.
theorem exercise_5_2_5_a (a : ℝ) : DifferentiableAt ℝ f a ↔
    ∃ φ : ℝ → ℝ, ContinuousAt φ a ∧ ∀ x, f x-f a = φ x*(x-a) := by
  constructor
  · intro h
    exact ⟨dslope f a,continuousAt_dslope_same.mpr h,fun x => by
      simpa [mul_comm] using (sub_smul_dslope f a x).symm⟩
  rintro ⟨φ,h,e⟩
  suffices HasDerivAt f (φ a) a from this.differentiableAt
  rw [hasDerivAt_iff_tendsto_slope]
  apply (h.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [slope_def_field,e,mul_div_cancel_right₀ _ (sub_ne_zero.mpr hx)]

-- 232:31-32 open exercise exercise_5_2_5_b | For a C^(n−1) factor expand the first n−1 derivatives of (x−a)φ and establish the last point derivative without a neighborhood nth derivative of φ.

-- 232:33-34 exercise DiscontinuousInverseAtImage | Map the negative ray identically and a separated positive ray onto the missing positive image.
theorem exercise_5_2_6 :
    let X := Iic (0:ℝ) ∪ Ioi 1
    let f := fun x : ℝ => if x ≤ 0 then x else x-1
    let g := fun y : ℝ => if y ≤ 0 then y else y+1
    InvOn g f X univ ∧ MapsTo g univ X ∧ HasDerivWithinAt f 1 X 0 ∧
      ¬ ContinuousAt g 0 ∧ ¬ DifferentiableAt ℝ g 0 := by
  intro X f g
  have ng : ¬ ContinuousAt g 0 := by
    intro h
    have e := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have k : Tendsto g (𝓝[>] 0) (𝓝 1) := by
      apply (show Tendsto (fun x : ℝ => x+1) (𝓝[>] 0) (𝓝 1) by
        simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).mono_left nhdsWithin_le_nhds).add_const (1:ℝ)).congr'
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x) using (if_neg hx.not_ge).symm
    simpa [g] using tendsto_nhds_unique e k
  refine ⟨⟨?_,?_⟩,?_,?_,ng,fun h => ng h.continuousAt⟩
  · intro x hx; simp [X] at hx; unfold g f; split_ifs <;> grind
  · intro y _; unfold f g; split_ifs <;> grind
  · intro y _; simp [X,g]; split_ifs <;> grind
  apply (hasDerivWithinAt_id _ _).congr_of_eventuallyEq_of_mem _ (by simp [X])
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))]
    with x hx hy
  simp [X] at hx; simp [f,show x ≤ 0 by grind]

-- 232:35-55 exercise GravitationalWork | Pairwise cancellation in the differentiated energy, using radial products with the separation vector.
theorem exercise_5_2_7_a (G m M r p q dr : ℝ) (hr : 0 < r) (h : r*dr = p-q) :
    -G*m*M*p/r^3 + G*m*M*q/r^3 + G*m*M*dr/r^2 = 0 := by
  field_simp; linear_combination G*m*M*h

-- 232:35-55 open exercise exercise_5_2_7_a_motion | Need the differentiable vector trajectories, derivative of separation and integration of pairwise work cancellation on a collision-free time interval.
-- 232:56-56 exercise EnergyComponents | The kinetic part is nonnegative and the attractive gravitational potential is negative.
theorem exercise_5_2_7_b (G m M r v w : ℝ) (h : 0 < G) (k : 0 < m) (l : 0 < M)
    (p : 0 < r) : 0 ≤ (m*v^2+M*w^2)/2 ∧ -G*m*M/r < 0 := by
  exact ⟨by positivity, div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos h) k) l) p⟩

-- 232:57-57 open exercise exercise_5_2_7_c | For n bodies sum over unordered pairs without self-interactions and connect the sum of pairwise work to the derivative of total kinetic energy.

abbrev VanishingTopJet := @exercise_5_2_1_obstruction
abbrev PrescribedJet := @exercise_5_2_1_corrected
abbrev FlatDerivative := @exercise_5_2_2_a
abbrev RippleDerivative := @exercise_5_2_2_b
abbrev SmoothFlat := @exercise_5_2_2_c_smooth
abbrev FlatJet := @exercise_5_2_2_c
abbrev RippleDiscontinuity := @exercise_5_2_2_d
abbrev SmoothWindow := @exercise_5_2_2_e
abbrev EvenRate := @exercise_5_2_4_a
abbrev OddRate := @exercise_5_2_4_b
abbrev OddRateCriterion := @exercise_5_2_4_c
abbrev ContinuousFactor := @exercise_5_2_5_a
abbrev DiscontinuousInverseAtImage := @exercise_5_2_6
abbrev GravitationalWork := @exercise_5_2_7_a
abbrev EnergyComponents := @exercise_5_2_7_b

end
end Zorich.MathematicalAnalysis1.Chapter05
