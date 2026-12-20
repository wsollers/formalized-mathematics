import Trench.IntroductionToRealAnalysis.Chapter02.Applications
import Mathlib.Analysis.Calculus.Deriv.Abs

/-! §2.3. A rotation system, normalized multiple angles and a weighted secant. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02
noncomputable section
open Real Filter Topology Set
open scoped NNReal
variable {f g : ℝ → ℝ} {a b : ℝ}

-- @94:43-44 SolveCircularAdditionSystem
theorem exercise_2_3_7_b (u : HasDerivAt f a 0) (v : HasDerivAt g b 0)
    (w : ∀ x y, f (x+y) = f x*f y-g x*g y) (z : ∀ x y, g (x+y) = g x*f y+f x*g y)
    (p : a^2+b^2 ≠ 0) (x : ℝ) : f x = exp (a*x)*cos (b*x) ∧ g x = exp (a*x)*sin (b*x) := by
  have d := exercise_2_3_7_a u v w z
  have e := u.unique (d 0).1
  have h := v.unique (d 0).2
  have i : f 0 = 1 := by
    apply mul_left_cancel₀ p
    linear_combination -a*e - b*h
  have j : g 0 = 0 := by
    apply mul_left_cancel₀ p
    linear_combination b*e - a*h
  let A := fun t => exp (-(a*t))*(f t*cos (b*t)+g t*sin (b*t))
  let B := fun t => exp (-(a*t))*(g t*cos (b*t)-f t*sin (b*t))
  have derivs (t : ℝ) : HasDerivAt A 0 t ∧ HasDerivAt B 0 t := by
    obtain ⟨r,s⟩ := d t
    have m := ((hasDerivAt_id' t).const_mul a).neg.exp
    have k := (hasDerivAt_id' t).const_mul b
    exact ⟨(m.fun_mul ((r.fun_mul k.cos).add (s.fun_mul k.sin))).congr_deriv (by simp only [Pi.neg_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply]; ring),
      (m.fun_mul ((s.fun_mul k.cos).sub (r.fun_mul k.sin))).congr_deriv (by simp only [Pi.neg_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply]; ring)⟩
  have m := theorem_2_3_12 (f := A) ordConnected_univ
    (fun t _ => (derivs t).1.hasDerivWithinAt) (mem_univ x) (mem_univ 0)
  have k := theorem_2_3_12 (f := B) ordConnected_univ
    (fun t _ => (derivs t).2.hasDerivWithinAt) (mem_univ x) (mem_univ 0)
  simp [A,B,i,j,exp_neg,inv_mul_eq_div,div_eq_iff (exp_pos _).ne'] at m k
  have r : f x*cos (b*x)+g x*sin (b*x) = exp (a*x) := by simpa using m
  have s : g x*cos (b*x)-f x*sin (b*x) = 0 := by simpa [div_eq_zero_iff,(exp_pos _).ne'] using k
  have t := sin_sq_add_cos_sq (b*x)
  constructor
  · linear_combination cos (b*x)*r - sin (b*x)*s - f x*t
  · linear_combination sin (b*x)*r + cos (b*x)*s - g x*t

def multiSinc (n : ℕ) (x : ℝ) :=
  if sin x = 0 then cos (n*x)/cos x else sin (n*x)/(n*sin x)

private theorem atMultiple (n : ℕ) {x : ℝ} (z : sin x = 0) : |multiSinc n x| = 1 := by
  have w : sin (n*x) = 0 := by
    obtain ⟨k,rfl⟩ := sin_eq_zero_iff.mp z
    simpa [mul_assoc] using sin_int_mul_pi (n*k)
  rw [multiSinc,if_pos z,abs_div]
  rcases sin_eq_zero_iff_cos_eq.mp z with p|p <;>
    rcases sin_eq_zero_iff_cos_eq.mp w with q|q <;> norm_num [p,q]

-- @96:9-10 SimultaneousFillingOfCircularQuotient
theorem p096_l09 (n : ℕ) (p : 0 < n) : Continuous (multiSinc n) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have pn : (n:ℝ) ≠ 0 := by positivity
  by_cases z : sin x = 0
  · obtain ⟨k,rfl⟩ := sin_eq_zero_iff.mp z
    let a := (k:ℝ)*π
    have t : cos a ≠ 0 := by
      intro h
      have q := sin_sq_add_cos_sq a
      rw [show sin a = 0 from z,h] at q
      norm_num at q
    have m := (exercise_2_3_8_a le_rfl
      (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_sin a))
      (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_sin a)) z z t).2
    have w := continuousAt_iff_punctured_nhds.mp (exercise_2_3_20_a n p k)
    have value : multiSinc n a = cos (n*a)/cos a := if_pos z
    rw [continuousAt_iff_punctured_nhds,value]
    simp only [if_pos rfl] at w
    refine w.congr' ?_
    filter_upwards [self_mem_nhdsWithin,m] with y (hy : y ≠ a) h
    simp only [multiSinc,if_neg h,if_neg (show y ≠ k*π from hy)]
  · have s : ContinuousAt (fun y : ℝ => sin (n*y)/(n*sin y)) x :=
      by fun_prop (disch := exact mul_ne_zero pn z)
    exact s.congr_of_eventuallyEq
      ((continuous_sin.continuousAt.eventually (isOpen_ne.mem_nhds z)).mono fun _ h => if_neg h)

-- @96:14-15 MultipleAngleEnergyIdentity
theorem p096_l14 (n : ℕ) (p : 0 < n) {x : ℝ} (z : sin x ≠ 0) :
    (multiSinc n x*(n*sin x))^2 +
      (multiSinc n x*cos x + deriv (multiSinc n) x*sin x)^2 = 1 := by
  have pn : (n:ℝ) ≠ 0 := by positivity
  have dn := mul_ne_zero pn z
  have d := (((hasDerivAt_id' x).const_mul (n:ℝ)).sin.fun_div
    ((hasDerivAt_sin x).const_mul (n:ℝ)) dn).congr_of_eventuallyEq
      (show multiSinc n =ᶠ[𝓝 x] fun y => sin (n*y)/(n*sin y) from
        (continuous_sin.continuousAt.eventually (isOpen_ne.mem_nhds z)).mono fun _ t => if_neg t)
  rw [d.deriv,multiSinc,if_neg z]
  convert sin_sq_add_cos_sq (n*x) using 1
  field_simp
  ring

-- @96:11-15 MultipleAngleStationaryMagnitude
theorem exercise_2_3_20_b (n : ℕ) (p : 0 < n) {x : ℝ} (h : IsLocalExtr (multiSinc n) x) :
    |multiSinc n x| = 1/√(1+((n:ℝ)^2-1)*sin x^2) := by
  by_cases z : sin x = 0
  · simp [atMultiple n z,z]
  have pn : (0:ℝ) < n := by exact_mod_cast p
  have dn := mul_ne_zero pn.ne' z
  have d := (((hasDerivAt_id' x).const_mul (n:ℝ)).sin.fun_div
    ((hasDerivAt_sin x).const_mul (n:ℝ)) dn).congr_of_eventuallyEq
      (show multiSinc n =ᶠ[𝓝 x] fun y => sin (n*y)/(n*sin y) from
        (continuous_sin.continuousAt.eventually (isOpen_ne.mem_nhds z)).mono
          fun _ t => if_neg t)
  have e := (div_eq_zero_iff.mp (h.hasDerivAt_eq_zero d)).resolve_right (pow_ne_zero _ dn)
  have m : sin (n*x) = multiSinc n x*(n*sin x) := by
    rw [multiSinc,if_neg z,div_mul_cancel₀ _ dn]
  have q : cos (n*x) = multiSinc n x*cos x := by
    apply mul_right_cancel₀ (mul_ne_zero pn.ne' dn)
    rw [m] at e
    linarith
  have r := sin_sq_add_cos_sq (n*x)
  rw [m,q] at r
  have t : multiSinc n x ^ 2 * (1+((n:ℝ)^2-1)*sin x^2) = 1 := by
    linear_combination r - multiSinc n x ^ 2 * sin_sq_add_cos_sq x
  have l : 1 ≤ (n:ℝ) := by exact_mod_cast p
  have k : 0 < 1+((n:ℝ)^2-1)*sin x^2 := by
    have : 0 ≤ (n:ℝ)^2-1 := by nlinarith
    positivity
  rw [eq_div_iff (sqrt_pos.mpr k).ne',← sqrt_sq (abs_nonneg _),sq_abs,
    ← sqrt_mul (sq_nonneg _),t,sqrt_one]

-- @96:16-17 MultipleAngleSharpBound
theorem exercise_2_3_20_c (n : ℕ) (p : 0 < n) (x : ℝ) :
    |multiSinc n x| ≤ 1 ∧ (|multiSinc n x| = 1 ↔ n = 1 ∨ sin x = 0) := by
  by_cases z : sin x = 0
  · simp [atMultiple n z,z]
  have s := abs_pos.mpr z
  have c : |cos x| < 1 := by
    nlinarith [sq_abs (cos x),sin_sq_add_cos_sq x,sq_pos_of_ne_zero z]
  have step (k : ℕ) (h : |sin (k*x)| ≤ k*|sin x|) (q : 0 < k) :
      |sin ((↑k+1)*x)| < (↑k+1)*|sin x| := by
    rw [add_mul,one_mul,sin_add]
    apply (abs_add_le ..).trans_lt
    rw [abs_mul,abs_mul,add_mul,one_mul]
    have a : (0:ℝ) < k := by exact_mod_cast q
    exact add_lt_add_of_lt_of_le ((mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans_lt
      (mul_lt_of_lt_one_right (mul_pos a s) c))
      (mul_le_of_le_one_left s.le (abs_cos_le_one _))
  have ub (k : ℕ) (q : 0 < k) : |sin (k*x)| ≤ k*|sin x| := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h : k = 0
      · simp [h]
      · simpa using (step k (ih (by omega)) (by omega)).le
  have q : (0:ℝ) < n := by exact_mod_cast p
  rw [multiSinc,if_neg z,abs_div,abs_mul,abs_of_pos q,div_le_one (mul_pos q s),
    div_eq_iff (mul_pos q s).ne',one_mul,or_iff_left z]
  refine ⟨ub n p,?_,fun h => by simp [h]⟩
  intro e
  obtain _|k := n
  · omega
  by_contra h
  exact (step k (ub k (by omega)) (by omega)).ne (by simpa using e)

-- @96:30-41 CommonSlopeForOverlappingSegments
theorem exercise_2_3_23 {ι : Type*} [Fintype ι] [Nonempty ι]
    (x y : ι → ℝ) (m : ∀ i, a < y i ∧ y i < x i ∧ x i < b)
    (d : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t) :
    ∃ t ∈ Ioo a b, ∑ i, (f (x i)-f (y i)) = g t * ∑ i, (x i-y i) := by
  have sec (i) : ∃ t ∈ Ioo a b, f (x i)-f (y i) = g t*(x i-y i) := by
    obtain ⟨l,u,r⟩ := m i
    have sub : Icc (y i) (x i) ⊆ Ioo a b := fun _ h =>
      ⟨l.trans_le h.1,h.2.trans_lt r⟩
    obtain ⟨t,h,e⟩ := theorem_2_3_11 (F := g) u
      (fun _ k => (d _ (sub k)).continuousAt.continuousWithinAt)
      (fun _ k => d _ (sub (Ioo_subset_Icc_self k)))
    exact ⟨t,sub (Ioo_subset_Icc_self h),((eq_div_iff (sub_ne_zero.mpr u.ne')).mp e).symm⟩
  choose t ht eq using sec
  let w := fun i => x i-y i
  have pos (i) : 0 < w i := sub_pos.mpr (m i).2.1
  have pw : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => pos i) Finset.univ_nonempty
  let r := (∑ i, g (t i)*w i)/(∑ i, w i)
  obtain ⟨i,_,mi⟩ := Finset.exists_min_image Finset.univ (fun i => g (t i)) Finset.univ_nonempty
  obtain ⟨j,_,mj⟩ := Finset.exists_max_image Finset.univ (fun i => g (t i)) Finset.univ_nonempty
  have l : g (t i) ≤ r := by
    unfold r; rw [le_div_iff₀ pw,Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (mi k hk) (pos k).le
  have u : r ≤ g (t j) := by
    unfold r; rw [div_le_iff₀ pw,Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (mj k hk) (pos k).le
  have pick : ∃ z ∈ Ioo a b, g z = r := by
    rcases l.eq_or_lt with h|h
    · exact ⟨_,ht _,h⟩
    rcases u.eq_or_lt with k|k
    · exact ⟨_,ht _,k.symm⟩
    have aux (i j : ι) (q : t i < t j)
        (v : g (t i) < r ∧ r < g (t j) ∨ g (t j) < r ∧ r < g (t i)) :
        ∃ z ∈ Ioo a b, g z = r := by
      have sub := ordConnected_Ioo.out (ht i) (ht j)
      obtain ⟨z,hz,e⟩ := theorem_2_3_9 q (fun x hx => (d x (sub hx)).hasDerivWithinAt) v
      exact ⟨z,sub (Ioo_subset_Icc_self hz),e⟩
    rcases lt_trichotomy (t i) (t j) with e|e|e
    · exact aux i j e (.inl ⟨h,k⟩)
    · rw [e] at h; linarith
    · exact aux j i e (.inr ⟨h,k⟩)
  obtain ⟨z,hz,v⟩ := pick
  refine ⟨z,hz,?_⟩
  simp_rw [eq,v]
  exact (div_mul_cancel₀ _ pw.ne').symm

abbrev SolveCircularAdditionSystem := @exercise_2_3_7_b
abbrev SimultaneousFillingOfCircularQuotient := @p096_l09
abbrev MultipleAngleEnergyIdentity := @p096_l14
abbrev MultipleAngleStationaryMagnitude := @exercise_2_3_20_b
abbrev MultipleAngleSharpBound := @exercise_2_3_20_c
abbrev CommonSlopeForOverlappingSegments := @exercise_2_3_23

end
end Trench.IntroductionToRealAnalysis.Chapter02
