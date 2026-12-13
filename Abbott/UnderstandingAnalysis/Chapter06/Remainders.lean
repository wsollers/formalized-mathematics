import Abbott.UnderstandingAnalysis.Chapter06.Coefficients
import Mathlib.Analysis.Calculus.Taylor

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}
variable {u v : ℕ → ℝ}

open scoped ContDiff
variable {n : ℕ}

theorem theorem_P212L070 (h : a ≠ x) (p : ContDiffOn ℝ n F (uIcc a x))
    (q : DifferentiableOn ℝ (iteratedDerivWithin n F (uIcc a x)) (uIoo a x)) :
    ∃ y ∈ uIoo a x, F x - taylorWithinEval F n (uIcc a x) a x =
      iteratedDerivWithin (n+1) F (uIcc a x) y * (x-a)^(n+1)/(n+1).factorial :=
  taylor_mean_remainder_lagrange h p q
abbrev CenteredLagrange := @theorem_P212L070

theorem theorem_6_6_3 (h : x ≠ 0) (p : ContDiffOn ℝ n F (uIcc 0 x))
    (q : DifferentiableOn ℝ (iteratedDerivWithin n F (uIcc 0 x)) (uIoo 0 x)) :
    ∃ y ∈ uIoo 0 x, F x - taylorWithinEval F n (uIcc 0 x) 0 x =
      iteratedDerivWithin (n+1) F (uIcc 0 x) y * x^(n+1)/(n+1).factorial := by
  simpa using theorem_P212L070 h.symm p q
abbrev LagrangeRemainder := @theorem_6_6_3

theorem exercise_6_6_8_a (h : F 0 = G 0) (p : ∀ y ∈ Icc 0 x, DifferentiableAt ℝ F y)
    (q : ∀ y ∈ Icc 0 x, DifferentiableAt ℝ G y)
    (d : ∀ y ∈ Icc 0 x, deriv F y ≤ deriv G y) (t : a ∈ Icc 0 x) : F a ≤ G a := by
  have k : DifferentiableOn ℝ (G-F) (Icc 0 x) :=
    fun y hy => ((q y hy).sub (p y hy)).differentiableWithinAt
  have m := monotoneOn_of_deriv_nonneg (convex_Icc _ _) k.continuousOn (k.mono interior_subset)
    fun y hy => by
      have u := interior_subset hy
      rw [deriv_sub (q y u) (p y u)]
      exact sub_nonneg.mpr (d y u)
  simpa [h] using m (left_mem_Icc.mpr (t.1.trans t.2)) t t.1
abbrev DerivativeComparison := @exercise_6_6_8_a

theorem exercise_6_6_8_b (h : 0 < x) (p : ContDiffOn ℝ n F (uIcc 0 x))
    (q : DifferentiableOn ℝ (iteratedDerivWithin n F (uIcc 0 x)) (uIoo 0 x))
    (d : ∀ y ∈ uIoo 0 x, |iteratedDerivWithin (n+1) F (uIcc 0 x) y| ≤ b) :
    |F x - taylorWithinEval F n (uIcc 0 x) 0 x| ≤ b*x^(n+1)/(n+1).factorial := by
  obtain ⟨y,hy,e⟩ := theorem_6_6_3 h.ne' p q
  rw [e,abs_div,abs_mul,abs_pow,abs_of_pos h,Nat.abs_cast]
  gcongr
  exact d y hy
abbrev LagrangeBound := @exercise_6_6_8_b

theorem exercise_6_6_9_a (F : ℝ → ℝ) (n : ℕ) (x : ℝ) (A : Set ℝ) :
    F x - taylorWithinEval F n A x x = 0 := by rw [taylorWithinEval_self,sub_self]
abbrev ZeroDiagonalError := @exercise_6_6_9_a

theorem exercise_6_6_9_b (t : c ∈ Ioo a b) (p : ContDiffOn ℝ n F (Icc a b))
    (q : DifferentiableOn ℝ (iteratedDerivWithin n F (Icc a b)) (Ioo a b)) (x : ℝ) :
    HasDerivAt (fun y => F x - taylorWithinEval F n (Icc a b) y x)
      (-(iteratedDerivWithin (n+1) F (Icc a b) c)/(n.factorial:ℝ)*(x-c)^n) c := by
  convert! (taylorWithinEval_hasDerivAt_Ioo x (t.1.trans t.2) t p q).const_sub (F x) using 1
  simp only [smul_eq_mul]; ring
abbrev CenterDerivative := @exercise_6_6_9_b

theorem exercise_6_6_9_c (h : x ≠ 0) (p : ContDiffOn ℝ n F (uIcc 0 x))
    (q : DifferentiableOn ℝ (iteratedDerivWithin n F (uIcc 0 x)) (uIoo 0 x)) :
    ∃ y ∈ uIoo 0 x, F x - taylorWithinEval F n (uIcc 0 x) 0 x =
      iteratedDerivWithin (n+1) F (uIcc 0 x) y * (x-y)^n/n.factorial*x := by
  simpa using taylor_mean_remainder_cauchy h.symm p q
abbrev CauchyRemainder := @exercise_6_6_9_c

theorem smoothBound (p : ContDiff ℝ ∞ F) (n : ℕ)
    (d : ∀ y ∈ uIoo 0 x, |iteratedDeriv (n+1) F y| ≤ b) :
    |F x - partialSum (powers (coeff F)) (n+1) x| ≤ b*|x|^(n+1)/(n+1).factorial := by
  by_cases h : x = 0
  · simp [h,partialSum,powers,coeff,zero_pow_eq]
  have u : UniqueDiffOn ℝ (uIcc 0 x) := uniqueDiffOn_Icc (min_lt_max.mpr (Ne.symm h))
  have sub : uIoo 0 x ⊆ uIcc 0 x := Ioo_subset_Icc_self
  obtain ⟨y,hy,e⟩ := theorem_6_6_3 (n := n) h (p.of_le (mod_cast le_top)).contDiffOn
    ((p.contDiffOn.differentiableOn_iteratedDerivWithin (mod_cast ENat.coe_lt_top n) u).mono sub)
  have v : taylorWithinEval F n (uIcc 0 x) 0 x = partialSum (powers (coeff F)) (n+1) x := by
    rw [taylor_within_apply,partialSum]
    apply Finset.sum_congr rfl
    intro i _
    rw [iteratedDerivWithin_eq_iteratedDeriv u (p.of_le (mod_cast le_top)).contDiffAt left_mem_uIcc,
      powers,coeff,smul_eq_mul]; ring
  rw [v,iteratedDerivWithin_eq_iteratedDeriv u (p.of_le (mod_cast le_top)).contDiffAt (sub hy)] at e
  rw [e,abs_div,abs_mul,abs_pow,Nat.abs_cast]
  gcongr
  exact d y hy

theorem theorem_P223L005 (p : ContDiff ℝ ∞ F)
    (d : ∀ n : ℕ, ∀ y ∈ Icc (-r) r, |iteratedDeriv (n+1) F y| ≤ b) (hr : 0 ≤ r) :
    UniformSeries (powers (coeff F)) F (Icc (-r) r) := by
  apply (Metric.tendstoUniformlyOn_iff.mpr ?_)
  intro ε hε
  have t := ((Real.summable_pow_div_factorial r).tendsto_atTop_zero.const_mul b)
  rw [mul_zero] at t
  filter_upwards [t.eventually (gt_mem_nhds hε),eventually_ge_atTop 1] with n hn k y hy
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Real.dist_eq]
  have s : uIoo 0 y ⊆ Icc (-r) r := Ioo_subset_Icc_self.trans
    (uIcc_subset_Icc ⟨by linarith,hr⟩ hy)
  refine (smoothBound p i (fun z hz => d i z (s hz))).trans_lt (lt_of_le_of_lt ?_ hn)
  rw [← mul_div_assoc]
  have hb := (abs_nonneg _).trans (d i 0 ⟨by linarith,hr⟩)
  gcongr
  exact abs_le.mpr hy
abbrev BoundedTaylorConvergence := @theorem_P223L005

theorem example_6_6_4 (hr : 0 ≤ r) : UniformSeries (powers (coeff Real.sin)) Real.sin (Icc (-r) r) ∧
    |Real.sin 2 - partialSum (powers (coeff Real.sin)) 6 2| ≤ 2^6/720 := by
  refine ⟨theorem_P223L005 Real.contDiff_sin (b := 1)
    (fun n y _ => Real.abs_iteratedDeriv_sin_le_one _ _) hr,?_⟩
  convert! smoothBound (x := 2) Real.contDiff_sin 5
    (fun y _ => Real.abs_iteratedDeriv_sin_le_one _ y) using 1
  norm_num [Nat.factorial]
abbrev SineTaylor := @example_6_6_4

end Abbott.UnderstandingAnalysis.Chapter06
