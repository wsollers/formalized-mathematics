import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.ExercisesThird

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
open Filter Topology Set
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
variable {a b x y m : ℝ} {f g F G : ℝ → ℝ}

noncomputable def helper_quotient (D : ℕ → ℝ → ℝ) (b : ℝ) : ℕ → ℝ → ℝ
  | 0,t => (D 0 t-D 0 b)/(t-b)
  | n+1,t => (D (n+1) t - (n+1:ℝ)*helper_quotient D b n t)/(t-b)
noncomputable abbrev SuccessiveDividedDifferenceCoefficients := @helper_quotient

theorem exercise_5_18_derivatives {n : ℕ} {s : Set ℝ} {D : ℕ → ℝ → ℝ}
    (h : ∀ k < n, HasDerivWithinAt (D k) (D (k+1) x) s x) (hx : x ≠ b) :
    ∀ k < n, HasDerivWithinAt (helper_quotient D b k) (helper_quotient D b (k+1) x) s x := by
  intro k
  have X := ((hasDerivAt_id' x).sub_const b).hasDerivWithinAt (s := s)
  have H := sub_ne_zero.mpr hx
  induction k with
  | zero =>
    intro hk
    convert! ((h 0 hk).sub_const (D 0 b)).div X H using 1
    simp [helper_quotient]
    field_simp
  | succ k ih =>
    intro hk
    convert! ((h (k+1) hk).sub ((ih (by omega)).const_mul (k+1:ℝ))).div X H using 1
    simp only [helper_quotient,Nat.cast_add,Nat.cast_one,Pi.sub_apply]
    field_simp
    ring
noncomputable abbrev DividedDifferenceDerivativeRecursion := @exercise_5_18_derivatives

theorem exercise_5_18 (D : ℕ → ℝ → ℝ) (n : ℕ) (hx : x ≠ b) :
    D 0 b = (∑ k ∈ Finset.range (n+1), D k x / k.factorial * (b-x)^k) +
      helper_quotient D b n x / n.factorial * (b-x)^(n+1) := by
  have H := sub_ne_zero.mpr hx
  induction n with
  | zero =>
    simp [helper_quotient]
    field_simp
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ,helper_quotient, Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    rw [ih]
    have hn : (n.factorial:ℝ) ≠ 0 := by positivity
    rw [pow_succ _ (n+1)]
    field_simp
    ring
noncomputable abbrev TaylorRemainderUsingDividedDifferences := @exercise_5_18


theorem exercise_5_18_interval {s : Set ℝ} (n : ℕ) (hs : UniqueDiffOn ℝ s)
    (hx : x ∈ s) (hne : x ≠ b)
    (h : ∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k f s) s) :
    f b = taylorWithinEval f n s x b +
      iteratedDerivWithin n (fun t => (f t - f b)/(t-b)) s x / n.factorial * (b-x)^(n+1) := by
  let D := fun k => iteratedDerivWithin k f s
  let Q := fun t => (f t - f b)/(t-b)
  have H (k : ℕ) (hk : k ≤ n) : ∀ y ∈ s, y ≠ b →
      iteratedDerivWithin k Q s y = helper_quotient D b k y := by
    induction k with
    | zero => intro y _ _; simp [helper_quotient,Q,D]
    | succ k ih =>
      intro y hy he
      have A := exercise_5_18_derivatives (n := n) (D := D) (s := s) (x := y)
        (fun i hi => by
          unfold D
          rw [iteratedDerivWithin_succ]
          exact (h i hi y hy).hasDerivWithinAt) he k hk
      rw [iteratedDerivWithin_succ]
      apply HasDerivWithinAt.derivWithin _ (hs y hy)
      apply A.congr_of_eventuallyEq _ (ih (by omega) y hy he)
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds he)]
        with t ht ht'
      exact ih (by omega) t ht ht'
  have A := exercise_5_18 D n hne
  rw [← H n le_rfl x hx hne] at A
  simp only [D,iteratedDerivWithin_zero] at A
  refine A.trans ?_
  rw [theorem_5_15_polynomial]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_eq_mul]
  ring
noncomputable abbrev TaylorDividedDifferenceOnAnInterval := @exercise_5_18_interval

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
