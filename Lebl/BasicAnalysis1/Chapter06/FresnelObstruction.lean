import Lebl.BasicAnalysis1.Chapter05.GaussianObstruction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.Basic
noncomputable section
namespace Lebl.BasicAnalysis1.Chapter06
open Polynomial Set Real

-- Sample at alternating zeros of the two trigonometric factors.
private lemma separateOscillations {a : ℝ} (ha : 0 < a) (P Q : ℝ[X])
    (identity : ∀ x : ℝ, P.eval x * sin (a*x^2) + Q.eval x * cos (a*x^2) = 0) :
    P = 0 ∧ Q = 0 := by
  let sample := fun (s : ℝ) (j : ℕ) => √(((j:ℝ)*π+s)/a)
  have phase (s : ℝ) (hs : 0 ≤ s) (j : ℕ) :
      a * sample s j ^ 2 = (j:ℝ)*π+s := by
    unfold sample
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ ha.ne']
  have many (s : ℝ) (hs : 0 ≤ s) : (range (sample s)).Infinite := by
    apply infinite_range_of_injective
    intro j k e
    have equal := phase s hs j
    rw [e,phase s hs] at equal
    have indices := mul_right_cancel₀ Real.pi_pos.ne' (add_right_cancel equal)
    exact_mod_cast indices.symm
  constructor
  · apply Polynomial.eq_of_infinite_eval_eq
    apply (many (π/2) (by positivity)).mono
    rintro _ ⟨j,rfl⟩
    have h := identity (sample (π/2) j)
    rw [phase _ (by positivity),sin_add_pi_div_two,cos_add_pi_div_two,cos_nat_mul_pi,
      sin_nat_mul_pi,neg_zero,mul_zero,add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero j (by norm_num)) |>.trans eval_zero.symm
  apply Polynomial.eq_of_infinite_eval_eq
  apply (many 0 le_rfl).mono
  rintro _ ⟨j,rfl⟩
  have h := identity (sample 0 j)
  rw [phase _ le_rfl,add_zero,cos_nat_mul_pi,sin_nat_mul_pi,mul_zero,zero_add] at h
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero j (by norm_num)) |>.trans eval_zero.symm

private lemma impossiblePair {a : ℝ} (ha : a ≠ 0) {P Q D : ℝ[X]} (den : D ≠ 0)
    (sine : derivative P * D - P * derivative D - C a * (Q * X) * D - D^2 = 0)
    (cosine : derivative Q * D - Q * derivative D + C a * (P * X) * D = 0) :
    False := by
  -- Combine the two real equations into one for (P + iQ)/D.
  let f := Complex.ofRealHom
  have hs := congrArg (Polynomial.map f) sine
  have hc := congrArg (Polynomial.map f) cosine
  simp only [Polynomial.map_add,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,
    Polynomial.map_zero,Polynomial.map_C,Polynomial.map_X] at hs hc
  let i := Complex.I
  have ni : i ≠ 0 := Complex.I_ne_zero
  have na : f a ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  apply Chapter05.noRationalLinearSolution
    (P := P.map f + C i * Q.map f) (mul_ne_zero na ni)
    (one_ne_zero : (1:ℂ) ≠ 0) (Polynomial.map_ne_zero (f := f) den)
  rw [_root_.map_add derivative,derivative_C_mul,derivative_map,derivative_map,derivative_map,
    _root_.map_mul C,_root_.map_one C]
  have square : C i ^ 2 = (-1:ℂ[X]) := by
    rw [← _root_.map_pow,show i^2 = -1 from Complex.I_sq]; simp
  linear_combination hs + C i * hc + C (f a) * Q.map f * X * D.map f * square

/-- The primitive in Example 6.2.5 cannot be expressed by a constant and
rational coefficients multiplying the sine and cosine of the same phase.
Clearing the denominator first allows even isolated zeros of D. -/
theorem noRationalFresnelPrimitive {n : ℕ} (positive : 0 < n)
    {F : ℝ → ℝ} (primitive : ∀ x, HasDerivAt F (sin (n*x^2)) x)
    (P Q D : ℝ[X]) (den : D ≠ 0) (k : ℝ) :
    ¬ ∀ x : ℝ, D.eval x * (F x - k) =
      P.eval x * sin (n*x^2) + Q.eval x * cos (n*x^2) := by
  intro form
  have hn : (0:ℝ) < n := by exact_mod_cast positive
  let A := derivative P * D - P * derivative D - C (2*(n:ℝ)) * (Q * X) * D - D^2
  let B := derivative Q * D - Q * derivative D + C (2*(n:ℝ)) * (P * X) * D
  suffices identity : ∀ x, A.eval x * sin (n*x^2) + B.eval x * cos (n*x^2) = 0 by
    obtain ⟨s,c⟩ := separateOscillations hn A B identity
    exact impossiblePair (by positivity : 2*(n:ℝ) ≠ 0) den s c
  intro x
  have phase : HasDerivAt (fun x : ℝ => n*x^2) (2*n*x) x := by
    convert (((hasDerivAt_id' x).pow 2).const_mul (n:ℝ)) using 1 <;> first | rfl | (norm_num; ring)
  have left := (D.hasDerivAt x).mul ((primitive x).sub_const k)
  have right := ((P.hasDerivAt x).mul phase.sin).add ((Q.hasDerivAt x).mul phase.cos)
  have equal := left.unique (right.congr_of_eventuallyEq (Filter.Eventually.of_forall form))
  simp only [A,B,eval_add,eval_sub,eval_mul,eval_C,eval_X,eval_pow]
  linear_combination eval x (derivative D) * form x - eval x D * equal

end Lebl.BasicAnalysis1.Chapter06
