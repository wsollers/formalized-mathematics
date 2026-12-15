import Zorich.MathematicalAnalysis1.AppendixD.Polynomials
import Zorich.MathematicalAnalysis1.Chapter05.Taylor
import Zorich.MathematicalAnalysis1.Chapter06.Fundamental
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Zorich.MathematicalAnalysis1.AppendixD
noncomputable section
open Finset Filter intervalIntegral
open scoped Topology ContDiff

abbrev p594_l17 := @Equiv.symm
abbrev InvertBijectiveOperator := @p594_l17

theorem p594_l20 {f : ℝ → ℝ} (c : Continuous f) (a : ℝ) (F : ℝ → ℝ) :
    (F a = 0 ∧ ∀ x, HasDerivAt F (f x) x) ↔ F = fun x => ∫ t in a..x, f t := by
  constructor
  · rintro ⟨z,d⟩
    funext x
    rw [integral_eq_sub_of_hasDerivAt (fun t _ => d t) (c.intervalIntegrable a x), z, sub_zero]
  rintro rfl
  exact ⟨by simp, fun x => integral_hasDerivAt_right (c.intervalIntegrable a x)
    ⟨Set.univ,univ_mem,c.aestronglyMeasurable⟩ c.continuousAt⟩
abbrev BasePointFixesPrimitive := @p594_l20

abbrev p594_l25 := fwdDiff (1 : ℝ) (G := ℝ)
abbrev UnitForwardDifference := @p594_l25

def orbitSum (f : ℝ → ℝ) (u : ℝ) : ℤ → ℝ
  | .ofNat n => ∑ k ∈ range n, f (u+k)
  | .negSucc n => -∑ k ∈ range (n+1), f (u-(k+1 : ℝ))

lemma orbit_step (f : ℝ → ℝ) (u : ℝ) (j : ℤ) :
    orbitSum f u (j+1) - orbitSum f u j = f (u+j) := by
  cases j with
  | ofNat n =>
    change orbitSum f u (.ofNat (n+1)) - _ = _
    simp [orbitSum, sum_range_succ]
  | negSucc n =>
    cases n with
    | zero => rw [show Int.negSucc 0+1=0 by decide]; norm_num [orbitSum,sub_eq_add_neg]
    | succ n =>
      rw [show Int.negSucc (n+1)+1 = Int.negSucc n by omega]
      simp only [orbitSum, sum_range_succ _ (n+1), Int.cast_negSucc, Nat.cast_succ]
      ring_nf

def antiDiff (f : ℝ → ℝ) (x : ℝ) := orbitSum f (Int.fract x) ⌊x⌋

theorem problem_d_3_3_a (f : ℝ → ℝ) :
    p594_l25 (antiDiff f) = f ∧ (∀ x ∈ Set.Ico (0 : ℝ) 1, antiDiff f x = 0) ∧
    ∀ F, p594_l25 F = f ↔ Function.Periodic (F - antiDiff f) 1 := by
  have h : p594_l25 (antiDiff f) = f := by
    ext x
    simp [p594_l25, fwdDiff, antiDiff, Int.floor_add_one, Int.fract_add_one,
      orbit_step, Int.fract_add_floor]
  refine ⟨h, fun x hx => ?_, fun F => ?_⟩
  · simp [antiDiff, Int.floor_eq_zero_iff.mpr hx, orbitSum]
  have e (x) := congrFun h x
  simp only [p594_l25, fwdDiff] at e
  constructor
  · intro a x
    have b := congrFun a x
    simp only [p594_l25, fwdDiff] at b
    simp only [Pi.sub_apply]
    linarith [e x]
  · intro a
    ext x
    have b := a x
    simp only [Pi.sub_apply] at b
    change F (x+1) - F x = f x
    linarith [e x]
abbrev IndefiniteSumModuloPeriodicFunctions := @problem_d_3_3_a

theorem problem_d_3_3_b (n : ℕ) :
    ∃ F : ℝ → ℝ, p594_l25 F = (fun x => x^n) ∧ ∀ x, HasDerivAt F (bernoulliFun n x) x := by
  refine ⟨fun x => bernoulliFun (n+1) x / (n+1 : ℝ), ?_, antideriv_bernoulliFun n⟩
  ext x
  simp only [p594_l25, fwdDiff, ← sub_div, differenceB]
  field_simp
abbrev PolynomialChoiceOfAntidifference := @problem_d_3_3_b

theorem p594_l28 :
    ∃ F : ℝ → ℝ, p594_l25 F = (fun x => x^0) ∧ deriv F 0 ≠ bernoulliFun 0 0 := by
  refine ⟨fun x => x + Real.sin (2*Real.pi*x), ?_, ?_⟩
  · ext x
    simp [p594_l25, fwdDiff, mul_add, Real.sin_add_two_pi]
    <;> ring
  · have d : HasDerivAt (fun x : ℝ => x + Real.sin (2*Real.pi*x)) (1 + 2*Real.pi) 0 := by
      simpa [Pi.add_def] using (hasDerivAt_id' (0 : ℝ)).add
        (((hasDerivAt_id' (0 : ℝ)).const_mul (2*Real.pi)).sin)
    rw [d.deriv, bernoulliFun_zero]
    linarith [Real.pi_pos]
abbrev PeriodicAmbiguitySurvivesDifferentiation := @p594_l28

theorem p594_l29_obstruction :
    ContDiff ℝ ∞ Chapter05.flat ∧
      ¬ Tendsto (fun N => ∑ k ∈ range N,
        iteratedDeriv (k+1) Chapter05.flat 0 / (k+1).factorial)
          atTop (𝓝 (p594_l25 Chapter05.flat 0)) := by
  refine ⟨Chapter05.exercise_5_2_2_c_smooth, ?_⟩
  intro h
  simp only [Chapter05.exercise_5_2_2_c, zero_div, sum_const_zero] at h
  have e := tendsto_nhds_unique h tendsto_const_nhds
  have z := Chapter05.exercise_5_2_2_c 0
  simp only [iteratedDeriv_zero] at z
  simpa [p594_l25, fwdDiff, z, ((Chapter05.p244_l08 1).2 one_ne_zero).ne'] using e
abbrev SmoothShiftIsNotAlwaysTaylor := @p594_l29_obstruction

theorem problem_d_3_3_c (f : ℝ → ℝ) (x : ℝ)
    (h : Tendsto (fun N => Chapter05.p238_l42 f N Set.univ x (x+1)) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ k ∈ range N, iteratedDeriv (k+1) f x / (k+1).factorial)
      atTop (𝓝 (p594_l25 f x)) := by
  have e (N : ℕ) : taylorWithinEval f N Set.univ x (x+1) =
      f x + ∑ k ∈ range N, iteratedDeriv (k+1) f x / (k+1).factorial := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [taylorWithinEval_succ, ih, sum_range_succ, Nat.factorial_succ]
      simp [smul_eq_mul, div_eq_mul_inv, mul_comm, add_assoc]
  have l := (tendsto_const_nhds (x := p594_l25 f x)).sub h
  rw [sub_zero] at l
  refine l.congr (fun N => ?_)
  simp only [p594_l25, fwdDiff, Chapter05.p238_l42, e]; ring
abbrev ShiftFromVanishingTaylorError := @problem_d_3_3_c

-- On a constant input the printed compact series happens to be exact.
-- A linear input detects the lost power of D.
theorem p594_l51_obstruction :
    (∀ k : ℕ, 0 < k → ∀ x : ℝ, iteratedDeriv k (fun t => t^1) x =
      if k = 1 then 1 else 0) ∧
    p594_l25 (fun x => (∫ t in (0 : ℝ)..x, t) + (bernoulli 1 : ℝ)) 0 ≠ 0 := by
  constructor
  · intro k hk x
    rw [iteratedDeriv_pow]
    split_ifs with h
    · subst k; norm_num
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp
  norm_num [p594_l25, fwdDiff, integral_id]
abbrev LinearTestForOperatorIndex := @p594_l51_obstruction

end
end Zorich.MathematicalAnalysis1.AppendixD
