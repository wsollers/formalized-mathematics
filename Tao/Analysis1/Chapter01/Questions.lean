import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! §1.1 (PDF 18–19). Concrete instances in the introductory questions. -/

namespace Tao.Analysis1.Chapter01

noncomputable section

open Filter Real Set
open scoped Topology

abbrev p018_l12 (α : Type) : Module ℝ (α → ℝ) := inferInstance

abbrev RealFunctionSpace := p018_l12

theorem p018_l26 :
    (∀ x : ℝ, ∃ y, x < y) ∧ (∀ x : ℝ, 0 < x → ∃ y, 0 < y ∧ y < x) :=
  ⟨exists_gt, fun _ hx => exists_between hx⟩

abbrev NoLastRealOrFirstPositive := p018_l26

theorem p018_l28 (x : ℝ) (hx : 0 < x) :
    ∃ u : ℕ → ℝ, u 0 = x ∧ ∀ n, 0 < u (n + 1) ∧ u (n + 1) + u (n + 1) = u n := by
  refine ⟨fun n => x * (1 / 2) ^ n, by simp, fun n => ?_⟩
  constructor
  · positivity
  · dsimp only
    rw [pow_succ]
    ring

abbrev RepeatedBisection := p018_l28

theorem p018_l29 : (∃ x : ℝ, x ^ 2 = 2) ∧ ¬ ∃ x : ℝ, x ^ 2 = -2 := by
  refine ⟨⟨√2, Real.sq_sqrt (by norm_num)⟩, ?_⟩
  rintro ⟨x, hx⟩
  linarith [sq_nonneg x]

abbrev PositiveAndNegativeRadicands := p018_l29

theorem p018_l30 : Infinite ℚ ∧ Infinite ℝ ∧ Cardinal.mk ℚ < Cardinal.mk ℝ := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  rw [Cardinal.mkRat, Cardinal.mk_real]
  exact Cardinal.aleph0_lt_continuum

abbrev MoreRealsThanRationals := p018_l30

theorem p019_l10 :
    ∃ q : ℕ → ℚ, (∀ n, q n ≠ 0) ∧ Irrational (π / 4) ∧
      Tendsto (fun n => ∑ k ∈ Finset.range n, (q k : ℝ)) atTop (𝓝 (π / 4)) := by
  refine ⟨fun n => (-1 : ℚ) ^ n / (2 * n + 1), ?_, ?_, ?_⟩
  · intro n
    exact div_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
  · simpa using irrational_pi.div_natCast (m := 4) (by decide)
  · simpa using Real.tendsto_sum_pi_div_four

abbrev RationalTermsIrrationalSum := p019_l10

theorem p019_l19 :
    (∃ f : ℝ → ℝ, f 0 = 3 ∧ f 1 = 5 ∧ 4 ∉ f '' Icc 0 1) ∧
    (∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) → f 0 = 3 → f 1 = 5 →
      Icc 3 5 ⊆ f '' Icc 0 1) := by
  constructor
  · refine ⟨fun x => if x = 0 then 3 else 5, by simp, by simp, ?_⟩
    rintro ⟨x, _, h⟩
    by_cases hx : x = 0 <;> norm_num [hx] at h
  · intro f hc h₀ h₁
    simpa [h₀, h₁] using intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hc

abbrev EndpointDataAndContinuity := p019_l19

theorem p019_l26 :
    (∫ x in (0 : ℝ)..1, x * sin (x ^ 2)) = (1 - cos 1) / 2 := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => -cos (t ^ 2) / 2) (x * sin (x ^ 2)) x := by
    apply ((hasDerivAt_pow 2 x).cos.neg.div_const 2).congr_deriv
    norm_num <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => -cos (x ^ 2) / 2) (fun x _ => hd x)
    ((show Continuous fun x : ℝ => x * sin (x ^ 2) by fun_prop).intervalIntegrable _ _)]
  norm_num <;> ring

abbrev IntroductoryIntegral := p019_l26

end

end Tao.Analysis1.Chapter01
