import Abbott.UnderstandingAnalysis.Chapter02.SequenceExamples
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

theorem exercise_2_2_2_c : Tendsto
    (fun n : ℕ+ => Real.sin ((n:ℝ)^2)/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) := by
  rw [definition_2_2_3]
  intro ε hε
  obtain ⟨N,hN⟩ := Chapter01.theorem_1_4_2_i (1/ε^3)
  refine ⟨N,fun n hn => ?_⟩
  have hp : (0:ℝ) < n := by positivity
  have hr : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos hp _
  have hc : ((n:ℝ)^(1/3:ℝ))^3 = (n:ℝ) := by
    simpa using Real.rpow_inv_natCast_pow hp.le (by decide : (3:ℕ) ≠ 0)
  have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
  have ht : 1 < ε^3*(n:ℝ) := by
    have := (div_lt_iff₀ (pow_pos hε 3)).1 (hN.trans_le hn')
    nlinarith
  have hh : 1 < ε*((n:ℝ)^(1/3:ℝ)) := by
    apply (pow_lt_pow_iff_left₀ (by norm_num : (0:ℝ)≤1) (mul_pos hε hr).le (by decide : (3:ℕ)≠0)).1
    rw [mul_pow,hc,one_pow]
    exact ht
  rw [sub_zero,abs_div,abs_of_pos hr]
  exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hr.le).trans_lt
    ((div_lt_iff₀ hr).2 hh)
abbrev SineOverCubeRootConvergesFromDefinition := exercise_2_2_2_c

theorem FloorReciprocalEventuallyZero (n : ℕ+) (hn : 6 ≤ n) : ⌊5/(n:ℝ)⌋ = (0:ℤ) := by
  apply Int.floor_eq_iff.2
  have hn' : (6:ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · norm_num only [Int.cast_zero]
    positivity
  · norm_num only [Int.cast_zero,zero_add]
    apply (div_lt_iff₀ (by positivity : (0:ℝ)<n)).2
    linarith

theorem FloorRationalEventuallyOne (n : ℕ+) (hn : 7 ≤ n) :
    ⌊(12+4*(n:ℝ))/(3*(n:ℝ))⌋ = (1:ℤ) := by
  apply Int.floor_eq_iff.2
  have hn' : (7:ℝ) ≤ n := by exact_mod_cast hn
  norm_num only [Int.cast_one]
  constructor
  · apply (le_div_iff₀ (by positivity : (0:ℝ)<3*(n:ℝ))).2
    linarith
  · apply (div_lt_iff₀ (by positivity : (0:ℝ)<3*(n:ℝ))).2
    linarith

theorem exercise_2_2_5_a : Tendsto (fun n : ℕ+ => (⌊5/(n:ℝ)⌋:ℝ)) atTop (𝓝 0) ∧
    ∀ ε>0, ∀ n : ℕ+, 6 ≤ n → |(⌊5/(n:ℝ)⌋:ℝ)-0| < ε := by
  have h : ∀ ε>0, ∀ n : ℕ+, 6 ≤ n → |(⌊5/(n:ℝ)⌋:ℝ)-0| < ε := by
    intro ε hε n hn
    rw [FloorReciprocalEventuallyZero n hn]
    simpa using hε
  exact ⟨(definition_2_2_3 _ _).2 (fun ε hε => ⟨6,h ε hε⟩),h⟩
abbrev FloorReciprocalLimitWithFixedThreshold := exercise_2_2_5_a

theorem exercise_2_2_5_b : Tendsto (fun n : ℕ+ => (⌊(12+4*(n:ℝ))/(3*(n:ℝ))⌋:ℝ)) atTop (𝓝 1) ∧
    ∀ ε>0, ∀ n : ℕ+, 7 ≤ n → |(⌊(12+4*(n:ℝ))/(3*(n:ℝ))⌋:ℝ)-1| < ε := by
  have h : ∀ ε>0, ∀ n : ℕ+, 7 ≤ n → |(⌊(12+4*(n:ℝ))/(3*(n:ℝ))⌋:ℝ)-1| < ε := by
    intro ε hε n hn
    rw [FloorRationalEventuallyOne n hn]
    simpa using hε
  exact ⟨(definition_2_2_3 _ _).2 (fun ε hε => ⟨7,h ε hε⟩),h⟩
abbrev FloorRationalLimitWithFixedThreshold := exercise_2_2_5_b

end Abbott.UnderstandingAnalysis.Chapter02
