import Copson.MetricSpaces.Chapter04.Ramps

noncomputable section
open Set MeasureTheory
namespace Copson.MetricSpaces.Chapter04

def rampError (m n : ℕ) :=
  Chapter01.RootIntegratedSquare (by norm_num : (-1 : ℝ) ≤ 1)
    (Ramp (-1) 1 0 m) (Ramp (-1) 1 0 n)

theorem p064_l11 {m n : ℕ} (later : n < m) :
    let M := (m : ℝ) + 1
    let N := (n : ℝ) + 1
    rampError m n ^ 2 = (M - N) ^ 2 * (∫ t in (0 : ℝ)..1 / M, t ^ 2) +
      ∫ t in 1 / M..1 / N, (1 - N * t) ^ 2 := by
  let M := (m : ℝ) + 1
  let N := (n : ℝ) + 1
  have positive : 0 < N := by unfold N; positivity
  have greater : N < M := by unfold N M; exact_mod_cast Nat.succ_lt_succ later
  have small : 0 < 1 / M := one_div_pos.mpr (positive.trans greater)
  have widths := one_div_lt_one_div_of_lt positive greater
  have fits : 1 / N ≤ 1 := (div_le_one positive).mpr (by unfold N; simp)
  let ordered : (-1 : ℝ) ≤ 1 := by norm_num
  let error := errorSquare ordered (Ramp (-1) 1 0 m) (Ramp (-1) 1 0 n)
  have integrable (a b : ℝ) : IntervalIntegrable error volume a b :=
    (continuousError _ _ _).intervalIntegrable _ _
  have before : (∫ t in (-1 : ℝ)..0, error t) = ∫ _t in (-1 : ℝ)..0, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
    intro t member
    let x : Icc (-1 : ℝ) 1 := ⟨t, member.1, by linarith [member.2]⟩
    unfold error
    rw [errorSquare, projIcc_of_mem ordered x.property, (p064_l08 m x).1 member.2,
      (p064_l08 n x).1 member.2]
    norm_num
  have first : (∫ t in (0 : ℝ)..1 / M, error t) =
      (M - N) ^ 2 * ∫ t in (0 : ℝ)..1 / M, t ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le small.le]
    intro t member
    let x : Icc (-1 : ℝ) 1 := ⟨t, by linarith [member.1], member.2.trans (widths.le.trans fits)⟩
    unfold error
    rw [errorSquare, projIcc_of_mem ordered x.property,
      (p064_l08 m x).2.1 member.1 member.2, (p064_l08 n x).2.1 member.1 (member.2.trans widths.le)]
    dsimp [x, M, N]
    ring
  have second : (∫ t in 1 / M..1 / N, error t) = ∫ t in 1 / M..1 / N, (1 - N * t) ^ 2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le widths.le]
    intro t member
    let x : Icc (-1 : ℝ) 1 := ⟨t, by linarith [member.1], member.2.trans fits⟩
    unfold error
    rw [errorSquare, projIcc_of_mem ordered x.property, (p064_l08 m x).2.2 member.1,
      (p064_l08 n x).2.1 (small.le.trans member.1) member.2]
  have after : (∫ t in 1 / N..1, error t) = ∫ _t in 1 / N..1, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le fits]
    intro t member
    let x : Icc (-1 : ℝ) 1 := ⟨t, by linarith [member.1], member.2⟩
    unfold error
    rw [errorSquare, projIcc_of_mem ordered x.property,
      (p064_l08 m x).2.2 (widths.le.trans member.1), (p064_l08 n x).2.2 member.1]
    norm_num
  rw [rampError, integratedSquare,
    ← intervalIntegral.integral_add_adjacent_intervals (integrable (-1) 0) (integrable 0 1),
    ← intervalIntegral.integral_add_adjacent_intervals (integrable 0 (1 / M)) (integrable (1 / M) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (integrable (1 / M) (1 / N))
      (integrable (1 / N) 1), before, first, second, after]
  simp [M, N]
abbrev RampSquareByTwoIntegrals := @p064_l11

theorem p064_l13 {m n : ℕ} (later : n < m) :
    let M := (m : ℝ) + 1
    let N := (n : ℝ) + 1
    rampError m n ^ 2 = (M - N) ^ 2 / (3 * M ^ 2 * N) ∧
      rampError m n ^ 2 < 1 / (3 * N) ∧
      ∀ ε > 0, 1 / (3 * ε) < N → rampError m n ^ 2 < ε := by
  let M := (m : ℝ) + 1
  let N := (n : ℝ) + 1
  have positive : 0 < N := by unfold N; positivity
  have greater : N < M := by unfold N M; exact_mod_cast Nat.succ_lt_succ later
  have nonzero := (positive.trans greater).ne'
  have formula : rampError m n ^ 2 = (M - N) ^ 2 / (3 * M ^ 2 * N) := by
    rw [p064_l11 later, intervalIntegral.integral_comp_sub_mul (fun t : ℝ => t ^ 2) positive.ne' 1,
      smul_eq_mul, integral_pow, integral_pow]
    norm_num
    field_simp
    ring
  have bound : rampError m n ^ 2 < 1 / (3 * N) := by
    rw [formula]
    have large := positive.trans greater
    field_simp
    nlinarith [mul_pos positive (sub_pos.mpr greater)]
  refine ⟨formula, bound, fun ε valid late => bound.trans ?_⟩
  rw [div_lt_iff₀ (by positivity)] at late ⊢
  linarith
abbrev RampSquareFormulaAndCutoff := @p064_l13

end Copson.MetricSpaces.Chapter04
