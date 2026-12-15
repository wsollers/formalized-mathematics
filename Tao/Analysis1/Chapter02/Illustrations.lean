import Tao.Analysis1.Chapter01.Questions
import Tao.Analysis1.Chapter02.Peano
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Basic

/-! Numerical illustrations, not premises for the elementary arithmetic proofs. -/

namespace Tao.Analysis1.Chapter02

open Filter
open scoped Topology

theorem p030_l23 :
    Function.Injective (fun n : ℕ => (n : ℤ)) ∧ Function.Injective (fun n : ℤ => (n : ℚ)) ∧
    Function.Injective (fun n : ℚ => (n : ℝ)) ∧ Function.Injective (fun n : ℝ => (n : ℂ)) :=
  ⟨Nat.cast_injective, Int.cast_injective, Rat.cast_injective, Complex.ofReal_injective⟩

abbrev NumberSystemInclusions := p030_l23

theorem p031_l40 (b n : ℕ) (hb : 1 < b) :
    (∀ d ∈ Nat.digits b n, d < b) ∧ Nat.ofDigits b (Nat.digits b n) = n :=
  ⟨fun _ hd => Nat.digits_lt_base hb hd, Nat.ofDigits_digits b n⟩

abbrev PositionalNumeralsRecoverNaturals := p031_l40

theorem p031_l44 (ds : List ℕ) :
    Nat.ofDigits 10 (ds ++ [0]) = Nat.ofDigits 10 ds ∧
    Nat.ofDigits 10 (0 :: ds) = 10 * Nat.ofDigits 10 ds ∧
    Nat.ofDigits 10 [3, 2, 4, 0, 0] = Nat.ofDigits 10 [3, 2, 4] ∧
    Nat.ofDigits 10 [0, 0, 4, 2, 3] ≠ Nat.ofDigits 10 [4, 2, 3] := by
  exact ⟨by simp [Nat.ofDigits_append], by simp [Nat.ofDigits_cons], rfl, by decide⟩

abbrev DecimalZeroPositions := p031_l44

private theorem repeatedFraction (a d : ℝ) :
    Tendsto (fun n : ℕ => a + d / 10 * ∑ i ∈ Finset.range n, (1 / 10 : ℝ) ^ i)
      atTop (𝓝 (a + d / 9)) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1 / 10 by norm_num) (by norm_num)
  have h := (((hp.sub_const 1).div_const (1 / 10 - 1)).const_mul (d / 10)).const_add a
  rw [show a + d / 9 = a + d / 10 * ((0 - 1) / (1 / 10 - 1)) by ring]
  simpa only [geom_sum_eq (show (1 / 10 : ℝ) ≠ 1 by norm_num)] using h

theorem p032_l04_right :
    Tendsto (fun n : ℕ => 123 + 4 / 10 * ∑ i ∈ Finset.range n, (1 / 10 : ℝ) ^ i)
      atTop (𝓝 (123 + 4 / 9)) :=
  repeatedFraction 123 4

abbrev RepeatingFoursConverge := p032_l04_right

theorem p032_l04_left :
    Tendsto (fun n : ℕ => 321 / 1000 + 4 * ∑ i ∈ Finset.range n, (10 : ℝ) ^ i)
      atTop atTop := by
  apply tendsto_atTop_mono (f := fun n : ℕ => (10 : ℝ) ^ n / 4)
  · intro n
    rw [geom_sum_eq (show (10 : ℝ) ≠ 1 by norm_num), show (10 : ℝ) - 1 = 9 by norm_num]
    linarith [one_le_pow₀ (show (1 : ℝ) ≤ 10 by norm_num) (n := n)]
  · exact (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 10 by norm_num)).atTop_div_const
      (by norm_num)

abbrev LeftwardFoursDiverge := p032_l04_left

theorem p032_l05 (x y : ℕ) :
    ∀ t ∈ [x + y, x * y], t % 10 < 10 ∧ t = t % 10 + 10 * (t / 10) ∧
      (0 < t / 10 ↔ 10 ≤ t) := by
  intro t _
  exact ⟨Nat.mod_lt _ (by decide), (Nat.mod_add_div _ _).symm, by omega⟩

abbrev DecimalCarryCriterion := p032_l05

theorem p032_l05_nines :
    Tendsto (fun n : ℕ => 9 / 10 * ∑ i ∈ Finset.range n, (1 / 10 : ℝ) ^ i)
      atTop (𝓝 1) := by
  simpa only [zero_add, show (9 : ℝ) / 9 = 1 by norm_num] using repeatedFraction 0 9

abbrev RepeatingNinesAreOne := p032_l05_nines

theorem p032_l06 :
    (∀ x : ℝ, 0 < x → ∃ y, 0 < y ∧ y < x) ∧
    Tendsto (fun n : ℕ => (1 / 10 : ℝ) ^ n) atTop (𝓝 0) :=
  ⟨Chapter01.p018_l26.2, tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)⟩

abbrev NoInfinitesimalLastDigit := p032_l06

theorem p037_l19 (n : ℕ) (k : ℤ) : (n : ℝ) ≠ (k : ℝ) + 1 / 2 := by
  intro h
  have e : (2 : ℤ) * (n : ℤ) = 2 * k + 1 := by
    exact_mod_cast (show (2 : ℝ) * (n : ℝ) = 2 * (k : ℝ) + 1 by linarith)
  omega

abbrev NoNaturalIsHalfIntegral := p037_l19

theorem p036_l17 :
    ∃ v : ℕ × Bool → ℝ,
      Function.Injective v ∧ (∀ k, v (k, false) = k) ∧ (∀ k, v (k, true) = (k : ℝ) + 1 / 2) ∧
      ∀ x, v (HalfGridStep x) = v x + 1 := by
  let v : ℕ × Bool → ℝ := fun x => (x.1 : ℝ) + if x.2 then 1 / 2 else 0
  have separate (n m : ℕ) : v (n, false) ≠ v (m, true) := by
    simpa [v] using p037_l19 n (m : ℤ)
  refine ⟨v, ?_, by simp [v], by simp [v], ?_⟩
  · rintro ⟨n, b⟩ ⟨m, c⟩ h
    cases b <;> cases c
    · simpa [v] using h
    · exact (separate n m h).elim
    · exact (separate m n h.symm).elim
    · simpa [v] using h
  · rintro ⟨n, b⟩
    cases b <;> simp [v, HalfGridStep, example_2_1_9_step] <;> ring

abbrev HalfGridCoordinates := p036_l17

theorem remark_2_1_10 :
    ∀ P ∈ ([Even, fun n => n = 3, fun n => (n + 1) ^ 2 = n ^ 2 + 2 * n + 1] :
      List (ℕ → Prop)), P 0 → (∀ n, P n → P n.succ) → ∀ n, P n :=
  fun P _ => axiom_2_5 P

abbrev InductionSchemaInstances := remark_2_1_10

theorem p038_l39 (n : ℕ) : (n : Cardinal.{0}) < Cardinal.aleph0 := by
  induction n with
  | zero => exact Cardinal.natCast_lt_aleph0
  | succ n ih =>
    rw [Nat.cast_succ]
    exact Cardinal.add_lt_aleph0 ih Cardinal.one_lt_aleph0

abbrev FiniteBySuccessorInduction := p038_l39

theorem remark_2_1_13 :
    Infinite ℕ ∧ (∀ n : ℕ, (n : Cardinal.{0}) < Cardinal.aleph0) ∧
    (∀ c : Cardinal.{0}, c < Cardinal.aleph0 → ∃ n : ℕ, c < n) := by
  refine ⟨inferInstance, p038_l39, ?_⟩
  intro c hc
  obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp hc
  exact ⟨n.succ, by exact_mod_cast Nat.lt_succ_self n⟩

abbrev FiniteNumeralsCofinalBelowInfinity := remark_2_1_13

private theorem outsideCounts {α : Type*} [AddMonoidWithOne α] (x : α)
    (hx : ∀ n : ℕ, (n : α) ≠ x) : ¬ p036_l27 (0 : α) (fun a => a + 1) := by
  intro h
  have gen : ∀ a : α, ∃ n : ℕ, (n : α) = a := by
    apply h (fun a => ∃ n : ℕ, (n : α) = a) ⟨0, Nat.cast_zero⟩
    rintro _ ⟨n, rfl⟩
    exact ⟨n.succ, Nat.cast_succ n⟩
  obtain ⟨n, hn⟩ := gen x
  exact hx n hn

theorem p039_l06 :
    (¬ p036_l27 (0 : Cardinal.{0}) (fun c => c + 1)) ∧
    (¬ p036_l27 (0 : Ordinal.{0}) (fun o => o + 1)) :=
  ⟨outsideCounts Cardinal.aleph0 (fun _ => Cardinal.natCast_lt_aleph0.ne),
   outsideCounts Ordinal.omega0 (fun n => (Ordinal.natCast_lt_omega0 n).ne)⟩

abbrev InfiniteCardinalAndOrdinalEscapeInduction := p039_l06

-- An infinite digit expansion in ℚ_[p] is not an infinite norm.
theorem p039_l06_expansion (p : ℕ) [hp : Fact p.Prime] :
    Tendsto (fun n : ℕ => ((p : ℚ_[p]) - 1) * ∑ i ∈ Finset.range n, (p : ℚ_[p]) ^ i)
      atTop (𝓝 (-1)) ∧
    ∀ n : ℕ, ((p : ℚ_[p]) - 1) * ∑ i ∈ Finset.range n, (p : ℚ_[p]) ^ i ≠ -1 := by
  constructor
  · have h := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))
    simpa only [mul_geom_sum, zero_sub] using h.sub_const 1
  · intro n
    rw [mul_geom_sum]
    have h : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    intro e
    apply pow_ne_zero n h
    simpa using congrArg (fun x : ℚ_[p] => x + 1) e

abbrev InfinitePadicExpansion := p039_l06_expansion

theorem p039_l06_padic (p : ℕ) [hp : Fact p.Prime] :
    (1 < ‖(p : ℚ_[p])⁻¹‖) ∧ ¬ p036_l27 (0 : ℚ_[p]) (fun x => x + 1) := by
  have h : 1 < ‖(p : ℚ_[p])⁻¹‖ := by
    rw [norm_inv, Padic.norm_p, inv_inv]
    exact_mod_cast hp.out.one_lt
  refine ⟨h, outsideCounts (p : ℚ_[p])⁻¹ ?_⟩
  intro n he
  have hn : ‖(n : ℚ_[p])‖ ≤ 1 := by simpa using (Padic.norm_int_le_one (p := p) (n : ℤ))
  rw [he] at hn
  exact h.not_ge hn

abbrev PadicEscapeFromCounting := p039_l06_padic

theorem remark_2_1_15 :
    Fintype.card (Fin 3) = 3 ∧ Fintype.card (Fin 5) = 5 ∧
    ∀ n : ℕ, (n : ℤ) ≠ -3 ∧ (n : ℚ) ≠ 1 / 3 ∧ (n : ℝ) ≠ Real.sqrt 2 ∧
      (n : ℂ) ≠ 3 + 4 * Complex.I := by
  refine ⟨Fintype.card_fin 3, p032_l18, fun n => ⟨by omega, ?_, (irrational_sqrt_two.ne_nat n).symm, ?_⟩⟩
  · intro h
    have e : 3 * n = 1 := by exact_mod_cast (show (3 : ℚ) * n = 1 by linarith)
    omega
  · intro h
    have e := congrArg Complex.im h
    norm_num [Complex.add_im, Complex.mul_I_im] at e

abbrev CountsAndNonCounts := remark_2_1_15

end Tao.Analysis1.Chapter02
