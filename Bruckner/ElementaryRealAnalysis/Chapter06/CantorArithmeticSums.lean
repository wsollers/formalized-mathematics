import Bruckner.ElementaryRealAnalysis.Chapter01.Decimals
import Bruckner.ElementaryRealAnalysis.Chapter06.CantorArithmetic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.Int.Interval
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Choose

/-! ## §6.5.2 · Exercises 6.5.7–9 and Note 156

All series start with denominator 3. In the explicit irrational the digit
in place `n + 1` is 2 exactly when `n` is a square (including zero).
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set Real
open scoped Pointwise

noncomputable section

theorem note_6_5_7 : ¬ {x ∈ cantorSet | Irrational x}.Countable := by
  intro hc
  have hd : (cantorSet \ range ((↑) : ℚ → ℝ)).Countable := hc
  exact p389_l38 (hd.of_sdiff (countable_range _))

abbrev UncountablyManyIrrationalCantorPoints := note_6_5_7

-- Sample the ternary remainders once per decimal period. Repetition gives
-- a common period. Keeping both 0 and the denominator covers a tail of twos.
private lemma rational_period (d : ℕ → Fin 3) (hd : ∀ i, d i ≠ 1)
    (q : ℚ) (hq : (q : ℝ) = ofDigits d) :
    ∃ a p : ℕ, 0 < p ∧ (∀ i : ℕ, d (a + i) = d (a + i + p)) ∧
      ∀ i : ℕ, digits (Int.fract (q : ℝ)) 10 (a + i) =
        digits (Int.fract (q : ℝ)) 10 (a + i + p) := by
  let u (n i : ℕ) := d (n + i)
  have hden : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have int_tail (n : ℕ) : ∃ z : ℤ, (z : ℝ) = ofDigits (u n) * q.den := by
    induction n with
    | zero =>
      refine ⟨q.num, ?_⟩
      have hu : u 0 = d := by funext i; simp [u]
      rw [hu, ← hq, Rat.cast_def, div_mul_cancel₀ _ hden.ne']
    | succ n ih =>
      obtain ⟨z, hz⟩ := ih
      have ht : (fun i => u n (i + 1)) = u (n + 1) := by
        funext i
        unfold u
        rw [show n + (i + 1) = n + 1 + i by omega]
      rw [ternaryHeadValue (u n), ht] at hz
      refine ⟨3 * z - (u n 0).val * (q.den : ℤ), ?_⟩
      push_cast
      rw [hz]
      ring
  have bounded (n : ℕ) : ∃ z : Icc (0 : ℤ) (q.den : ℤ),
      (z.val : ℝ) = ofDigits (u n) * q.den := by
    obtain ⟨z, hz⟩ := int_tail n
    have hl : (0 : ℝ) ≤ z := by
      rw [hz]
      exact mul_nonneg (ofDigits_nonneg _) hden.le
    have hr : (z : ℝ) ≤ q.den := by
      rw [hz]
      exact mul_le_of_le_one_left hden.le (ofDigits_le_one _)
    exact ⟨⟨z, ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩⟩, hz⟩
  choose state hs using bounded
  obtain ⟨m, p, hp, hrep⟩ := Chapter01.p027_l24 q
  let v := digits (Int.fract (q : ℝ)) 10
  have hdec (k i : ℕ) : v (m + k * p + i) = v (m + i) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, show m + (k * p + p) + i = m + (k * p + i) + p by omega]
      exact (hrep (k * p + i)).symm.trans (by rw [← Nat.add_assoc]; exact ih)
  obtain ⟨j, k, hjk, he⟩ : ∃ j k : ℕ, j < k ∧ state (m + j * p) = state (m + k * p) := by
    obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun i => state (m + i * p))
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, he⟩
    · exact ⟨j, i, h, he.symm⟩
  let a := m + j * p
  let b := m + k * p
  have hab : a < b := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hjk hp) m
  change state a = state b at he
  have eq : ofDigits (u a) = ofDigits (u b) := by
    apply mul_right_cancel₀ hden.ne'
    rw [← hs a, ← hs b, he]
  have hu := ofDigits_zero_two_sequence_unique (a := u a) (b := u b)
    (fun i => hd _) (fun i => hd _) eq
  refine ⟨a, b - a, by omega, fun i => ?_, fun i => ?_⟩
  · rw [show a + i + (b - a) = b + i by omega]
    exact congrFun hu i
  · rw [show a + i + (b - a) = b + i by omega]
    exact (hdec j i).trans (hdec k i).symm

def squareTernaryDigit (n : ℕ) : Fin 3 := by
  classical
  exact if ∃ k : ℕ, n = k ^ 2 then 2 else 0

abbrev SquareTernaryDigit := squareTernaryDigit

private lemma squares_aperiodic :
    ¬ ∃ a p : ℕ, 0 < p ∧ ∀ i : ℕ,
      SquareTernaryDigit (a + i) = SquareTernaryDigit (a + i + p) := by
  rintro ⟨a, p, hp, h⟩
  let k := a + p + 1
  have hak : a ≤ k ^ 2 := by
    have h₁ : a < k := by unfold k; omega
    exact h₁.le.trans (Nat.le_self_pow two_ne_zero k)
  have hk : p < k := by unfold k; omega
  have hn : ¬ ∃ j : ℕ, k ^ 2 + p = j ^ 2 := by
    rintro ⟨j, hj⟩
    rcases le_or_gt j k with hle | hgt
    · nlinarith [Nat.pow_le_pow_left hle 2]
    · nlinarith [Nat.pow_le_pow_left (show k + 1 ≤ j by omega) 2]
  specialize h (k ^ 2 - a)
  rw [Nat.add_sub_of_le hak] at h
  have hy : ∃ j : ℕ, k ^ 2 = j ^ 2 := ⟨k, rfl⟩
  unfold SquareTernaryDigit squareTernaryDigit at h
  rw [if_pos hy, if_neg hn] at h
  exact (by decide : (2 : Fin 3) ≠ 0) h

theorem exercise_6_5_7 :
    ofDigits SquareTernaryDigit ∈ cantorSet ∧ Irrational (ofDigits SquareTernaryDigit) := by
  have hd (n : ℕ) : SquareTernaryDigit n ≠ 1 := by
    unfold SquareTernaryDigit squareTernaryDigit
    split <;> decide
  refine ⟨ofDigits_zero_two_sequence_mem_cantorSet hd, ?_⟩
  rintro ⟨q, hq⟩
  obtain ⟨a, p, hp, h, _⟩ := rational_period _ hd q hq
  exact squares_aperiodic ⟨a, p, hp, h⟩

abbrev ExplicitIrrationalWithTwosAtSquareOffsets := exercise_6_5_7

private lemma ternary_sum (a : ℕ → Fin 3) :
    HasSum (fun i => ((a i).val : ℝ) / 3 ^ (i + 1)) (ofDigits a) := by
  simp only [div_eq_mul_inv]
  change HasSum (ofDigitsTerm a) (ofDigits a)
  exact
    (summable_ofDigitsTerm (digits := a)).hasSum

theorem exercise_6_5_8 :
    cantorSet = {x ∈ Icc (0 : ℝ) 1 | ∃ a : ℕ → Fin 3, (∀ i, a i = 0 ∨ a i = 2) ∧
      HasSum (fun i => ((a i).val : ℝ) / 3 ^ (i + 1)) x} := by
  rw [p389_l35]
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨ofDigits_nonneg a, ofDigits_le_one a⟩, a, ha, ternary_sum a⟩
  · rintro ⟨_, a, ha, hs⟩
    exact ⟨a, ha, (ternary_sum a).unique hs⟩

abbrev CantorSetAsZeroTwoTernarySeries := exercise_6_5_8

def p391_l04 : Set ℝ :=
  {x ∈ Icc (0 : ℝ) 1 | ∃ d : ℕ → Fin 3, (∀ i, d i = 0 ∨ d i = 1) ∧
    HasSum (fun i => ((d i).val : ℝ) / 3 ^ (i + 1)) x}

abbrev ZeroOneTernarySeries := p391_l04

private lemma mem_D (x : ℝ) :
    x ∈ ZeroOneTernarySeries ↔ ∃ d : ℕ → Fin 3, (∀ i, d i = 0 ∨ d i = 1) ∧
      ofDigits d = x := by
  constructor
  · rintro ⟨_, d, hd, hs⟩
    exact ⟨d, hd, (ternary_sum d).unique hs⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨⟨ofDigits_nonneg d, ofDigits_le_one d⟩, d, hd, ternary_sum d⟩

private lemma add_digits (a b c : ℕ → Fin 3)
    (h : ∀ i, (a i).val + (b i).val = (c i).val) :
    ofDigits a + ofDigits b = ofDigits c := by
  apply HasSum.unique ((ternary_sum a).add (ternary_sum b))
  change HasSum (fun i => ((a i).val : ℝ) / 3 ^ (i + 1) +
    ((b i).val : ℝ) / 3 ^ (i + 1)) (ofDigits c)
  have he : (fun i => ((a i).val : ℝ) / 3 ^ (i + 1) + ((b i).val : ℝ) / 3 ^ (i + 1)) =
      (fun i => ((c i).val : ℝ) / 3 ^ (i + 1)) := by
    funext i
    rw [← add_div, ← Nat.cast_add, h i]
  rw [he]
  exact ternary_sum c

theorem exercise_6_5_9_a :
    ZeroOneTernarySeries + ZeroOneTernarySeries = Icc (0 : ℝ) 1 := by
  ext z
  rw [Set.mem_add]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (mem_D x).mp hx
    obtain ⟨b, hb, rfl⟩ := (mem_D y).mp hy
    have h (i : ℕ) : (a i).val + (b i).val < 3 := by
      rcases ha i with h₁ | h₁ <;> rcases hb i with h₂ | h₂ <;> rw [h₁, h₂] <;> decide
    let c (i : ℕ) : Fin 3 := ⟨_, h i⟩
    rw [add_digits a b c (fun _ => rfl)]
    exact ⟨ofDigits_nonneg c, ofDigits_le_one c⟩
  · intro hz
    obtain ⟨c, rfl, _⟩ := p389_l09 z hz
    let a (i : ℕ) : Fin 3 := if c i = 0 then 0 else 1
    let b (i : ℕ) : Fin 3 := if c i = 2 then 1 else 0
    refine ⟨_, (mem_D _).mpr ⟨a, fun i => ?_, rfl⟩, _,
      (mem_D _).mpr ⟨b, fun i => ?_, rfl⟩, add_digits a b c ?_⟩
    · unfold a
      split <;> simp
    · unfold b
      split <;> simp
    · intro i
      exact (show ∀ t : Fin 3, (if t = 0 then (0 : Fin 3) else 1).val +
        (if t = 2 then (1 : Fin 3) else 0).val = t.val by decide) (c i)

abbrev SumOfTwoZeroOneTernarySets := exercise_6_5_9_a

private lemma twice_D : cantorSet = (fun x : ℝ => x + x) '' ZeroOneTernarySeries := by
  ext z
  rw [p389_l35]
  constructor
  · rintro ⟨c, hc, rfl⟩
    let a (i : ℕ) : Fin 3 := if c i = 0 then 0 else 1
    refine ⟨_, (mem_D _).mpr ⟨a, fun i => ?_, rfl⟩, add_digits a a c ?_⟩
    · unfold a
      split <;> simp
    · intro i
      rcases hc i with h | h <;> norm_num [a, h, show (2 : Fin 3) ≠ 0 by decide]
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (mem_D x).mp hx
    let c (i : ℕ) : Fin 3 := if a i = 0 then 0 else 2
    refine ⟨c, fun i => ?_, (add_digits a a c ?_).symm⟩
    · unfold c
      split <;> simp
    · intro i
      rcases ha i with h | h <;> norm_num [c, h]

theorem exercise_6_5_9_b : cantorSet + cantorSet = Icc (0 : ℝ) 2 := by
  ext z
  rw [Set.mem_add]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    obtain ⟨hx₀, hx₁⟩ := cantorSet_subset_unitInterval hx
    obtain ⟨hy₀, hy₁⟩ := cantorSet_subset_unitInterval hy
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hl, hr⟩
    have hz : z / 2 ∈ ZeroOneTernarySeries + ZeroOneTernarySeries := by
      rw [exercise_6_5_9_a]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨x, hx, y, hy, h⟩ := Set.mem_add.mp hz
    rw [twice_D]
    exact ⟨x + x, ⟨x, hx, rfl⟩, y + y, ⟨y, hy, rfl⟩, by linarith⟩

abbrev TernaryCantorSumFillsDoubledUnitInterval := exercise_6_5_9_b

end

end Bruckner.ElementaryRealAnalysis.Chapter06
