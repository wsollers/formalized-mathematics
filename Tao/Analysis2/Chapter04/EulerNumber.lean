import Tao.Analysis2.Chapter04.ExponentialLaws
import Tao.Analysis2.Chapter04.ExponentialSeries
import Mathlib.NumberTheory.Real.Irrational

/-! Definition 4.5.3 and Exercise 4.5.2 (PDF 93–94). Compare the tail
of Euler's series with a geometric series, then clear denominators. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Tao.Analysis1.Chapter07 Tao.Analysis1.Chapter08

def definition_4_5_3 := seriesExp 1

abbrev eulerNumber := definition_4_5_3

theorem definition_4_5_3_sum : SumsTo reciprocalFactorial eulerNumber := by
  have he : expTerms 1 = reciprocalFactorial := by
    funext n
    simp [expTerms,reciprocalFactorial]
  rw [← he]
  exact exponentialSum 1

abbrev EulerNumberSeries := definition_4_5_3_sum

theorem reciprocalFactorialSummable : Summable reciprocalFactorial := by
  have he : expTerms 1 = reciprocalFactorial := by
    funext n
    simp [expTerms,reciprocalFactorial]
  rw [← he]
  exact (AbsoluteSummabilityBridge _).mp (exponentialAbsolute 1)

theorem exercise_4_5_2_hint {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    2^(k+1) * n.factorial < (n+(k+1)).factorial := by
  induction k with
  | zero =>
    change 2^1 * n.factorial < (n+1).factorial
    rw [pow_one,Nat.factorial_succ]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.factorial_pos n)
  | succ k ih =>
    rw [← Nat.add_assoc,Nat.factorial_succ,pow_succ,show
      2^(k+1) * 2 * n.factorial = 2 * (2^(k+1) * n.factorial) by ring]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ih (by decide : 0 < 2))
      (Nat.mul_le_mul_right _ (by omega))

abbrev FactorialTailGrowth := @exercise_4_5_2_hint

theorem exercise_4_5_2_tail {n : ℕ} (hn : 3 ≤ n) :
    0 < (∑' k, reciprocalFactorial (k+(n+1))) ∧
    (∑' k, reciprocalFactorial (k+(n+1))) < reciprocalFactorial n := by
  have hs := (summable_nat_add_iff (n+1)).mpr reciprocalFactorialSummable
  have hp (k : ℕ) : 0 < reciprocalFactorial (k+(n+1)) := by
    unfold reciprocalFactorial
    positivity
  have hlt (k : ℕ) : reciprocalFactorial (k+(n+1)) <
      (1/2:ℝ)^k * ((1/2:ℝ) * reciprocalFactorial n) := by
    rw [reciprocalFactorial,reciprocalFactorial,← mul_assoc,← pow_succ,div_pow,one_pow,
      div_mul_div_comm,one_mul,show k+(n+1)=n+(k+1) by omega]
    exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast exercise_4_5_2_hint hn k)
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_right ((1/2:ℝ) * reciprocalFactorial n)
  refine ⟨hs.tsum_pos (fun k => (hp k).le) 0 (hp _),?_⟩
  have hb := hs.tsum_lt_tsum (fun k => (hlt k).le) (hlt 0) hg.summable
  rw [hg.tsum_eq] at hb
  exact hb.trans_eq (by ring)

abbrev ReciprocalFactorialTail := @exercise_4_5_2_tail

theorem scaledEulerPrefix (n : ℕ) :
    ∃ z : ℤ, (n.factorial:ℝ) * Prefix reciprocalFactorial (n+1) = z := by
  refine ⟨∑ k ∈ Finset.range (n+1), ((n.factorial / k.factorial : ℕ):ℤ),?_⟩
  rw [Prefix,definition_7_2_2_prefix,Finset.mul_sum,Int.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hd := Nat.factorial_dvd_factorial (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  rw [Int.cast_natCast,Nat.cast_div hd (by positivity),reciprocalFactorial,mul_one_div]

theorem exercise_4_5_2_noninteger {n : ℕ} (hn : 3 ≤ n) (z : ℤ) :
    (n.factorial:ℝ) * eulerNumber ≠ z := by
  obtain ⟨u,hu⟩ := scaledEulerPrefix n
  have he := remark_7_2_3 reciprocalFactorialSummable.hasSum.tendsto_sum_nat
    definition_4_5_3_sum
  rw [← reciprocalFactorialSummable.sum_add_tsum_nat_add (n+1)] at he
  obtain ⟨hp,hb⟩ := exercise_4_5_2_tail hn
  have hpos : 0 < (n.factorial:ℝ) := by positivity
  rw [reciprocalFactorial,lt_div_iff₀ hpos] at hb
  unfold Prefix definition_7_2_2_prefix at hu
  intro hz
  rw [← he,mul_add,hu] at hz
  have h₁ : (u:ℝ) < z := by linarith [mul_pos hpos hp]
  have h₂ : (z:ℝ) < u + 1 := by linarith
  have h₃ : u < z := by exact_mod_cast h₁
  have h₄ : z < u + 1 := by exact_mod_cast h₂
  omega

abbrev FactorialMultipleNonintegral := @exercise_4_5_2_noninteger

theorem exercise_4_5_2 : Irrational eulerNumber := by
  rintro ⟨q,hq⟩
  let n := q.den + 3
  have hd : q.den ∣ n.factorial := Nat.dvd_factorial q.den_pos (by unfold n; omega)
  obtain ⟨k,hk⟩ := hd
  apply exercise_4_5_2_noninteger (n := n) (by unfold n; omega) (k*q.num)
  have he : (q.num:ℝ) / q.den = q := by exact_mod_cast Rat.num_div_den q
  have hp : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  rw [hk,← hq,← he,Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
  field_simp

abbrev EulerNumberIrrational := exercise_4_5_2

end

end Tao.Analysis2.Chapter04
