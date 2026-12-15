import Zorich.MathematicalAnalysis1.AppendixD.Summation

namespace Zorich.MathematicalAnalysis1.AppendixD
noncomputable section
open Finset intervalIntegral Filter
open scoped Topology

def powers (n : ℕ) : Jet := fun i x => (n.descFactorial i : ℝ) * x^(n-i)

lemma power_ladder (n : ℕ) (a b : ℝ) : Ladder (powers n) (n+1) a b := by
  intro i hi
  refine ⟨by unfold powers; fun_prop, by unfold powers; fun_prop, fun x _ => ?_⟩
  convert! (hasDerivAt_pow (n-i) x).const_mul (n.descFactorial i : ℝ) using 1
  rw [powers, Nat.descFactorial_succ, Nat.cast_mul, Nat.sub_sub]; ring

lemma power_coeff (n i : ℕ) :
    B (i+1) * (n.descFactorial i : ℝ) =
      1 / (n+1 : ℝ) * ((n+1).choose (i+1) : ℝ) * bernoulli (i+1) := by
  have e := Nat.descFactorial_eq_factorial_mul_choose (n+1) (i+1)
  rw [Nat.succ_descFactorial_succ] at e
  have h := congrArg (fun j : ℕ => (j : ℝ)) e
  push_cast at h
  unfold B
  field_simp
  linear_combination (bernoulli (i+1) : ℝ) * h

theorem problem_d_6_6_a (n : ℕ) {a b : ℤ} (hab : a ≤ b) :
    (∑ j ∈ Finset.Ico a b, (j : ℝ)^n) =
      1 / (n+1 : ℝ) * ∑ k ∈ range (n+2), ((n+1).choose k : ℝ) *
        bernoulli k * ((b : ℝ)^(n+1-k) - (a : ℝ)^(n+1-k)) := by
  have h := problem_d_5_5 hab (Nat.succ_pos n) (power_ladder n _ _)
  have hz : powers n (n+1) = 0 := by
    ext x; simp [powers, Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_self n)]
  have h₀ : powers n 0 = fun x => x^n := by ext x; simp [powers]
  simp only [residue, hz, h₀, Pi.zero_apply, mul_zero, integral_zero, add_zero] at h
  rw [h, integral_pow]
  conv_rhs => rw [sum_range_succ', mul_add, add_comm, mul_sum]
  rw [correction]
  congr 1
  · simp; ring
  refine sum_congr rfl fun i _ => ?_
  simp only [powers, Nat.add_sub_add_right, ← mul_sub, ← mul_assoc, power_coeff]
  <;> ring
abbrev IntegerPowerSumsByParts := @problem_d_6_6_a

theorem p595_l74_obstruction :
    (∑ j ∈ range 1, (j : ℚ)^(2-1 : ℕ)) ≠
      1 / (2 : ℚ) * ∑ k ∈ range 3, (Nat.choose 2 k : ℚ) * bernoulli k * 1^(2-k) := by
  norm_num [sum_range_succ, Nat.choose]
abbrev ExtraConstantInPowerSum := @p595_l74_obstruction

theorem p595_l74_corrected (n b : ℕ) :
    (∑ j ∈ range b, (j : ℝ)^n) = 1 / (n+1 : ℝ) *
      ∑ k ∈ range (n+1), ((n+1).choose k : ℝ) * bernoulli k * (b : ℝ)^(n+1-k) := by
  have h := problem_d_6_6_a n (show (0 : ℤ) ≤ b by simp)
  have e := sum_cells 0 b (fun x => x^n)
  simp only [Int.cast_zero, zero_add] at e
  rw [e, h]
  push_cast
  rw [sum_range_succ, Nat.sub_self, pow_zero, pow_zero, sub_self, mul_zero, add_zero]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [zero_pow (by have := mem_range.mp hk; omega : n+1-k ≠ 0), sub_zero]
abbrev RemoveConstantAtLowerEndpoint := @p595_l74_corrected

def edge (f : Jet) (m : ℕ) (x : ℝ) :=
  ∑ i ∈ range m, B (2*i+2) * f (2*i+1) x

lemma edge_step (f : Jet) (m : ℕ) (x : ℝ) :
    edge f (m+1) x = edge f m x + B (2*m+2)*f (2*m+1) x := sum_range_succ _ _

lemma corr_even (f : Jet) (m : ℕ) (a b : ℝ) :
    correction f (2*m+1) a b =
      (f 0 a - f 0 b)/2 + edge f m b - edge f m a := by
  induction m with
  | zero => norm_num [correction, edge, B]; ring
  | succ m ih =>
    have z : B (2*m+3) = 0 := by
      simp [B, bernoulli_eq_zero_of_odd (show Odd (2*m+3) from ⟨m+1, by omega⟩) (by omega)]
    rw [show 2*(m+1)+1 = 2*m+1+1+1 by omega, correction, sum_range_succ,
      sum_range_succ, ← correction, ih, edge_step, edge_step, z]
    ring

theorem problem_d_6_6_b {a b : ℤ} (hab : a ≤ b) (f : Jet) (m : ℕ)
    (h : Ladder f (2*m+1) a b) :
    (∑ j ∈ Finset.Icc a b, f 0 j) = (∫ x in (a : ℝ)..b, f 0 x) +
      (f 0 a + f 0 b)/2 + edge f m b - edge f m a + residue f (2*m+1) a b := by
  rw [show Finset.Icc a b = insert b (Finset.Ico a b) by
    ext j; simp only [mem_insert, mem_Icc, mem_Ico]; omega,
    sum_insert (by simp), problem_d_5_5 hab (by omega : 0 < 2*m+1) h, corr_even]
  ring
abbrev InclusiveEvenExpansion := @problem_d_6_6_b

-- Symmetric exhaustion, without asserting either separate tail converges.
theorem p596_l24 (f : Jet) (m : ℕ) (S I : ℝ)
    (h : ∀ n : ℕ, Ladder f (2*m+1) (-n) n)
    (i : Tendsto (fun n : ℕ => ∫ x in -(n : ℝ)..n, f 0 x) atTop (𝓝 I))
    (a : Tendsto (fun n : ℕ => (f 0 (-n) + f 0 n)/2 + edge f m n - edge f m (-n))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.Icc (-(n : ℤ)) n, f 0 j) atTop (𝓝 S) ↔
    Tendsto (fun n : ℕ => residue f (2*m+1) (-n) n) atTop (𝓝 (S-I)) := by
  have e (n : ℕ) := problem_d_6_6_b (show -(n : ℤ) ≤ n by omega) f m
    (by push_cast; exact h n)
  push_cast at e
  constructor
  · intro s
    have l := (s.sub i).sub a
    rw [sub_zero] at l
    exact l.congr fun n => by first | linarith [e n] | simp only [Pi.add_apply,Pi.sub_apply] <;> linarith [e n]
  intro r
  have l := (i.add a).add r
  rw [add_zero, show I + (S-I) = S by ring] at l
  exact l.congr fun n => by first | linarith [e n] | simp only [Pi.add_apply,Pi.sub_apply] <;> linarith [e n]
abbrev SymmetricWholeLineRemainder := @p596_l24

end
end Zorich.MathematicalAnalysis1.AppendixD
