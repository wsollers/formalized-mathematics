import Bartle.RealAnalysis.Chapter03.FirstTerms
import Mathlib.Topology.Algebra.Order.Floor

namespace Bartle.RealAnalysis.Chapter03
noncomputable section
open Filter Topology

-- 71:29-38 QuadraticBinomialBound
theorem p071_l29 {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    1+n*x+n*((n:ℝ)-1)*x^2/2 ≤ (1+x)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (1+x) n]; push_cast
    obtain h|h := Nat.eq_zero_or_pos n
    · subst n; norm_num
    have hn : (1:ℝ) ≤ n := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+x by linarith),
      mul_nonneg (show 0 ≤ (n:ℝ)*(n-1) by exact mul_nonneg (by positivity) (by linarith))
        (pow_nonneg hx 3)]

-- 375:5-6 WeightedGeometricBound
theorem hint_3_1_13 {a : ℝ} (ha : 0 < a) (n : ℕ) (hn : 1 < n) :
    0 < n*(1/(1+a))^n ∧ n*(1/(1+a))^n ≤ 2/(((n:ℝ)-1)*a^2) := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)-1 := by linarith
  refine ⟨by positivity,?_⟩
  rw [div_pow,one_pow]
  field_simp
  nlinarith [p071_l29 ha.le n,mul_pos (by positivity : (0:ℝ) < n) ha]

-- 72:74-75 WeightedGeometricDecay
theorem exercise_3_1_13 {b : ℝ} (hb : 0 < b) (hb' : b < 1) : Lim (fun n => n*b^n) 0 := by
  let a := 1/b-1
  have h : 0 < a := by unfold a; rw [sub_pos,lt_div_iff₀ hb]; simpa
  have e : 1/(1+a) = b := by unfold a; field_simp; ring
  apply (theorem_3_1_9 1).mp
  apply smallError (exercise_3_1_4 (2/a^2))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have t := hint_3_1_13 h (n+1) (by omega)
  rw [e] at t
  simp only [definition_3_1_8,sub_zero,abs_of_pos t.1]
  refine t.2.trans_eq ?_
  push_cast; field_simp [show (n:ℝ) ≠ 0 by positivity] <;> ring

-- 72:77-77 DoubledIndexRoots
theorem exercise_3_1_14 : Lim (fun n => (2*(n:ℝ))^(1/(n:ℝ))) 1 := by
  simpa [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg _)] using
    (example_3_1_11_c (by norm_num : (0:ℝ) < 2)).mul example_3_1_11_d

-- 375:7-7 FactorialHintEquality
theorem hint_3_1_15_counterexample :
    (4:ℝ)^2/Nat.factorial 4 = 4/((4-2)*(4-1)) := by norm_num [Nat.factorial]

-- 375:7-7 FactorialHintWeakBound
theorem hint_3_1_15_corrected (n : ℕ) (h : 3 < n) :
    0 < (n:ℝ)^2/n.factorial ∧ (n:ℝ)^2/n.factorial ≤ n/(((n:ℝ)-2)*(n-1)) ∧
    (n:ℝ)/((n-2)*(n-1)) < 1/(n-3) := by
  have q : (3:ℝ) < n := by exact_mod_cast h
  have a : 0 < (n:ℝ)-2 := by linarith
  have b : 0 < (n:ℝ)-1 := by linarith
  have c : 0 < (n:ℝ)-3 := by linarith
  have e : n*(n-1)*(n-2) ≤ n.factorial := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
    rw [Nat.add_comm 3]
    simp only [Nat.factorial_succ,show k+3-1 = k+2 by omega,show k+3-2 = k+1 by omega]
    simpa [mul_assoc] using Nat.le_mul_of_pos_right ((k+3)*(k+2)*(k+1)) (Nat.factorial_pos k)
  have r : (n:ℝ)*(n-1)*(n-2) ≤ n.factorial := by
    simpa [Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_sub (show 2 ≤ n by omega)] using
      (Nat.cast_le (α := ℝ)).mpr e
  refine ⟨by positivity, (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α := ℝ) n)]
  · field_simp; nlinarith

-- 72:78-78 SquareOverFactorial
theorem exercise_3_1_15 : Lim (fun n => (n:ℝ)^2/n.factorial) 0 := by
  apply (theorem_3_1_9 3).mp
  apply smallError example_3_1_6_a
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨p,h,g⟩ := hint_3_1_15_corrected (n+3) (by omega)
  simp only [definition_3_1_8,sub_zero,abs_of_pos p]
  simpa using (h.trans g.le)

-- 72:79-79 FactorialGeometricMajorant
theorem hint_3_1_16 (n : ℕ) (h : 3 ≤ n) :
    0 < (2:ℝ)^n/n.factorial ∧ (2:ℝ)^n/n.factorial ≤ 2*(2/3)^(n-2) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
  have e : (2:ℝ)*3^k ≤ (Nat.factorial (2+k) : ℝ) := by
    exact_mod_cast (show 2*3^k ≤ Nat.factorial (2+k) from Nat.factorial_mul_pow_le_factorial (m := 2) (n := k))
  rw [Nat.add_sub_cancel_left,pow_add,div_pow]
  exact ⟨by positivity,by field_simp; linarith⟩

-- 72:79-79 TwoPowerOverFactorial
theorem exercise_3_1_16 : Lim (fun n => (2:ℝ)^n/n.factorial) 0 :=
  FloorSemiring.tendsto_pow_div_factorial_atTop _

abbrev QuadraticBinomialBound := @p071_l29
abbrev WeightedGeometricBound := @hint_3_1_13
abbrev WeightedGeometricDecay := @exercise_3_1_13
abbrev DoubledIndexRoots := @exercise_3_1_14
abbrev FactorialHintEquality := @hint_3_1_15_counterexample
abbrev FactorialHintWeakBound := @hint_3_1_15_corrected
abbrev SquareOverFactorial := @exercise_3_1_15
abbrev FactorialGeometricMajorant := @hint_3_1_16
abbrev TwoPowerOverFactorial := @exercise_3_1_16

end
end Bartle.RealAnalysis.Chapter03
