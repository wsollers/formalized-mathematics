import Bartle.RealAnalysis.Chapter01.Induction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! §1.2. Index `i` in `range n` contributes term number `i+1`. -/

namespace Bartle.RealAnalysis.Chapter01

open Finset

private theorem sum_rule (a F : ℕ → ℝ) (h : a 0 = F 1)
    (step : ∀ k : ℕ, 1 ≤ k → F k + a k = F (k+1)) :
    ∀ n : ℕ, 1 ≤ n → ∑ i ∈ range n, a i = F n := by
  apply p025_l10
  · simpa only [sum_range_one] using h
  · intro k hk ih
    rw [sum_range_succ, ih, step k hk]

theorem example_1_2_4_a (n : ℕ) (hn : 1 ≤ n) :
    (∑ i ∈ range n, ((i : ℝ)+1)) = (n : ℝ)*(n+1)/2 := by
  refine sum_rule (fun i => (i : ℝ)+1) (fun k => (k : ℝ)*(k+1)/2) (by norm_num) ?_ n hn
  intro k _
  push_cast
  ring

theorem example_1_2_4_b (n : ℕ) (hn : 1 ≤ n) :
    (∑ i ∈ range n, ((i : ℝ)+1)^2) = (n : ℝ)*(n+1)*(2*n+1)/6 := by
  refine sum_rule (fun i => ((i : ℝ)+1)^2) (fun k => (k : ℝ)*(k+1)*(2*k+1)/6)
    (by norm_num) ?_ n hn
  intro k _
  push_cast
  ring

theorem example_1_2_4_f (r : ℝ) (hr : r ≠ 1) :
    ∀ n : ℕ, 1 ≤ n → (∑ i ∈ range (n+1), r^i) = (1-r^(n+1))/(1-r) := by
  have h := sub_ne_zero.mpr hr.symm
  apply p025_l10
  · rw [sum_range_succ, sum_range_one, eq_div_iff h]
    ring
  · intro k _ ih
    rw [sum_range_succ _ (k+1), ih, eq_div_iff h, add_mul, div_mul_cancel₀ _ h,
      pow_succ r (k+1)]
    ring

theorem p027_l14 (r : ℝ) (hr : r ≠ 1) (n : ℕ) (_hn : 1 ≤ n) :
    let S := ∑ i ∈ range (n+1), r^i
    r*S = ∑ i ∈ range (n+1), r^(i+1) ∧ (1-r)*S = 1-r^(n+1) ∧
      S = (1-r^(n+1))/(1-r) := by
  intro S
  have hs : r*S = ∑ i ∈ range (n+1), r^(i+1) := by
    unfold S
    rw [mul_sum]
    exact sum_congr rfl fun i _ => (pow_succ' r i).symm
  have hshift := sum_range_succ' (fun i => r^i) (n+1)
  rw [sum_range_succ _ (n+1),pow_zero] at hshift
  have e : (1-r)*S = 1-r^(n+1) := by
    rw [sub_mul,one_mul,hs]
    unfold S
    linarith
  exact ⟨hs,e,(eq_div_iff (sub_ne_zero.mpr hr.symm)).mpr ((mul_comm _ _).trans e)⟩

theorem hint_1_2_1 (k : ℕ) :
    (1 : ℝ)/(1*2) = 1/(1+1) ∧
    (k : ℝ)/(k+1) + 1/((k+1)*(k+2)) = (k+1)/(k+2) := by
  refine ⟨by norm_num,?_⟩
  field_simp
  <;> ring

theorem exercise_1_2_1 (n : ℕ) (hn : 1 ≤ n) :
    (∑ i ∈ range n, 1/(((i : ℝ)+1)*(i+2))) = (n : ℝ)/(n+1) := by
  refine sum_rule (fun i => 1/(((i : ℝ)+1)*(i+2))) (fun k => (k : ℝ)/(k+1))
    (by norm_num) ?_ n hn
  intro k _
  push_cast
  simpa only [add_assoc,one_add_one_eq_two] using (hint_1_2_1 k).2

theorem hint_1_2_2 (k : ℝ) :
    (k*(k+1)/2)^2 + (k+1)^3 = ((k+1)*(k+2)/2)^2 := by ring

theorem exercise_1_2_2 (n : ℕ) (hn : 1 ≤ n) :
    (∑ i ∈ range n, ((i : ℝ)+1)^3) = ((n : ℝ)*(n+1)/2)^2 := by
  refine sum_rule (fun i => ((i : ℝ)+1)^3) (fun k => ((k : ℝ)*(k+1)/2)^2)
    (by norm_num) ?_ n hn
  intro k _
  push_cast
  simpa only [add_assoc,one_add_one_eq_two] using hint_1_2_2 k

theorem exercise_1_2_3 (n : ℕ) (hn : 1 ≤ n) :
    (∑ i ∈ range n, (8*((i : ℝ)+1)-5)) = 4*(n : ℝ)^2-n := by
  refine sum_rule (fun i => 8*((i : ℝ)+1)-5) (fun k => 4*(k : ℝ)^2-k)
    (by norm_num) ?_ n hn
  intro k _
  push_cast
  ring

theorem hint_1_2_4 (k : ℝ) :
    (4*k^3-k)/3 + (2*k+1)^2 = (4*(k+1)^3-(k+1))/3 := by ring

theorem exercise_1_2_4 (n : ℕ) (hn : 1 ≤ n) :
    (∑ i ∈ range n, (2*(i : ℝ)+1)^2) = (4*(n : ℝ)^3-n)/3 := by
  refine sum_rule (fun i => (2*(i : ℝ)+1)^2) (fun k => (4*(k : ℝ)^3-k)/3)
    (by norm_num) ?_ n hn
  intro k _
  push_cast
  exact hint_1_2_4 k

theorem exercise_1_2_5 (n : ℕ) (hn : 1 ≤ n) :
    (∑ i ∈ range n, (-1 : ℝ)^i * ((i : ℝ)+1)^2) = (-1 : ℝ)^(n+1)*n*((n : ℝ)+1)/2 := by
  refine sum_rule (fun i => (-1 : ℝ)^i * ((i : ℝ)+1)^2) (fun k => (-1 : ℝ)^(k+1)*k*((k : ℝ)+1)/2)
    (by norm_num) ?_ n hn
  intro k _
  push_cast
  rw [pow_succ (-1 : ℝ) (k+1),pow_succ (-1 : ℝ) k]
  ring

theorem exercise_1_2_10 (n : ℕ) (hn : 1 ≤ n) :
    (∑ i ∈ range n, 1/((2*(i : ℝ)+1)*(2*i+3))) = (n : ℝ)/(2*n+1) := by
  refine sum_rule (fun i => 1/((2*(i : ℝ)+1)*(2*i+3))) (fun k => (k : ℝ)/(2*k+1))
    (by norm_num) ?_ n hn
  intro k _
  push_cast
  field_simp
  <;> ring

theorem exercise_1_2_11 : ∀ n : ℕ, 1 ≤ n → (∑ i ∈ range n, (2*i+1)) = n^2 := by
  apply p025_l10
  · norm_num
  · intro k _ ih
    rw [sum_range_succ, ih]
    ring

abbrev TriangularSum := @example_1_2_4_a
abbrev SumOfSquares := @example_1_2_4_b
abbrev GeometricInduction := @example_1_2_4_f
abbrev GeometricCancellation := @p027_l14
abbrev ConsecutiveDenominatorStep := @hint_1_2_1
abbrev ReciprocalProducts := @exercise_1_2_1
abbrev CubeSumStep := @hint_1_2_2
abbrev CubeSum := @exercise_1_2_2
abbrev StepEightSum := @exercise_1_2_3
abbrev OddSquareStep := @hint_1_2_4
abbrev OddSquareSum := @exercise_1_2_4
abbrev AlternatingSquares := @exercise_1_2_5
abbrev OddReciprocalProducts := @exercise_1_2_10
abbrev OddSum := @exercise_1_2_11

end Bartle.RealAnalysis.Chapter01
