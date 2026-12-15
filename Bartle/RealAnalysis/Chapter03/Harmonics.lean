import Bartle.RealAnalysis.Chapter03.Approximations
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.PSeries

namespace Bartle.RealAnalysis.Chapter03
noncomputable section
open Filter Topology Finset

-- 82:26-28 HarmonicPartialSums
abbrev p082_l26 (n : ℕ) : ℝ := harmonic n

theorem harmStep (n : ℕ) : p082_l26 (n+1) = p082_l26 n + 1/((n:ℝ)+1) := by
  simp [p082_l26,one_div]

-- 82:26-52 HarmonicDivergence
theorem example_3_3_3_b : StrictMono p082_l26 ∧ Tendsto p082_l26 atTop atTop ∧ p066_l32 p082_l26 := by
  have h : Tendsto p082_l26 atTop atTop := by
    apply tendsto_atTop_mono (fun n => log_add_one_le_harmonic n)
    exact Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  exact ⟨strictMono_nat_of_lt_succ fun n => by rw [harmStep]; simp; positivity,h,escapes h⟩

def blockH (n : ℕ) := p082_l26 (2*n)-p082_l26 n

-- 87:3-7 HarmonicBlockSum
theorem exercise_3_3_11_sum (n : ℕ) : blockH n =
    ∑ i ∈ range n, 1/((n:ℝ)+i+1) := by
  simp only [blockH,p082_l26,harmonic,two_mul,sum_range_add,Rat.cast_add,Rat.cast_sum,
    Rat.cast_inv,Rat.cast_one,Rat.cast_natCast,Nat.cast_add,Nat.cast_one,one_div,add_sub_cancel_left]

-- 82:35-50 HarmonicBlockLower
theorem p082_l35 (n : ℕ) (hn : 1 ≤ n) : 1/2 ≤ blockH n := by
  rw [exercise_3_3_11_sum]
  calc
    _ = ∑ _i ∈ range n, 1/(2*(n:ℝ)) := by simp; field_simp
    _ ≤ _ := sum_le_sum fun i hi => one_div_le_one_div_of_le (by positivity) (by
      have k : (i:ℝ)+1 ≤ n := by exact_mod_cast mem_range.mp hi
      linarith)

-- 82:37-50 HarmonicDoubling
theorem p082_l37_corrected (n : ℕ) : 1+(n:ℝ)/2 ≤ p082_l26 (2^n) := by
  induction n with
  | zero => norm_num [p082_l26,harmonic]
  | succ n ih =>
    have h := p082_l35 (2^n) (Nat.one_le_pow _ _ (by decide))
    unfold blockH at h
    rw [pow_succ',Nat.cast_add,Nat.cast_one]
    linarith
-- 82:37-50 FirstDoublingEquality
theorem p082_l37_counterexample : p082_l26 2 = 1+1/2 := by norm_num [p082_l26,harmonic,sum_range_succ]

-- 375:28-29 HarmonicBlockUpper
theorem hint_3_3_11_corrected (n : ℕ) : blockH n ≤ (n:ℝ)/(n+1) ∧ (n:ℝ)/(n+1) < 1 := by
  rw [exercise_3_3_11_sum]
  refine ⟨?_,(div_lt_one (by positivity)).mpr (by linarith)⟩
  calc
    _ ≤ ∑ _i ∈ range n, 1/((n:ℝ)+1) := sum_le_sum fun i _ =>
      one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) i])
    _ = _ := by simp [div_eq_mul_inv]
-- 375:28-29 FirstBlockEquality
theorem hint_3_3_11_counterexample : blockH 1 = 1/2 := by norm_num [exercise_3_3_11_sum]
-- 87:3-7 HarmonicBlockLimit
theorem exercise_3_3_11 : definition_3_3_1_a blockH ∧ Lim blockH (Real.log 2) := by
  have m : definition_3_3_1_a blockH := by
    apply monotoneOn_nat_Ici_of_le_succ
    intro n hn
    unfold blockH
    rw [show 2*(n+1) = 2*n+1+1 by omega,harmStep,harmStep,harmStep n]
    push_cast
    have e := one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2*n+1)
      (show 2*(n:ℝ)+1 ≤ 2*n+1+1 by linarith)
    have t : 1/(2*(n:ℝ)+1+1) = (1/(n+1))/2 := by field_simp; ring
    linarith
  refine ⟨m,?_⟩
  have h := Real.tendsto_harmonic_sub_log
  have g := ((h.comp (show StrictMono (fun n : ℕ => 2*n) from fun _ _ e => by dsimp only; omega).tendsto_atTop).sub h).add_const
    (Real.log 2)
  rw [sub_self,zero_add] at g
  apply g.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,blockH,p082_l26,Nat.cast_mul,Nat.cast_ofNat,
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : (n:ℝ) ≠ 0)]
  ring

-- 82:54-59 HarmonicWorkloadObstruction
theorem p082_l54_counterexample : 50 < p082_l26 (4*10^21) ∧
    (4*10^21 : ℕ) < 400000000*31536000*400000 ∧
    (4*10^21 : ℕ) < 10^12*31536000*164 := by
  have t := Real.strictMono_eulerMascheroniSeq (show 6 < 4*10^21 by norm_num)
  have g := Real.one_half_lt_eulerMascheroniSeq_six.trans t
  unfold Real.eulerMascheroniSeq at g
  have l : 99 < Real.log (((4*10^21:ℕ):ℝ)+1)*2 := by
    rw [mul_comm,← Real.log_rpow (by positivity),Real.lt_log_iff_exp_lt (by positivity)]
    have r := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (show 99 ≠ 0 by decide)
    rw [← Real.exp_nat_mul] at r
    norm_num at r ⊢
    linarith
  refine ⟨?_, by norm_num, by norm_num⟩
  calc
    (50 : ℝ) = 1/2 + 99/2 := by norm_num
    _ < 1/2 + Real.log (((4*10^21:ℕ):ℝ)+1) := add_lt_add_right ((div_lt_iff₀ (by norm_num)).mpr l) _
    _ < _ := lt_sub_iff_add_lt.mp g
-- 82:54-59 ConditionalMachineTimes
theorem p082_l54_corrected :
    (400000000*31536000*400000 : ℕ) < 52*10^20 ∧ (10^12*31536000*164 : ℕ) < 52*10^20 := by
  norm_num

-- 87:9-10 SquareReciprocalComparison
theorem hint_3_3_12 (k : ℝ) (h : 2 ≤ k) :
    1/k^2 ≤ 1/(k*(k-1)) ∧ 1/(k*(k-1)) = 1/(k-1)-1/k := by
  have p : 0 < k := by linarith
  have q : 0 < k-1 := by linarith
  exact ⟨one_div_le_one_div_of_le (by positivity) (by nlinarith),by field_simp; ring⟩
-- 87:9-10 SquareReciprocalSums
theorem exercise_3_3_12 :
    let x : SeqR := fun n => ∑ i ∈ range n, 1/((i:ℝ)+1)^2
    StrictMono x ∧ (∀ n ≥ 1, x n ≤ 2-1/((n:ℝ))) ∧ definition_3_2_1 x ∧ p066_l31 x := by
  intro x
  have m : StrictMono x := strictMono_nat_of_lt_succ fun i => by
    unfold x; rw [sum_range_succ]; exact lt_add_of_pos_right _ (by positivity)
  have p (n : ℕ) (hn : n ≥ 1) : x n ≤ 2-1/(n:ℝ) := by
    induction n,hn using Nat.le_induction with
    | base => norm_num [x]
    | succ n hn ih =>
      have g : (1:ℝ) ≤ n := by exact_mod_cast hn
      obtain ⟨l,r⟩ := hint_3_3_12 (n+1) (by linarith)
      rw [add_sub_cancel_right] at r l
      have t : x (n+1) = x n + 1/((n:ℝ)+1)^2 := sum_range_succ _ _
      push_cast; linarith
  have t := incLim (k := 1) (m.monotone.monotoneOn _) (a := 2) fun n hn =>
    (p n hn).trans (sub_le_self _ (by positivity))
  exact ⟨m,p,theorem_3_2_2 t,_,t⟩

abbrev HarmonicPartialSums := @p082_l26
abbrev HarmonicDivergence := @example_3_3_3_b
abbrev HarmonicBlockSum := @exercise_3_3_11_sum
abbrev HarmonicBlockLower := @p082_l35
abbrev HarmonicDoubling := @p082_l37_corrected
abbrev FirstDoublingEquality := @p082_l37_counterexample
abbrev HarmonicBlockUpper := @hint_3_3_11_corrected
abbrev FirstBlockEquality := @hint_3_3_11_counterexample
abbrev HarmonicBlockLimit := @exercise_3_3_11
abbrev HarmonicWorkloadObstruction := @p082_l54_counterexample
abbrev ConditionalMachineTimes := @p082_l54_corrected
abbrev SquareReciprocalComparison := @hint_3_3_12
abbrev SquareReciprocalSums := @exercise_3_3_12

end
end Bartle.RealAnalysis.Chapter03
