import Bartle.RealAnalysis.Chapter03.Iterations

namespace Bartle.RealAnalysis.Chapter03
noncomputable section
open Filter Topology Set

def heron (a x : ℝ) := (x+a/x)/2

-- 84:32-56 BabylonianAlgorithm
theorem example_3_3_5 {a b : ℝ} (h : 0 < a) (g : 0 < b) :
    let x := orbit (heron a) b
    (∀ n ≥ 2, Real.sqrt a ≤ x n) ∧ AntitoneOn x (Ici 2) ∧ Lim x (Real.sqrt a) := by
  intro x
  have s : ∀ n ≥ 1, x (n+1) = heron a (x n) := fun _ hn => orbitStep _ _ hn
  have p := preserve (x := x) (P := fun y => 0 < y) g (by
    intro n hn t; rw [s n hn,heron]; positivity)
  have r := Real.sq_sqrt h.le
  have t (n) (hn : 2 ≤ n) : Real.sqrt a ≤ x n := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    have q := p (1+k) (by omega)
    rw [show 2+k = 1+k+1 by omega,s _ (by omega),heron]
    field_simp
    nlinarith [sq_nonneg (x (1+k)-Real.sqrt a)]
  have m : AntitoneOn x (Ici 2) := by
    apply antitoneOn_nat_Ici_of_succ_le
    intro n hn
    have q := p n (by omega)
    rw [s n (by omega),heron]
    field_simp
    nlinarith [t n hn,Real.sqrt_nonneg a]
  have l := decLim m t
  have q := (Real.sqrt_pos.mpr h).trans_le (ge_of_tendsto l (eventually_atTop.mpr ⟨2,t⟩))
  have f := fixed (f := heron a) s l ((l.add ((tendsto_const_nhds (x := a)).div l q.ne')).div_const 2)
  unfold heron at f
  field_simp at f
  exact ⟨t,m,by convert l using 2; nlinarith [Real.sqrt_nonneg a]⟩

-- 84:58-64 BabylonianError
theorem p084_l58 {a b : ℝ} (h : 0 < a) (g : 0 < b) (n : ℕ) (hn : 2 ≤ n) :
    let y := orbit (heron a) b n
    0 ≤ y-Real.sqrt a ∧ y-Real.sqrt a ≤ y-a/y ∧ y-a/y = (y^2-a)/y := by
  intro y
  have t : Real.sqrt a ≤ y := (example_3_3_5 h g).1 n hn
  have p := (Real.sqrt_pos.mpr h).trans_le t
  exact ⟨sub_nonneg.mpr t,sub_le_sub_left ((div_le_iff₀ p).mpr (by
    nlinarith [Real.sq_sqrt h.le,Real.sqrt_nonneg a])) _,by field_simp⟩

-- 375:31-32 SquareResidualBound
theorem hint_3_3_14 (x a : ℝ) (h : 1 ≤ a) (g : Real.sqrt a ≤ x) :
    0 ≤ x-Real.sqrt a ∧ x-Real.sqrt a ≤ (x^2-a)/Real.sqrt a ∧
    ∀ d : ℝ, 0 < d → d ≤ Real.sqrt a → (x^2-a)/Real.sqrt a ≤ (x^2-a)/d := by
  have p := Real.sqrt_pos.mpr (show 0 < a by linarith)
  have t := Real.sq_sqrt (show 0 ≤ a by linarith)
  exact ⟨sub_nonneg.mpr g,(le_div_iff₀ p).mpr (by nlinarith),
    fun d hd h' => div_le_div_of_nonneg_left (by nlinarith) hd h'⟩

-- 87:18-24 FourPlaceRootTwo
theorem exercise_3_3_14 : let x := orbit (heron 2) 2 4
    x = 577/408 ∧ |x-Real.sqrt 2| < 0.00005 ∧ |Real.sqrt 2-1.4142| < 0.00005 := by
  intro x
  have e : x = 577/408 := by norm_num [x,orbit,heron,Function.iterate_succ_apply']
  rw [e,abs_lt,abs_lt]
  refine ⟨rfl,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
-- 87:28-28 FivePlaceRootFive
theorem exercise_3_3_15 : let x := orbit (heron 5) 2 4
    x = 51841/23184 ∧ |x-Real.sqrt 5| < 0.000005 ∧ |Real.sqrt 5-2.23607| < 0.000005 := by
  intro x
  have e : x = 51841/23184 := by norm_num [x,orbit,heron,Function.iterate_succ_apply']
  rw [e,abs_lt,abs_lt]
  refine ⟨rfl,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg 5]

def eu (n : ℕ) : ℝ := (1+1/(n:ℝ))^n

-- 85:14-39 EulerBinomialExpansion
theorem p085_l14 (n : ℕ) :
    eu n = ∑ i ∈ Finset.range (n+1), (1/(n:ℝ))^i*n.choose i := by
  rw [eu,add_comm,add_pow]
  simp

-- 85:41-59 EulerStrictIncrease
theorem p085_l41 (n : ℕ) (hn : 1 ≤ n) : eu n < eu (n+1) := by
  have p : (0:ℝ) < n := by positivity
  have q : -2 ≤ -(1/((n:ℝ)+1)^2) := by field_simp; nlinarith
  have e : 1+1/((n:ℝ)+1) = (1+1/n)*(1+ -(1/(n+1)^2)) := by field_simp; ring
  unfold eu
  rw [pow_succ,Nat.cast_add,Nat.cast_one,show (1+1/((n:ℝ)+1))^n =
    (1+1/n)^n*(1+ -(1/(n+1)^2))^n by rw [e,mul_pow],mul_assoc]
  apply lt_mul_of_one_lt_right (by positivity)
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right (one_add_mul_le_pow q n) (by positivity))
  field_simp; ring_nf; linarith

-- 85:79-79 EulerFirstEndpoint
theorem p085_l79_counterexample : eu 1 = 2 := by norm_num [eu]
-- 85:60-79 EulerCorrectedBounds
theorem p085_l79_corrected (n : ℕ) (hn : 1 ≤ n) :
    2 ≤ eu n ∧ (1 < n → 2 < eu n) ∧ eu n < 3 := by
  have m : MonotoneOn eu (Ici 1) := monotoneOn_nat_Ici_of_le_succ fun n h => (p085_l41 n h).le
  exact ⟨p085_l79_counterexample.ge.trans (m (Set.mem_Ici.mpr le_rfl) hn hn),fun h =>
    (by norm_num [eu] : 2 < eu 2).trans_le (m (by decide) hn h),
    lt_of_le_of_lt (by simpa [eu,one_div] using (Real.one_add_inv_pow_le_exp (n := n))) Real.exp_one_lt_three⟩

-- 85:10-81 EulerLimit
theorem example_3_3_6 : definition_3_3_1_a eu ∧ definition_3_2_1 eu ∧ Lim eu (Real.exp 1) ∧
    (2:ℝ) < Real.exp 1 ∧ Real.exp 1 < 3 ∧ Real.log (Real.exp 1) = 1 :=
  ⟨monotoneOn_nat_Ici_of_le_succ fun n hn => (p085_l41 n hn).le,theorem_3_2_2 exercise_3_2_8.1,
    exercise_3_2_8.1,Real.exp_one_gt_two,Real.exp_one_lt_three,Real.log_exp _⟩

-- 85:12-13 EulerDigits
theorem p085_l12 : Real.exp 1 ∈ Ico 2.718281828459045 2.718281828459046 := by
  have t := abs_le.mp Real.exp_one_near_20
  constructor <;> linarith
-- 85:83-86 EulerArbitraryPrecision
theorem p085_l83 (k : ℕ) : ∀ᶠ n in atTop, |eu n-Real.exp 1| < 1/10^k := by
  simpa [Real.dist_eq, eu] using Metric.tendsto_nhds.mp exercise_3_2_8.1 (1/10^k) (by positivity)

-- 87:12-13 EulerSuccessorPower
theorem exercise_3_3_13_a : Lim (fun n => (1+1/(n:ℝ))^(n+1)) (Real.exp 1) := by
  simpa [pow_succ] using exercise_3_2_8.1.mul (example_3_1_6_a.const_add 1)
-- 87:13-13 EulerDoublePower
theorem exercise_3_3_13_b : Lim (fun n => (1+1/(n:ℝ))^(2*n)) (Real.exp 1^2) := by
  simpa [pow_mul, Nat.mul_comm 2] using exercise_3_2_8.1.pow 2
-- 87:15-16 EulerShiftedBase
theorem exercise_3_3_13_c : Lim (fun n => (1+1/((n:ℝ)+1))^n) (Real.exp 1) := by
  have t := ((theorem_3_1_9 1).mpr exercise_3_2_8.1).div
    (((theorem_3_1_9 1).mpr example_3_1_6_a).const_add 1) (by norm_num : (1:ℝ)+0 ≠ 0)
  simp only [add_zero,div_one] at t
  apply t.congr'
  filter_upwards with n
  simp only [Pi.div_apply, definition_3_1_8,Nat.cast_add,Nat.cast_one,pow_succ]
  exact mul_div_cancel_right₀ _ (by positivity : (1+1/((n:ℝ)+1)) ≠ 0)
-- 87:16-16 NegativeEulerIncrement
theorem exercise_3_3_13_d : Lim (fun n => (1-1/(n:ℝ))^n) (1/Real.exp 1) := by
  simpa [sub_eq_add_neg,Real.exp_neg,div_eq_mul_inv] using Real.tendsto_one_add_div_pow_exp (-1)
-- 87:29-29 SmallEulerApproximations
theorem exercise_3_3_16 : eu 2 = 2.25 ∧ |eu 4-2.441406| < 0.000001 ∧
    |eu 8-2.565785| < 0.000001 ∧ |eu 16-2.637928| < 0.000001 := by norm_num [eu,abs_lt]
-- 87:31-31 LargeEulerApproximations
set_option exponentiation.threshold 1001 in
theorem exercise_3_3_17 : |eu 50-2.691588| < 0.000001 ∧ |eu 100-2.704814| < 0.000001 ∧
    |eu 1000-2.716924| < 0.000001 := by norm_num [eu,abs_lt]

abbrev BabylonianAlgorithm := @example_3_3_5
abbrev BabylonianError := @p084_l58
abbrev SquareResidualBound := @hint_3_3_14
abbrev FourPlaceRootTwo := @exercise_3_3_14
abbrev FivePlaceRootFive := @exercise_3_3_15
abbrev EulerBinomialExpansion := @p085_l14
abbrev EulerStrictIncrease := @p085_l41
abbrev EulerFirstEndpoint := @p085_l79_counterexample
abbrev EulerCorrectedBounds := @p085_l79_corrected
abbrev EulerLimit := @example_3_3_6
abbrev EulerDigits := @p085_l12
abbrev EulerArbitraryPrecision := @p085_l83
abbrev EulerSuccessorPower := @exercise_3_3_13_a
abbrev EulerDoublePower := @exercise_3_3_13_b
abbrev EulerShiftedBase := @exercise_3_3_13_c
abbrev NegativeEulerIncrement := @exercise_3_3_13_d
abbrev SmallEulerApproximations := @exercise_3_3_16
abbrev LargeEulerApproximations := @exercise_3_3_17

end
end Bartle.RealAnalysis.Chapter03
