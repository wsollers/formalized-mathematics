import Bartle.RealAnalysis.Chapter03.Limits
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Bartle.RealAnalysis.Chapter03
noncomputable section
open Filter Topology

def first (k : ℕ) (u : SeqR) := (List.range k).map (fun i => u (i+1))

-- 71:50-60 FirstAlternatingOffsets
theorem exercise_3_1_1_a : first 5 (fun n => 1+(-1)^n) = [0,2,0,2,0] := by norm_num [first,List.range_succ]
-- 71:50-60 FirstAlternatingReciprocals
theorem exercise_3_1_1_b : first 5 (fun n => (-1)^n/(n:ℝ)) = [-1,1/2,-1/3,1/4,-1/5] := by
  norm_num [first,List.range_succ]
-- 71:61-63 FirstSuccessiveProducts
theorem exercise_3_1_1_c : first 5 (fun n => 1/(n*((n:ℝ)+1))) = [1/2,1/6,1/12,1/20,1/30] := by
  norm_num [first,List.range_succ]
-- 71:61-63 FirstQuadraticReciprocals
theorem exercise_3_1_1_d : first 5 (fun n => 1/((n:ℝ)^2+2)) = [1/3,1/6,1/11,1/18,1/27] := by
  norm_num [first,List.range_succ]
-- 71:65-68 OddPattern
theorem exercise_3_1_2_a : first 4 (fun n => 2*n+3) = [5,7,9,11] := by norm_num [first,List.range_succ]
-- 71:65-68 SignedHalvesPattern
theorem exercise_3_1_2_b : first 4 (fun n => -((-1/2)^n)) = [1/2,-1/4,1/8,-1/16] := by
  norm_num [first,List.range_succ]
-- 71:69-69 SuccessorRatioPattern
theorem exercise_3_1_2_c : first 4 (fun n => n/((n:ℝ)+1)) = [1/2,2/3,3/4,4/5] := by
  norm_num [first,List.range_succ]
-- 71:69-69 SquaresPattern
theorem exercise_3_1_2_d : first 4 (fun n => (n:ℝ)^2) = [1,4,9,16] := by norm_num [first,List.range_succ]

def orbit (f : ℝ → ℝ) (a : ℝ) : SeqR := fun n => f^[n-1] a

theorem orbitStep (f : ℝ → ℝ) (a : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    orbit f a (n+1) = f (orbit f a n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  simp [orbit,Nat.add_comm 1,Function.iterate_succ_apply']

def pairOrbit (f : ℝ → ℝ → ℝ) (a b : ℝ) : SeqR
  | 0 => 0
  | 1 => a
  | 2 => b
  | n+3 => f (pairOrbit f a b (n+1)) (pairOrbit f a b (n+2))

-- 71:70-71 TripleAndAdd
theorem exercise_3_1_3_a : first 5 (orbit (fun x => 3*x+1) 1) = [1,4,13,40,121] := by
  norm_num [first,List.range_succ,orbit,Function.iterate_succ_apply']
-- 71:72-72 FirstRootIterations
theorem exercise_3_1_3_b : first 5 (orbit (fun x => (x+2/x)/2) 2) =
    [2,3/2,17/12,577/408,665857/470832] := by
  norm_num [first,List.range_succ,orbit,Function.iterate_succ_apply']
-- 71:73-73 SumOverDifference
theorem exercise_3_1_3_c : first 5 (pairOrbit (fun x y => (y+x)/(y-x)) 1 2) = [1,2,3,5,4] := by
  norm_num [first,List.range_succ,pairOrbit]
-- 71:77-77 FibonacciFromThree
theorem exercise_3_1_3_d : first 5 (pairOrbit (· + ·) 3 5) = [3,5,8,13,21] := by
  norm_num [first,List.range_succ,pairOrbit]

-- 71:79-79 ConstantOverIndex
theorem exercise_3_1_4 (b : ℝ) : Lim (fun n => b/n) 0 := tendsto_const_div_atTop_nhds_zero_nat b

theorem epsilonBound {u : SeqR} {a C : ℝ} (hC : 0 < C)
    (h : ∀ n ≥ 1, |u n-a| < C/n) : Lim u a := by
  apply definition_3_1_3.mpr
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (C/ε)
  have hk' : 0 < k := by exact_mod_cast (div_pos hC he).trans hk
  refine ⟨k,hk',fun n hn => (h n (by omega)).trans ?_⟩
  have hn' : (k:ℝ) ≤ n := by exact_mod_cast hn
  rw [div_lt_iff₀ (by exact_mod_cast hk'.trans_le hn : (0:ℝ) < n)]
  linarith [(div_lt_iff₀ he).mp (hk.trans_le hn')]

-- 374:79-79 PositiveIndexFraction
theorem hint_3_1_5_a (x : ℝ) (hx : 0 < x) : 0 < x/(x^2+1) ∧ x/(x^2+1) < 1/x := by
  exact ⟨by positivity, by field_simp; nlinarith⟩

-- 72:17-29 IndexOverSquare
theorem exercise_3_1_5_a : Lim (fun n => (n:ℝ)/(n^2+1)) 0 := by
  refine epsilonBound (C := 1) one_pos fun n hn => ?_
  obtain ⟨h,g⟩ := hint_3_1_5_a n (by positivity)
  rwa [sub_zero,abs_of_pos h]

-- 72:17-29 TwiceIndexOverSuccessor
theorem exercise_3_1_5_b : Lim (fun n => 2*(n:ℝ)/(n+1)) 2 := by
  refine epsilonBound (C := 2) (by norm_num) fun n hn => ?_
  rw [abs_lt]
  constructor <;> field_simp <;> nlinarith

-- 374:80-81 ThreeHalvesError
theorem hint_3_1_5_c (x : ℝ) (hx : 0 < x) :
    |(3*x+1)/(2*x+5)-3/2| = 13/(4*x+10) ∧ 13/(4*x+10) < (13/4)/x := by
  rw [show (3*x+1)/(2*x+5)-3/2 = -(13/(4*x+10)) by field_simp; ring,
    abs_neg,abs_of_pos (by positivity)]
  exact ⟨rfl,by field_simp; linarith⟩

-- 72:30-31 LinearThreeHalves
theorem exercise_3_1_5_c : Lim (fun n => (3*(n:ℝ)+1)/(2*n+5)) (3/2) := by
  refine epsilonBound (C := 13/4) (by norm_num) fun n hn => ?_
  obtain ⟨h,g⟩ := hint_3_1_5_c n (by positivity)
  rwa [h]

-- 72:30-31 QuadraticHalf
theorem exercise_3_1_5_d : Lim (fun n => ((n:ℝ)^2-1)/(2*n^2+3)) (1/2) := by
  refine epsilonBound (C := 2) (by norm_num) fun n hn => ?_
  rw [abs_lt]
  constructor <;> field_simp <;> nlinarith [sq_nonneg ((n:ℝ)-1)]

theorem invRoot : Lim (fun n => 1/Real.sqrt n) 0 := by
  simp only [one_div]
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

-- 72:32-43 ShiftedRootReciprocal
theorem exercise_3_1_6_a : Lim (fun n => 1/Real.sqrt (n+7)) 0 := by
  apply smallError invRoot
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [sub_zero,abs_of_pos (by positivity)]
  exact (one_div_lt_one_div_of_lt (by positivity) (Real.sqrt_lt_sqrt (by positivity)
    (show (n:ℝ) < n+7 by linarith))).le

-- 72:32-62 TwiceIndexPlusTwo
theorem exercise_3_1_6_b : Lim (fun n => 2*(n:ℝ)/(n+2)) 2 := by
  refine epsilonBound (C := 4) (by norm_num) fun n hn => ?_
  rw [show 2*(n:ℝ)/(n+2)-2 = -(4/(n+2)) by field_simp; ring,abs_neg,abs_of_pos (by positivity)]
  field_simp; linarith

-- 72:44-44 RootOverSuccessor
theorem exercise_3_1_6_c : Lim (fun n => Real.sqrt n/(n+1)) 0 := by
  apply smallError invRoot
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [sub_zero,abs_of_pos (by positivity)]
  field_simp
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)]

-- 72:44-64 SignedQuadraticRatio
theorem exercise_3_1_6_d : Lim (fun n => (-1)^n*(n:ℝ)/(n^2+1)) 0 := by
  apply smallError exercise_3_1_5_a
  filter_upwards with n
  simp [abs_div,abs_mul,abs_pow,abs_of_nonneg (show (0:ℝ) ≤ n^2+1 by positivity)]

theorem logCut (n : ℕ) (ε : ℝ) (h : 0 < ε) (e : Real.exp (1/ε) < n+1) :
    |1/Real.log (n+1)-0| < ε := by
  have t := Real.lt_log_iff_exp_lt (by positivity : 0 < (n:ℝ)+1) |>.mpr e
  have p := (one_div_pos.mpr h).trans t
  rw [sub_zero,abs_of_pos (by positivity),div_lt_iff₀ p]
  linarith [(div_lt_iff₀ h).mp t]

-- 72:45-46 ReciprocalLog
theorem exercise_3_1_7_a : Lim (fun n => 1/Real.log (n+1)) 0 := by
  apply definition_3_1_3.mpr
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (Real.exp (1/ε))
  refine ⟨k+1,by omega,fun n hn => logCut n ε he ?_⟩
  linarith [show (k:ℝ) ≤ n by exact_mod_cast (show k ≤ n by omega)]

-- 72:47-48 ExplicitLogCutoffs
theorem exercise_3_1_7_b (k : ℕ) (hk : k = 2 ∨ k = 10) (n : ℕ) (hn : 3^k ≤ n) :
    |1/Real.log (n+1)-0| < 1/(k:ℝ) := by
  have h : 0 < k := by omega
  apply logCut n _ (by positivity)
  rw [one_div_one_div,← mul_one (k:ℝ),Real.exp_nat_mul]
  have t : (3:ℝ)^k ≤ n := by exact_mod_cast hn
  exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le k).trans_lt (by linarith)

-- 72:49-50 AbsoluteZero
theorem exercise_3_1_8 (u : SeqR) : Lim u 0 ↔ Lim (fun n => |u n|) 0 := by
  simp [definition_3_1_3]

theorem alternating : p066_l32 (fun n => (-1)^n) := by
  rintro ⟨a,h⟩
  obtain ⟨k,_,hk⟩ := definition_3_1_3.mp h 1 one_pos
  have t := hk (2*k) (by omega)
  have s := hk (2*k+1) (by omega)
  simp [pow_succ,pow_mul,abs_lt] at t s
  linarith

-- 72:49-50 AbsoluteConvergenceCounterexample
theorem exercise_3_1_8_counterexample :
    Lim (fun n => |(-1:ℝ)^n|) 1 ∧ p066_l32 (fun n => (-1)^n) :=
  ⟨by simpa [abs_pow] using (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ))),alternating⟩

-- 375:3-3 PositiveRootTest
theorem hint_3_1_9 (x ε : ℝ) (he : 0 < ε) :
    (0 < Real.sqrt x ∧ Real.sqrt x < ε) ↔ 0 < x ∧ x < ε^2 := by
  rw [Real.sqrt_pos,Real.sqrt_lt' he]

-- 72:52-52 NonnegativeRootsAtZero
theorem exercise_3_1_9 (u : SeqR) (_ : ∀ n ≥ 1, 0 ≤ u n) (h : Lim u 0) :
    Lim (fun n => Real.sqrt (u n)) 0 := by simpa using h.sqrt

-- 72:54-55 PositiveTail
theorem exercise_3_1_10 {u : SeqR} {a : ℝ} (h : Lim u a) (p : 0 < a) :
    ∀ᶠ n in atTop, 0 < u n := h.eventually (lt_mem_nhds p)

-- 375:4-4 ReciprocalDifferenceBound
theorem hint_3_1_11 (x : ℝ) (h : 1 ≤ x) :
    |1/x-1/(x+1)| = 1/(x*(x+1)) ∧ 1/(x*(x+1)) < 1/x^2 ∧ 1/x^2 ≤ 1/x := by
  have p : 0 < x := by linarith
  rw [show 1/x-1/(x+1) = 1/(x*(x+1)) by field_simp; ring, abs_of_pos (by positivity)]
  exact ⟨rfl,one_div_lt_one_div_of_lt (by positivity) (by nlinarith),
    one_div_le_one_div_of_le p (by nlinarith)⟩

-- 72:68-70 VanishingDifference
theorem exercise_3_1_11 : Lim (fun n => 1/(n:ℝ)-1/(n+1)) 0 := by
  simpa [definition_3_1_8] using example_3_1_6_a.sub ((theorem_3_1_9 1).mpr example_3_1_6_a)

-- 72:72-72 InverseThrees
theorem exercise_3_1_12 : Lim (fun n => 1/3^n) 0 := by
  simpa [div_pow] using example_3_1_11_b (by norm_num : (0:ℝ) < 1/3) (by norm_num)

-- 72:81-82 RelativePositiveTail
theorem exercise_3_1_17 {u : SeqR} {a : ℝ} (h : Lim u a) (p : 0 < a) :
    ∀ᶠ n in atTop, a/2 < u n ∧ u n < 2*a :=
  (h.eventually (lt_mem_nhds (by linarith : a/2 < a))).and
    (h.eventually (gt_mem_nhds (by linarith : a < 2*a)))

abbrev FirstAlternatingOffsets := @exercise_3_1_1_a
abbrev FirstAlternatingReciprocals := @exercise_3_1_1_b
abbrev FirstSuccessiveProducts := @exercise_3_1_1_c
abbrev FirstQuadraticReciprocals := @exercise_3_1_1_d
abbrev OddPattern := @exercise_3_1_2_a
abbrev SignedHalvesPattern := @exercise_3_1_2_b
abbrev SuccessorRatioPattern := @exercise_3_1_2_c
abbrev SquaresPattern := @exercise_3_1_2_d
abbrev TripleAndAdd := @exercise_3_1_3_a
abbrev FirstRootIterations := @exercise_3_1_3_b
abbrev SumOverDifference := @exercise_3_1_3_c
abbrev FibonacciFromThree := @exercise_3_1_3_d
abbrev ConstantOverIndex := @exercise_3_1_4
abbrev PositiveIndexFraction := @hint_3_1_5_a
abbrev IndexOverSquare := @exercise_3_1_5_a
abbrev TwiceIndexOverSuccessor := @exercise_3_1_5_b
abbrev ThreeHalvesError := @hint_3_1_5_c
abbrev LinearThreeHalves := @exercise_3_1_5_c
abbrev QuadraticHalf := @exercise_3_1_5_d
abbrev ShiftedRootReciprocal := @exercise_3_1_6_a
abbrev TwiceIndexPlusTwo := @exercise_3_1_6_b
abbrev RootOverSuccessor := @exercise_3_1_6_c
abbrev SignedQuadraticRatio := @exercise_3_1_6_d
abbrev ReciprocalLog := @exercise_3_1_7_a
abbrev ExplicitLogCutoffs := @exercise_3_1_7_b
abbrev AbsoluteZero := @exercise_3_1_8
abbrev AbsoluteConvergenceCounterexample := @exercise_3_1_8_counterexample
abbrev PositiveRootTest := @hint_3_1_9
abbrev NonnegativeRootsAtZero := @exercise_3_1_9
abbrev PositiveTail := @exercise_3_1_10
abbrev ReciprocalDifferenceBound := @hint_3_1_11
abbrev VanishingDifference := @exercise_3_1_11
abbrev InverseThrees := @exercise_3_1_12
abbrev RelativePositiveTail := @exercise_3_1_17

end
end Bartle.RealAnalysis.Chapter03
