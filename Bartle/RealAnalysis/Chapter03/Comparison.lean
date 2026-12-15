import Bartle.RealAnalysis.Chapter03.Alternating

namespace Bartle.RealAnalysis.Chapter03
noncomputable section
open Filter Topology Finset
variable {x y : SeqR} {r : ℝ}

-- 107:24-24 AddingSeries
theorem exercise_3_7_4 (p : ordered x) (q : ordered y) : ordered (x+y) := by
  obtain ⟨a,h⟩ := p
  obtain ⟨b,g⟩ := q
  refine ⟨a+b,(h.add g).congr' ?_⟩
  filter_upwards with n
  simp [ps,definition_3_7_1,sum_add_distrib]

theorem scaleSeries (r : ℝ) (h : ordered x) : ordered (fun n => r*x n) := by
  obtain ⟨a,t⟩ := h
  refine ⟨_,(t.const_mul r).congr' ?_⟩
  filter_upwards with n
  simp [ps,definition_3_7_1,mul_sum]

-- 107:26-27 NoDivergentAddend
theorem exercise_3_7_5 (h : ordered x) (q : divergent y) : divergent (x+y) := by
  intro k
  have t := exercise_3_7_4 k (scaleSeries (-1) h)
  have g : x+y+(fun n => -1*x n) = y := by funext n; simp
  exact q (g ▸ t)
-- 105:13-28 ComparisonTest
theorem theorem_3_7_7_a (p : ∀ᶠ n in atTop, 0 ≤ x n ∧ x n ≤ y n) (g : ordered y) : ordered x := by
  apply theorem_3_7_4.mpr
  intro ε he
  obtain ⟨i,h⟩ := eventually_atTop.mp p
  obtain ⟨j,t⟩ := theorem_3_7_4.mp g _ he
  refine ⟨i+j,fun n hn k hk => ?_⟩
  rw [abs_of_nonneg (sum_nonneg (fun l (_ : l ∈ range k) => (h (n+l+1) (by omega)).1))]
  exact (sum_le_sum (fun l _ => (h (n+l+1) (by omega)).2)).trans_lt
    ((le_abs_self _).trans_lt (t n (by omega) k hk))
-- 105:13-29 DivergentMinorant
theorem theorem_3_7_7_b (p : ∀ᶠ n in atTop, 0 ≤ x n ∧ x n ≤ y n) (h : divergent x) : divergent y :=
  mt (theorem_3_7_7_a p) h
-- 105:34-49 NonzeroLimitComparison
theorem theorem_3_7_8_a (p : ∀ n ≥ 1, 0 < x n) (q : ∀ n ≥ 1, 0 < y n)
    (t : Lim (fun n => x n/y n) r) (h : r ≠ 0) : ordered x ↔ ordered y := by
  have b : 0 < r := lt_of_le_of_ne (theorem_3_2_4 t
    (fun n hn => (div_pos (p n hn) (q n hn)).le)) h.symm
  have g := p100_l19 q b t
  constructor
  · intro u
    refine theorem_3_7_7_a ?_ (scaleSeries (2/r) u)
    filter_upwards [eventually_ge_atTop 1,g] with n hn e
    exact ⟨(q n hn).le,by rw [div_mul_eq_mul_div,le_div_iff₀ b]; linarith [e.1]⟩
  intro u
  refine theorem_3_7_7_a ?_ (scaleSeries (3*r/2) u)
  filter_upwards [eventually_ge_atTop 1,g] with n hn e using ⟨(p n hn).le,e.2.le⟩
-- 105:34-54 ZeroLimitComparison
theorem theorem_3_7_8_b (p : ∀ n ≥ 1, 0 < x n) (q : ∀ n ≥ 1, 0 < y n)
    (t : Lim (fun n => x n/y n) 0) (h : ordered y) : ordered x := by
  refine theorem_3_7_7_a ?_ h
  filter_upwards [eventually_ge_atTop 1,t.eventually (gt_mem_nhds one_pos)] with n hn e using
    ⟨(p n hn).le,((div_lt_one (q n hn)).mp e).le⟩
-- 106:5-15 ReciprocalQuadraticPlus
theorem example_3_7_9_a : ordered (fun n => 1/((n:ℝ)^2+n)) := by
  refine theorem_3_7_7_a ?_ example_3_7_6_c
  filter_upwards [eventually_gt_atTop 0] with n hn using
    ⟨by positivity,(one_div_lt_one_div_of_lt (by positivity) (by linarith [show (0:ℝ) < n by positivity])).le⟩

theorem quadPos (n : ℕ) : 0 < (n:ℝ)^2-n+1 := by nlinarith [sq_nonneg ((n:ℝ)-1/2)]
-- 106:21-25 FirstQuadraticEquality
theorem p106_l25_counterexample : 1/((1:ℝ)^2-1+1) ≤ 1/1^2 := by norm_num
-- 106:21-30 QuadraticComparisonCorrected
theorem p106_l25_corrected (n : ℕ) (hn : 1 ≤ n) :
    (1 < n → 1/(n:ℝ)^2 < 1/((n:ℝ)^2-n+1)) ∧ 0 < 1/((n:ℝ)^2-n+1) ∧
    1/((n:ℝ)^2-n+1) ≤ 2/(n:ℝ)^2 := by
  have p := quadPos n
  exact ⟨fun e => one_div_lt_one_div_of_lt p (by linarith [show (1:ℝ) < n by exact_mod_cast e]),
    by positivity,(div_le_div_iff₀ p (by positivity)).mpr (by nlinarith [sq_nonneg ((n:ℝ)-1)])⟩
-- 106:17-41 ReciprocalQuadraticMinus
theorem example_3_7_9_b : Lim (fun n => (1/((n:ℝ)^2-n+1))/(1/(n:ℝ)^2)) 1 ∧
    ordered (fun n => 1/((n:ℝ)^2-n+1)) := by
  have l : Lim (fun n => (1/((n:ℝ)^2-n+1))/(1/(n:ℝ)^2)) 1 := by
    have g := ((example_3_1_6_a.const_sub 1).add (example_3_1_6_a.pow 2)).inv₀ (by norm_num)
    have e : ((1-(0:ℝ))+0^2)⁻¹ = 1 := by norm_num
    rw [e] at g
    apply g.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h := quadPos n
    change (1-1/(n:ℝ)+(1/n)^2)⁻¹ = _
    rw [show 1-1/(n:ℝ)+(1/n)^2 = ((n:ℝ)^2-n+1)/n^2 by field_simp,
      inv_div,one_div,one_div,inv_div_inv]
  exact ⟨l,(theorem_3_7_8_a (x := fun n => 1/((n:ℝ)^2-n+1)) (y := fun n => 1/(n:ℝ)^2)
    (fun n _ => one_div_pos.mpr (quadPos n)) (fun _ _ => by positivity) l one_ne_zero).mpr example_3_7_6_c⟩
-- 106:43-57 SuccessorRootSeries
theorem example_3_7_9_c : Lim (fun n => (1/Real.sqrt ((n:ℝ)+1))/(1/Real.sqrt n)) 1 ∧
    divergent (fun n => 1/Real.sqrt ((n:ℝ)+1)) := by
  have t : Lim (fun n => (1/Real.sqrt ((n:ℝ)+1))/(1/Real.sqrt n)) 1 := by
    have g := exercise_3_2_1_a.sqrt
    rw [Real.sqrt_one] at g
    apply g.congr'
    filter_upwards with n
    rw [Real.sqrt_div (by positivity),one_div,one_div,inv_div_inv]
  have h : divergent invRoots := by
    rw [show invRoots = pTerm (1/2) by funext n; simp [invRoots,pTerm,Real.sqrt_eq_rpow]]
    exact
      (example_3_7_6_e (by norm_num : (0:ℝ) < 1/2) (by norm_num)).2.1
  exact ⟨t,mt (theorem_3_7_8_a (x := fun n => 1/Real.sqrt ((n:ℝ)+1)) (y := invRoots)
    (fun _ _ => by positivity) (fun _ _ => by unfold invRoots; positivity) t one_ne_zero).mp h⟩
-- 106:63-67 FactorialDominatesSquare
theorem p106_l63 (n : ℕ) (hn : 4 ≤ n) : n^2 < n.factorial ∧
    0 < 1/(n.factorial:ℝ) ∧ 1/(n.factorial:ℝ) < 1/(n:ℝ)^2 := by
  have e : n^2 < n.factorial := by
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [Nat.factorial_succ,sq]
      exact Nat.mul_lt_mul_of_pos_left (by nlinarith) (by omega)
  exact ⟨e,by positivity,one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast e)⟩
-- 106:69-77 FourthFactorialObstruction
theorem p106_l71_counterexample : (4:ℝ)^2/(Nat.factorial 4:ℝ) > 1/(4-2) := by norm_num [Nat.factorial]
-- 106:69-77 FactorialTailCorrection
theorem p106_l71_corrected (n : ℕ) (hn : 5 ≤ n) : (n:ℝ)^2/n.factorial < 1/(n-2) := by
  have e : n*(n-2) < (n-1).factorial := by
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [Nat.add_sub_cancel,← Nat.mul_factorial_pred (show n ≠ 0 by omega)]
      have h : n+1 < (n-1).factorial := by
        have := Nat.mul_le_mul_left n (show 3 ≤ n-2 by omega)
        nlinarith
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega : n+1-2 ≤ n))
        (by rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_left h (by omega))
  have g : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  rw [← Nat.mul_factorial_pred (by omega : n ≠ 0),Nat.cast_mul]
  have w : (n:ℝ)*(n-2) < (Nat.factorial (n-1):ℝ) := by
    have t := (show ((n*(n-2):ℕ):ℝ) < (Nat.factorial (n-1):ℝ) by exact_mod_cast e)
    simpa [Nat.cast_sub (by omega : 2 ≤ n)] using t
  have r : 0 < (n:ℝ)-2 := by linarith
  field_simp
  nlinarith
-- 106:61-79 ReciprocalFactorials
theorem example_3_7_9_d : ordered (fun n => 1/(n.factorial:ℝ)) := by
  refine theorem_3_7_8_b (fun n _ => by positivity) (fun n _ => by positivity) ?_ example_3_7_6_c
  apply exercise_3_1_15.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn; field_simp

abbrev AddingSeries := @exercise_3_7_4
abbrev NoDivergentAddend := @exercise_3_7_5
abbrev ComparisonTest := @theorem_3_7_7_a
abbrev DivergentMinorant := @theorem_3_7_7_b
abbrev NonzeroLimitComparison := @theorem_3_7_8_a
abbrev ZeroLimitComparison := @theorem_3_7_8_b
abbrev ReciprocalQuadraticPlus := @example_3_7_9_a
abbrev FirstQuadraticEquality := @p106_l25_counterexample
abbrev QuadraticComparisonCorrected := @p106_l25_corrected
abbrev ReciprocalQuadraticMinus := @example_3_7_9_b
abbrev SuccessorRootSeries := @example_3_7_9_c
abbrev FactorialDominatesSquare := @p106_l63
abbrev FourthFactorialObstruction := @p106_l71_counterexample
abbrev FactorialTailCorrection := @p106_l71_corrected
abbrev ReciprocalFactorials := @example_3_7_9_d

end
end Bartle.RealAnalysis.Chapter03
