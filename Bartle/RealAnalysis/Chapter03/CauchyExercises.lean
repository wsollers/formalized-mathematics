import Bartle.RealAnalysis.Chapter03.Cauchy

namespace Bartle.RealAnalysis.Chapter03
noncomputable section
open Filter Set Topology
variable {x y : SeqR} {r : ℝ}

-- 98:19-19 BoundedNonCauchy
theorem exercise_3_5_1 : definition_3_2_1 (fun n => (-1)^n) ∧ ¬ CauchySeq (fun n : ℕ => (-1:ℝ)^n) :=
  ⟨example_3_2_8_b.1,mt theorem_3_5_5.mpr alternating⟩

-- 98:21-24 SuccessorRatioCauchy
theorem exercise_3_5_2_a : CauchySeq (fun n : ℕ => ((n:ℝ)+1)/n) := by
  apply definition_3_5_1.mpr
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  have p (n : ℕ) (hn : k+1 ≤ n) : (1:ℝ) < ((n:ℝ)+1)/n ∧ ((n:ℝ)+1)/n < 1+ε := by
    have hnpos : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
    have e := (div_lt_iff₀ he).mp (hk.trans_le (Nat.cast_le.mpr (show k ≤ n by omega) : (k:ℝ) ≤ n))
    rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
    constructor <;> linarith
  exact ⟨k+1,fun m hm n hn => abs_lt.mpr (by constructor <;> linarith [p m hm,p n hn])⟩

-- 98:21-24 FactorialSumsCauchy
theorem exercise_3_5_2_b : CauchySeq (factSum 1) := by
  have g (n m : ℕ) (h : n ≤ m) : dist (factSum 1 n) (factSum 1 m) ≤
      2*((1/2:ℝ)^n-(1/2:ℝ)^m) := by
    induction m,h using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      apply (dist_triangle _ (factSum 1 m) _).trans
      rw [pow_succ]
      linarith [factSteps (a := 1) (by norm_num) m]
  apply Metric.cauchySeq_iff'.mpr
  intro ε he
  obtain ⟨k,_,t⟩ := definition_3_1_3.mp (example_3_1_11_b (by norm_num : (0:ℝ) < 1/2) (by norm_num))
    (ε/2) (by positivity)
  refine ⟨k,fun n hn => ?_⟩
  rw [dist_comm]
  linarith [g k n hn,(abs_lt.mp (t k le_rfl)).2,pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) n]
-- 376:19-19 OppositeSignsDistance
theorem hint_3_5_3_a (n : ℕ) : |(-1:ℝ)^n-(-1)^(n+1)| = 2 := by
  rw [pow_succ]; rcases neg_one_pow_eq_or ℝ n with e|e <;> norm_num [e]
-- 98:26-28 SignsNotCauchy
theorem exercise_3_5_3_a : ¬ CauchySeq (fun n : ℕ => (-1:ℝ)^n) :=
  p093_l36.mpr ⟨2,by norm_num,fun n => ⟨n,le_rfl,n+1,Nat.le_succ _,(hint_3_5_3_a n).ge⟩⟩
-- 98:28-30 PerturbedIndexNotCauchy
theorem exercise_3_5_3_b : ¬ CauchySeq (fun n : ℕ => (n:ℝ)+(-1)^n/n) := by
  refine p093_l36.mpr ⟨1,one_pos,fun n => ⟨2*n+4,by omega,2*n+2,by omega,?_⟩⟩
  have h (k : ℕ) : (-1:ℝ)^(2*n+2*k) = 1 := by rw [pow_add]; norm_num [pow_mul]
  rw [show (-1:ℝ)^(2*n+4) = 1 from h 2,show (-1:ℝ)^(2*n+2) = 1 from h 1]
  push_cast
  apply le_trans _ (le_abs_self _)
  linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (show (1:ℝ) ≤ 2*n+2 by linarith [Nat.cast_nonneg (α := ℝ) n]),
    show (0:ℝ) < 1/(2*n+4) by positivity]
-- 98:28-30 LogarithmsNotCauchy
theorem exercise_3_5_3_c : ¬ CauchySeq (fun n : ℕ => Real.log n) := by
  refine p093_l36.mpr ⟨Real.log 2,Real.log_pos (by norm_num),fun n =>
    ⟨2*(n+1),by omega,n+1,by omega,?_⟩⟩
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity),add_sub_cancel_right]
  exact le_abs_self _

-- 98:36-37 CauchyArithmetic
theorem exercise_3_5_4 (h : CauchySeq x) (g : CauchySeq y) : CauchySeq (x+y) ∧ CauchySeq (x*y) := by
  obtain ⟨A,p,r⟩ := lemma_3_5_4 h
  obtain ⟨B,q,s⟩ := lemma_3_5_4 g
  suffices t : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      |(x+y) m-(x+y) n| < ε ∧ |(x*y) m-(x*y) n| < ε by
    constructor <;> apply definition_3_5_1.mpr <;> intro ε he <;>
      obtain ⟨N,k⟩ := t ε he <;> refine ⟨N,fun m hm n hn => ?_⟩
    · exact (k m hm n hn).1
    · exact (k m hm n hn).2
  intro ε he
  let d := ε/(2+A+B)
  have hd : 0 < d := by unfold d; positivity
  have eq : d*(2+A+B) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨i,l⟩ := definition_3_5_1.mp h d hd
  obtain ⟨j,k⟩ := definition_3_5_1.mp g d hd
  refine ⟨i+j+1,fun m hm n hn => ?_⟩
  have u := l m (by omega) n (by omega)
  have v := k m (by omega) n (by omega)
  constructor
  · simp only [Pi.add_apply]
    rw [show x m+y m-(x n+y n) = x m-x n+(y m-y n) by ring]
    exact (abs_add_le _ _).trans_lt (by nlinarith)
  · simp only [Pi.mul_apply]
    rw [show x m*y m-x n*y n = x m*(y m-y n)+(x m-x n)*y n by ring]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul,abs_mul]
    nlinarith [mul_le_mul (r m (by omega)) v.le (abs_nonneg _) p.le,
      mul_le_mul u.le (s n (by omega)) (abs_nonneg _) hd.le]

-- 98:39-39 RootStepsNotEnough
theorem exercise_3_5_5 : Lim (fun n => |Real.sqrt ((n:ℝ)+1)-Real.sqrt n|) 0 ∧
    ¬ CauchySeq (fun n : ℕ => Real.sqrt n) :=
  ⟨by simpa using exercise_3_2_9.1.abs,mt theorem_3_5_5.mpr
    (escapes (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))⟩
-- 376:33-33 QuadruplingRootGap
theorem hint_3_5_5 (n : ℕ) : Real.sqrt (4*n)-Real.sqrt n = Real.sqrt n := by
  rw [Real.sqrt_mul (by norm_num),show Real.sqrt 4 = 2 by
    nlinarith [Real.sqrt_nonneg 4,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 4)]]
  ring
-- 98:41-45 FixedLagCounterexample
theorem exercise_3_5_6 (p : ℕ) : ¬ CauchySeq p082_l26 ∧
    Lim (fun n => |p082_l26 (n+p)-p082_l26 n|) 0 := by
  refine ⟨example_3_5_6_c.1,?_⟩
  suffices t : Lim (fun n => p082_l26 (n+p)-p082_l26 n) 0 by simpa using t.abs
  induction p with
  | zero => simp only [add_zero,sub_self]; exact tendsto_const_nhds
  | succ p ih =>
    have t := ih.add ((theorem_3_1_9 (p+1)).mpr example_3_1_6_a)
    rw [zero_add] at t
    apply t.congr'
    filter_upwards with n
    rw [← Nat.add_assoc,harmStep]
    simp only [definition_3_1_8,Nat.cast_add,Nat.cast_one]; ring
-- 98:46-47 IntegerCauchyStabilizes
theorem exercise_3_5_7 (h : CauchySeq x) (g : ∀ n ≥ 1, ∃ a : ℤ, x n = a) :
    ∃ c : ℤ, ∀ᶠ n in atTop, x n = c := by
  obtain ⟨k,t⟩ := definition_3_5_1.mp h 1 one_pos
  obtain ⟨a,p⟩ := g (k+1) (by omega)
  refine ⟨a,?_⟩
  filter_upwards [eventually_ge_atTop (k+1)] with n hn
  obtain ⟨b,q⟩ := g n (by omega)
  have s := t n (by omega) (k+1) (by omega)
  rw [q,p] at s
  have r : |b-a| < (1:ℤ) := by exact_mod_cast s
  have rr := abs_lt.mp r
  rw [q,show b = a by omega]
-- 98:49-49 IncreasingCauchyDirect
theorem exercise_3_5_8 (m : definition_3_3_1_a x) (g : definition_3_2_1 x) : CauchySeq x := by
  obtain ⟨M,_,k⟩ := g
  have b : BddAbove (x '' Ici 1) := ⟨M,by rintro _ ⟨n,hn,rfl⟩; exact (abs_le.mp (k n hn)).2⟩
  apply definition_3_5_1.mpr
  intro ε he
  obtain ⟨_,⟨j,hj,rfl⟩,t⟩ := exists_lt_of_lt_csSup (show (x '' Ici 1).Nonempty from ⟨_,1,Set.mem_Ici.mpr le_rfl,rfl⟩)
    (sub_lt_self _ he)
  have l (i) (hi : j ≤ i) := And.intro (m hj (le_trans hj hi) hi) (le_csSup b ⟨i,le_trans hj hi,rfl⟩)
  exact ⟨j,fun i hi n hn => abs_lt.mpr (by constructor <;> linarith [l i hi,l n hn])⟩
-- 98:51-53 GeometricDifferenceCauchy
theorem exercise_3_5_9 (p : 0 < r) (q : r < 1) (s : ∀ n ≥ 1, |x (n+1)-x n| < r^n) :
    CauchySeq x := by
  have t : CauchySeq (definition_3_1_8 x 1) := by
    apply cauchySeq_of_le_geometric r r q
    intro n
    rw [dist_comm,Real.dist_eq,mul_comm,← pow_succ]
    exact (s _ (by omega)).le
  obtain ⟨_,l⟩ := theorem_3_5_5.mpr t
  exact ((theorem_3_1_9 1).mp l).cauchySeq

abbrev BoundedNonCauchy := @exercise_3_5_1
abbrev SuccessorRatioCauchy := @exercise_3_5_2_a
abbrev FactorialSumsCauchy := @exercise_3_5_2_b
abbrev OppositeSignsDistance := @hint_3_5_3_a
abbrev SignsNotCauchy := @exercise_3_5_3_a
abbrev PerturbedIndexNotCauchy := @exercise_3_5_3_b
abbrev LogarithmsNotCauchy := @exercise_3_5_3_c
abbrev CauchyArithmetic := @exercise_3_5_4
abbrev RootStepsNotEnough := @exercise_3_5_5
abbrev QuadruplingRootGap := @hint_3_5_5
abbrev FixedLagCounterexample := @exercise_3_5_6
abbrev IntegerCauchyStabilizes := @exercise_3_5_7
abbrev IncreasingCauchyDirect := @exercise_3_5_8
abbrev GeometricDifferenceCauchy := @exercise_3_5_9

end
end Bartle.RealAnalysis.Chapter03
