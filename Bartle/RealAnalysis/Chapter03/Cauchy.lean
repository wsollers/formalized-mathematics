import Bartle.RealAnalysis.Chapter03.Bisection
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace Bartle.RealAnalysis.Chapter03
noncomputable section
open Filter Topology Set Finset
variable {x y : SeqR} {a b r : ℝ}

-- 93:3-5 CauchyPairs
theorem definition_3_5_1 : CauchySeq x ↔
    ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, |x m-x n| < ε := by
  simp only [Metric.cauchySeq_iff,Real.dist_eq]
-- 93:15-32 ReciprocalCauchy
theorem example_3_5_2_a : CauchySeq (fun n : ℕ => 1/(n:ℝ)) := example_3_1_6_a.cauchySeq
-- 93:36-52 NonCauchyPairs
theorem p093_l36 : ¬ CauchySeq x ↔
    ∃ ε : ℝ, 0 < ε ∧ ∀ N, ∃ m ≥ N, ∃ n ≥ N, ε ≤ |x m-x n| := by
  rw [definition_3_5_1]; push Not; rfl
-- 93:34-46 AlternatingOffsetsNotCauchy
theorem example_3_5_2_b : ¬ CauchySeq (fun n : ℕ => 1+(-1:ℝ)^n) := by
  refine p093_l36.mpr ⟨2,by norm_num,fun N => ⟨2*N,by omega,2*N+1,by omega,?_⟩⟩
  norm_num [pow_succ,pow_mul]
-- 93:57-66 ConvergentCauchy
theorem lemma_3_5_3 (h : Lim x a) : CauchySeq x := h.cauchySeq
-- 94:6-13 CauchyBounded
theorem lemma_3_5_4 (h : CauchySeq x) : definition_3_2_1 x :=
  p072_l98.mpr (h.isBounded_range.subset (image_subset_range _ _))
-- 94:16-45 CauchyCriterion
theorem theorem_3_5_5 : p066_l31 x ↔ CauchySeq x := by
  refine ⟨fun ⟨_,h⟩ => h.cauchySeq,fun h => ?_⟩
  obtain ⟨f,m,a,k⟩ := theorem_3_4_8 (lemma_3_5_4 h)
  exact ⟨a,tendsto_nhds_of_cauchySeq_of_subseq h m.tendsto_atTop k⟩

-- 96:23-28 ContractionConstant
def definition_3_5_7 (x : SeqR) (r : ℝ) :=
  0 < r ∧ r < 1 ∧ ∀ n ≥ 1, |x (n+2)-x (n+1)| ≤ r*|x (n+1)-x n|

-- 96:33-39 GeometricSteps
theorem p096_l33 (h : definition_3_5_7 x r) (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    dist (x (k+n)) (x (k+1+n)) ≤ |x (n+1)-x n| * r^k := by
  induction k with
  | zero => simp [Nat.add_comm 1,Real.dist_eq,abs_sub_comm]
  | succ k ih =>
    rw [dist_comm,Real.dist_eq,show k+1+1+n = k+n+2 by omega,show k+1+n = k+n+1 by omega]
    rw [dist_comm,Real.dist_eq,show k+1+n = k+n+1 by omega] at ih
    refine (h.2.2 (k+n) (by omega)).trans ((mul_le_mul_of_nonneg_left ih h.1.le).trans_eq ?_)
    rw [pow_succ]; ring

-- 96:30-53 ContractiveConvergence
theorem theorem_3_5_8 (h : definition_3_5_7 x r) : CauchySeq x ∧ p066_l31 x := by
  have t : CauchySeq (definition_3_1_8 x 1) := cauchySeq_of_le_geometric r _ h.2.1 (p096_l33 h 1 le_rfl)
  obtain ⟨a,l⟩ := theorem_3_5_5.mpr t
  have g := (theorem_3_1_9 1).mp l
  exact ⟨g.cauchySeq,a,g⟩
-- 96:62-97:12 InitialErrorEstimate
theorem corollary_3_5_9_i (h : definition_3_5_7 x r) (t : Lim x a) (n : ℕ) (hn : 1 ≤ n) :
    |a-x n| ≤ r^(n-1)/(1-r)*|x 2-x 1| := by
  have g := dist_le_of_le_geometric_of_tendsto r _ h.2.1 (p096_l33 h 1 le_rfl)
    ((theorem_3_1_9 1).mpr t) (n-1)
  simp only [definition_3_1_8,Nat.sub_add_cancel hn,Real.dist_eq] at g
  rw [abs_sub_comm a]
  exact g.trans_eq (by ring)
-- 97:7-30 LastStepError
theorem corollary_3_5_9_ii (h : definition_3_5_7 x r) (t : Lim x a) (n : ℕ) (hn : 2 ≤ n) :
    |a-x n| ≤ r/(1-r)*|x n-x (n-1)| := by
  have g := dist_le_of_le_geometric_of_tendsto r _ h.2.1 (p096_l33 h (n-1) (by omega))
    ((theorem_3_1_9 (n-1)).mpr t) 1
  simp only [definition_3_1_8,show 1+(n-1) = n by omega,show n-1+1 = n by omega,Real.dist_eq] at g
  rw [abs_sub_comm a]
  exact g.trans_eq (by ring)

theorem averageLimit (p : 0 < r) (q : r < 1)
    (s : ∀ n ≥ 1, x (n+2) = (1-r)*x (n+1)+r*x n) :
    Lim x ((x 2+r*x 1)/(1+r)) := by
  have c : definition_3_5_7 x r := by
    refine ⟨p,q,fun n hn => ?_⟩
    rw [s n hn,show (1-r)*x (n+1)+r*x n-x (n+1) = r*(x n-x (n+1)) by ring,
      abs_mul,abs_of_pos p,abs_sub_comm]
  obtain ⟨l,t⟩ := (theorem_3_5_8 c).2
  have e (n) (hn : 1 ≤ n) : x (n+1)+r*x n = x 2+r*x 1 := by
    induction n,hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [s n hn]; linarith
  have f := tendsto_nhds_unique (((theorem_3_1_9 1).mpr t).add (t.const_mul r))
    ((tendsto_const_nhds (x := x 2+r*x 1)).congr' (eventually_atTop.mpr ⟨1,fun n hn => (e n hn).symm⟩))
  convert t using 2
  rw [div_eq_iff (by positivity)]; linarith

-- 98:55-56 MeanOfPredecessors
theorem exercise_3_5_10 (_ : x 1 < x 2) (s : ∀ n ≥ 1, x (n+2) = (x n+x (n+1))/2) :
    Lim x (x 1/3+2*x 2/3) := by
  convert averageLimit (x := x) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    (fun n hn => by linarith [s n hn]) using 2; ring
-- 98:58-61 WeightedPredecessors
theorem exercise_3_5_11 (_ : x 1 < x 2) (s : ∀ n ≥ 1, x (n+2) = x (n+1)/3+2*x n/3) :
    Lim x (2*x 1/5+3*x 2/5) := by
  convert averageLimit (x := x) (by norm_num : (0:ℝ) < 2/3) (by norm_num)
    (fun n hn => by linarith [s n hn]) using 2; ring

-- 94:49-95:53 AveragingExample
theorem example_3_5_6_a (e : x 1 = 1) (g : x 2 = 2) (s : ∀ n ≥ 1, x (n+2) = (x n+x (n+1))/2) :
    (∀ n ≥ 1, x n ∈ Icc (1:ℝ) 2 ∧ |x n-x (n+1)| = 1/2^(n-1)) ∧
    ¬ definition_3_3_1 x ∧ CauchySeq x ∧ Lim x (5/3) := by
  have t : Lim x (5/3) := by convert exercise_3_5_10 (by linarith : x 1 < x 2) s using 2; linarith
  refine ⟨?_,turns _ 2 1 (by decide) le_rfl (by linarith [s 1 le_rfl]) (by linarith),t.cauchySeq,t⟩
  have k (n) (hn : 1 ≤ n) : x n ∈ Icc (1:ℝ) 2 ∧ x (n+1) ∈ Icc (1:ℝ) 2 ∧
      |x n-x (n+1)| = 1/2^(n-1) := by
    induction n,hn using Nat.le_induction with
    | base => norm_num [e,g]
    | succ n hn ih =>
      refine ⟨ih.2.1,⟨?_,?_⟩,?_⟩
      · linarith [s n hn,ih.1.1,ih.2.1.1]
      · linarith [s n hn,ih.1.2,ih.2.1.2]
      rw [s n hn,show x (n+1)-(x n+x (n+1))/2 = -(x n-x (n+1))/2 by ring,
        abs_div,abs_neg,ih.2.2,abs_of_pos (by norm_num : (0:ℝ) < 2),
        show n+1-1 = n-1+1 by omega,pow_succ]; ring
  exact fun n hn => ⟨(k n hn).1,(k n hn).2.2⟩

-- 95:36-53 OddMeanFormula
theorem p095_l36 (e : x 1 = 1) (g : x 2 = 2) (s : ∀ n ≥ 1, x (n+2) = (x n+x (n+1))/2)
    (n : ℕ) : x (2*n+1) = 1+2/3*(1-1/4^n) ∧ x (2*n+2) = 5/3+1/(3*4^n) := by
  induction n with
  | zero => norm_num [e,g]
  | succ n ih =>
    rw [show 2*(n+1)+2 = 2*n+2+2 by omega,show 2*(n+1)+1 = 2*n+1+2 by omega,
      s (2*n+2) (by omega),s (2*n+1) (by omega),ih.1,ih.2,pow_succ]
    constructor <;> ring

def factSum (a : ℝ) (n : ℕ) := ∑ i ∈ range n, a^i/((i+1).factorial:ℝ)

theorem factSteps (p : |a| = 1) (n : ℕ) :
    dist (factSum a n) (factSum a (n+1)) ≤ 1*(1/2:ℝ)^n := by
  have h : (2:ℝ)^n ≤ (Nat.factorial (n+1) : ℝ) := by
    exact_mod_cast (show 2^n ≤ (n+1).factorial by
      simpa [Nat.add_comm] using (Nat.factorial_mul_pow_le_factorial (m := 1) (n := n)))
  simp only [factSum,sum_range_succ,Real.dist_eq,sub_add_cancel_left,abs_neg,abs_div,abs_pow,p,one_pow,
    Nat.abs_cast,one_mul,div_pow]
  exact one_div_le_one_div_of_le (by positivity) h

-- 95:54-78 AlternatingFactorials
theorem example_3_5_6_b : ¬ definition_3_3_1 (factSum (-1)) ∧ CauchySeq (factSum (-1)) ∧
    Lim (factSum (-1)) (1-1/Real.exp 1) ∧
    (∀ n ≥ 1, |factSum (-1) n-(1-1/Real.exp 1)| ≤ 1/2^(n-1)) ∧
    |(1-1/Real.exp 1)-0.632120559| < 0.000000001 := by
  have t : Lim (factSum (-1)) (1-1/Real.exp 1) := by
    have g := (NormedSpace.expSeries_div_hasSum_exp (-1:ℝ)).tendsto_sum_nat
    rw [← Real.exp_eq_exp_ℝ,Real.exp_neg] at g
    rw [one_div]
    apply ((tendsto_const_nhds (x := (1:ℝ))).sub ((tendsto_add_atTop_iff_nat 1).mpr g)).congr'
    filter_upwards with n
    rw [sum_range_succ']
    simp [factSum,pow_succ,neg_div]
  refine ⟨turns _ 1 2 le_rfl (by decide) (by norm_num [factSum,sum_range_succ,Nat.factorial])
    (by norm_num [factSum,sum_range_succ,Nat.factorial]),t.cauchySeq,t,?_,?_⟩
  · intro n hn
    have g := dist_le_of_le_geometric_of_tendsto (1/2) 1 (by norm_num) (factSteps (by norm_num : |(-1:ℝ)| = 1)) t n
    rw [Real.dist_eq,div_pow,one_pow] at g
    exact g.trans_eq (by obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn; rw [Nat.add_sub_cancel_left,
      Nat.add_comm,pow_succ]; ring)
  · have p := Real.exp_pos 1
    rw [abs_lt]
    constructor <;> field_simp <;> linarith [Real.exp_one_gt_d9,Real.exp_one_lt_d9]

-- 96:3-19 HarmonicNotCauchy
theorem example_3_5_6_c : ¬ CauchySeq p082_l26 ∧ p066_l32 p082_l26 :=
  ⟨mt theorem_3_5_5.mpr example_3_3_3_b.2.2,example_3_3_3_b.2.2⟩
-- 96:16-17 LastSummandEquality
theorem p096_l16_counterexample : p082_l26 2-p082_l26 1 = 1/2 := by
  norm_num [p082_l26,harmonic,sum_range_succ]
-- 96:16-17 HarmonicTailLower
theorem p096_l16_corrected (n m : ℕ) (h : n < m) :
    ((m:ℝ)-n)/m ≤ p082_l26 m-p082_l26 n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h.le
  simp only [p082_l26,harmonic,sum_range_add,Rat.cast_add,add_sub_cancel_left,Rat.cast_sum,
    Rat.cast_inv,Rat.cast_natCast]
  calc
    _ = ∑ _i ∈ range k, 1/((n+k:ℕ):ℝ) := by simp [div_eq_mul_inv]
    _ ≤ _ := sum_le_sum fun i hi => by
      rw [← one_div (((n+i+1:ℕ):ℝ))]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast
        (show n+i+1 ≤ n+k by have := mem_range.mp hi; omega))

abbrev CauchyPairs := @definition_3_5_1
abbrev ReciprocalCauchy := @example_3_5_2_a
abbrev NonCauchyPairs := @p093_l36
abbrev AlternatingOffsetsNotCauchy := @example_3_5_2_b
abbrev ConvergentCauchy := @lemma_3_5_3
abbrev CauchyBounded := @lemma_3_5_4
abbrev CauchyCriterion := @theorem_3_5_5
abbrev ContractionConstant := @definition_3_5_7
abbrev GeometricSteps := @p096_l33
abbrev ContractiveConvergence := @theorem_3_5_8
abbrev InitialErrorEstimate := @corollary_3_5_9_i
abbrev LastStepError := @corollary_3_5_9_ii
abbrev MeanOfPredecessors := @exercise_3_5_10
abbrev WeightedPredecessors := @exercise_3_5_11
abbrev AveragingExample := @example_3_5_6_a
abbrev OddMeanFormula := @p095_l36
abbrev AlternatingFactorials := @example_3_5_6_b
abbrev HarmonicNotCauchy := @example_3_5_6_c
abbrev LastSummandEquality := @p096_l16_counterexample
abbrev HarmonicTailLower := @p096_l16_corrected

end
end Bartle.RealAnalysis.Chapter03
