import Tao.Analysis2.Chapter04.ShiftedCoefficients
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Exercise 4.2.8(e), PDF 86. Sum the absolute binomial rows at
|b−a|+|x−b| to justify Fubini, then evaluate the two orders of summation. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Chapter03 Set Filter Topology

variable {a b r s x : ℝ} {E : Set ℝ} {f : ℝ → ℝ} {c : ℕ → ℝ}

/-- For an absolutely summable array, convert both iterated sums to
ordered partial sums. Fubini identifies the value of the column sum. -/
lemma orderedSumByColumns {A : ℕ × ℕ → ℝ} {L : ℝ} (summable : Summable A)
    (rows : NumericalSeriesSumsTo (fun n => ∑' m, A (n,m)) L) :
    AbsolutelyConvergentNumericalSeries (fun m => ∑' n, A (n,m)) ∧
    NumericalSeriesSumsTo (fun m => ∑' n, A (n,m)) L := by
  have columns : Summable (fun m => ∑' n, A (n,m)) := summable.prod_symm.prod
  have interchange : (∑' m, ∑' n, A (n,m)) = ∑' n, ∑' m, A (n,m) :=
    Summable.tsum_comm (f := fun n m => A (n,m)) summable
  have value : (∑' n, ∑' m, A (n,m)) = L :=
    tendsto_nhds_unique summable.prod.hasSum.tendsto_sum_nat rows
  refine ⟨⟨_, columns.abs.hasSum.tendsto_sum_nat⟩, ?_⟩
  rw [← value, ← interchange]
  exact columns.hasSum.tendsto_sum_nat

def binomialArray (c : ℕ → ℝ) (a b x : ℝ) (p : ℕ × ℕ) :=
  if p.2 ≤ p.1 then c p.1 * translated a b p.1 p.2 * (x-b)^p.2 else 0

theorem binomialRowZero (c : ℕ → ℝ) (a b x : ℝ) (n m : ℕ) (hm : m ∉ Finset.range (n+1)) :
    binomialArray c a b x (n,m) = 0 := by
  rw [Finset.mem_range] at hm
  exact if_neg (show ¬ m ≤ n by omega)

theorem binomialRow (c : ℕ → ℝ) (a b x : ℝ) (n : ℕ) :
    (∑' m, binomialArray c a b x (n,m)) = terms a c x n := by
  rw [tsum_eq_sum (binomialRowZero c a b x n),terms,PowerTerm,definition_4_1_1,
    exercise_4_2_5 a b x,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [binomialArray,if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hm)),mul_assoc]

theorem absoluteBinomialRow (c : ℕ → ℝ) (a b x : ℝ) (n : ℕ) :
    (∑' m, |binomialArray c a b x (n,m)|) =
      |terms a c (a+(|b-a|+|x-b|)) n| := by
  rw [tsum_eq_sum (s := Finset.range (n+1)) (fun m hm => by
    rw [binomialRowZero c a b x n m hm,abs_zero])]
  rw [terms,PowerTerm,definition_4_1_1,add_sub_cancel_left,abs_mul,abs_pow,
    abs_of_nonneg (add_nonneg (abs_nonneg (b-a)) (abs_nonneg (x-b)))]
  have he := exercise_4_2_5 0 |b-a| (|b-a|+|x-b|) n
  rw [sub_zero] at he
  simp only [add_sub_cancel_left] at he
  rw [he,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [binomialArray,if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hm)),
    abs_mul,abs_mul,abs_pow,absTranslated,mul_assoc]

theorem binomialColumn (m : ℕ) (hc : Summable (fun n => binomialArray c a b x (n,m))) :
    (∑' n, binomialArray c a b x (n,m)) = terms b (shiftedCoefficients c a b) x m := by
  rw [← hc.sum_add_tsum_nat_add m]
  have he : (∑ n ∈ Finset.range m, binomialArray c a b x (n,m)) = 0 :=
    Finset.sum_eq_zero (fun n hn => if_neg (not_le.mpr (Finset.mem_range.mp hn)))
  rw [he,zero_add,terms,PowerTerm,definition_4_1_1,shiftedCoefficients,← tsum_mul_right]
  apply tsum_congr
  intro i
  rw [binomialArray,if_pos (show m ≤ i+m by omega),translatedSeries]

theorem exercise_4_2_8_e (h : Expansion E f a r c) (hs : centered b s ⊆ centered a r)
    (hx : x ∈ centered b s) :
    AbsolutelyConvergentNumericalSeries (terms b (shiftedCoefficients c a b) x) ∧
    NumericalSeriesSumsTo (terms b (shiftedCoefficients c a b) x) (f x) := by
  have hx' := memCentered.mp hx
  have hd := (exercise_4_2_8_a ((abs_nonneg _).trans_lt hx') hs).1
  rw [abs_sub_comm] at hd
  have hp : a+(|b-a|+|x-b|) ∈ centered a r := by
    rw [memCentered,add_sub_cancel_left,abs_of_nonneg (by positivity)]
    linarith
  have hsum : Summable (binomialArray c a b x) := by
    rw [← summable_abs_iff]
    refine (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr ⟨fun n => ?_,?_⟩
    · exact (summable_of_ne_finset_zero (binomialRowZero c a b x n)).abs
    · have hh := (summableOfAbsoluteSeries (theorem_4_1_6_b (h.inside hp))).abs
      exact hh.congr (fun n => (absoluteBinomialRow c a b x n).symm)
  have rows : (fun n => ∑' m, binomialArray c a b x (n,m)) = terms a c x :=
    funext (binomialRow c a b x)
  have columns : (fun m => ∑' n, binomialArray c a b x (n,m)) =
      terms b (shiftedCoefficients c a b) x :=
    funext fun m => binomialColumn m (hsum.prod_symm.prod_factor m)
  rw [← columns]
  apply orderedSumByColumns hsum
  rw [rows]
  exact h.2.2.2 x (hs hx)

abbrev RecenterPowerSeries := @exercise_4_2_8_e

end

end Tao.Analysis2.Chapter04
