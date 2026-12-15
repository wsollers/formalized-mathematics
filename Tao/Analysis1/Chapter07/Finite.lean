import Tao.Analysis1.Chapter03.Counting
import Tao.Analysis1.Chapter06.Laws
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Logic.Equiv.Fin.Basic

/-! §7.1. A finite assignment can be extended arbitrarily off its interval. -/

noncomputable section
namespace Tao.Analysis1.Chapter07
open Finset Chapter03

-- 172:13-32 Sum the offsets from zero through the last available integer label.
def definition_7_1_1 (m n : ℤ) (a : ℤ → ℝ) :=
  ∑ i ∈ range (n + 1 - m).toNat, a (m + i)
abbrev IntervalTotal := definition_7_1_1

-- 172:13-18 The value depends only on the assigned entries, and every assignment extends.
theorem definition_7_1_1_domain (m n : ℤ) (f : Set.Icc m n → ℝ) :
    ∃ a : ℤ → ℝ, (∀ i : Set.Icc m n, a i = f i) ∧
      ∀ b : ℤ → ℝ, (∀ i : Set.Icc m n, b i = f i) → IntervalTotal m n a = IntervalTotal m n b := by
  let a (i : ℤ) := if h : i ∈ Set.Icc m n then f ⟨i,h⟩ else 0
  have ha (i : Set.Icc m n) : a i = f i := by simp only [a,dif_pos i.property]
  refine ⟨a,ha,fun b hb => sum_congr rfl fun i hi => ?_⟩
  rw [mem_range] at hi
  let j : Set.Icc m n := ⟨m+i,by rw [Set.mem_Icc]; omega⟩
  exact (ha j).trans (hb j).symm
abbrev IntervalAssignmentExtension := definition_7_1_1_domain

-- 172:19-32 Empty and successor clauses include the step from m−1 to m.
theorem definition_7_1_1_rec (m n : ℤ) (a : ℤ → ℝ) :
    (n < m → IntervalTotal m n a = 0) ∧
    (m - 1 ≤ n → IntervalTotal m (n+1) a = IntervalTotal m n a + a (n+1)) := by
  unfold IntervalTotal definition_7_1_1
  constructor
  · intro h; simp [show (n+1-m).toNat = 0 by omega]
  · intro h
    rw [show (n+1+1-m).toNat = (n+1-m).toNat+1 by omega, sum_range_succ,
      show m + ((n+1-m).toNat : ℤ) = n+1 by omega]
abbrev IntervalTotalRecursion := definition_7_1_1_rec

-- 172:33-173:9 Two empty intervals followed by one, two and three terms.
theorem p172_l33 (m : ℤ) (a : ℤ → ℝ) :
    IntervalTotal m (m-2) a = 0 ∧ IntervalTotal m (m-1) a = 0 ∧
    IntervalTotal m m a = a m ∧ IntervalTotal m (m+1) a = a m + a (m+1) ∧
    IntervalTotal m (m+2) a = a m + a (m+1) + a (m+2) := by
  have h : IntervalTotal m m a = a m := by simp [IntervalTotal,definition_7_1_1]
  have k := (IntervalTotalRecursion m m a).2 (by omega)
  rw [h] at k
  refine ⟨(IntervalTotalRecursion ..).1 (by omega), (IntervalTotalRecursion ..).1 (by omega),
    h,k,?_⟩
  rw [show m+2=m+1+1 by omega, (IntervalTotalRecursion ..).2 (by omega), k]
abbrev FirstIntervalTotals := p172_l33

-- 173:10-22 The five-term expression can be replaced by its value in any predicate.
theorem remark_7_1_2 (P : ℝ → Prop) :
    (1+2+3+4+5 : ℝ) = 15 ∧ (P (1+2+3+4+5) ↔ P 15) := by norm_num
abbrev SubstituteFiveTermValue := remark_7_1_2

-- 173:23-36 Renaming the summation variable does not change the total.
theorem remark_7_1_3 (m n : ℤ) (a : ℤ → ℝ) :
    IntervalTotal m n (fun i => a i) = IntervalTotal m n (fun j => a j) := rfl
abbrev RenameFiniteSummationIndex := remark_7_1_3

-- 180:48-49 Induct on distance from the chosen lower endpoint, which need not be zero.
theorem exercise_7_1_1_hint (m : ℤ) (P : ℤ → Prop) (h : P m)
    (step : ∀ n ≥ m, P n → P (n+1)) (n : ℤ) (hn : m ≤ n) : P n := by
  have aux (j : ℕ) : P (m+j) := by
    induction j with
    | zero => simpa using h
    | succ j ih => simpa [add_assoc] using step (m+j) (by omega) ih
  simpa only [show m+((n-m).toNat:ℤ) = n by omega] using aux (n-m).toNat
abbrev InductFromIntegerEndpoint := exercise_7_1_1_hint

-- 173:39-52 Split after n, taking n+1 as the first index of the second block.
theorem lemma_7_1_4_a (m n p : ℤ) (a : ℤ → ℝ) (hm : m ≤ n) (hp : n < p) :
    IntervalTotal m n a + IntervalTotal (n+1) p a = IntervalTotal m p a := by
  apply InductFromIntegerEndpoint n (fun q => IntervalTotal m n a +
    IntervalTotal (n+1) q a = IntervalTotal m q a) _ _ p hp.le
  · rw [(IntervalTotalRecursion (n+1) n a).1 (by omega),add_zero]
  · intro q hq ih
    rw [(IntervalTotalRecursion (n+1) q a).2 (by omega),
      (IntervalTotalRecursion m q a).2 (by omega),← add_assoc,ih]
abbrev JoinIntegerIntervals := lemma_7_1_4_a

-- 173:53-62 Translate both endpoints by any integer and undo that translation on the terms.
theorem lemma_7_1_4_b (m n k : ℤ) (a : ℤ → ℝ) (_ : m ≤ n) :
    IntervalTotal m n a = IntervalTotal (m+k) (n+k) (fun j => a (j-k)) := by
  unfold IntervalTotal definition_7_1_1
  rw [show n+k+1-(m+k)=n+1-m by omega]
  exact sum_congr rfl fun i _ => congrArg a (by omega)
abbrev TranslateIntegerInterval := lemma_7_1_4_b

-- 174:4-21 Sum two sequences term by term.
theorem lemma_7_1_4_c (m n : ℤ) (a b : ℤ → ℝ) (_ : m ≤ n) :
    IntervalTotal m n (fun i => a i+b i) = IntervalTotal m n a + IntervalTotal m n b :=
  sum_add_distrib
abbrev AddIntervalTotals := lemma_7_1_4_c

-- 174:22-34 Factor out an arbitrary real scalar.
theorem lemma_7_1_4_d (m n : ℤ) (a : ℤ → ℝ) (c : ℝ) (_ : m ≤ n) :
    IntervalTotal m n (fun i => c*a i) = c*IntervalTotal m n a := (mul_sum ..).symm
abbrev ScaleIntervalTotal := lemma_7_1_4_d

-- 174:35-47 Bound the magnitude of an interval total by the total of the magnitudes.
theorem lemma_7_1_4_e (m n : ℤ) (a : ℤ → ℝ) (_ : m ≤ n) :
    |IntervalTotal m n a| ≤ IntervalTotal m n (fun i => |a i|) :=
  abs_sum_le_sum_abs ..
abbrev IntervalTriangleBound := lemma_7_1_4_e

-- 174:48-59 Only comparisons on the interval are needed.
theorem lemma_7_1_4_f (m n : ℤ) (a b : ℤ → ℝ) (_ : m ≤ n)
    (h : ∀ i, m ≤ i → i ≤ n → a i ≤ b i) : IntervalTotal m n a ≤ IntervalTotal m n b := by
  refine sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  exact h _ (by omega) (by omega)
abbrev CompareIntervalTotals := lemma_7_1_4_f

-- 180:48-49 All six interval rules, using induction for concatenation.
theorem exercise_7_1_1 (m n p k : ℤ) (a b : ℤ → ℝ) (c : ℝ) (h : m ≤ n) :
    (n < p → IntervalTotal m n a + IntervalTotal (n+1) p a = IntervalTotal m p a) ∧
    IntervalTotal m n a = IntervalTotal (m+k) (n+k) (fun j => a (j-k)) ∧
    IntervalTotal m n (fun i => a i+b i) = IntervalTotal m n a + IntervalTotal m n b ∧
    IntervalTotal m n (fun i => c*a i) = c*IntervalTotal m n a ∧
    |IntervalTotal m n a| ≤ IntervalTotal m n (fun i => |a i|) ∧
    ((∀ i, m ≤ i → i ≤ n → a i ≤ b i) → IntervalTotal m n a ≤ IntervalTotal m n b) :=
  ⟨lemma_7_1_4_a m n p a h, lemma_7_1_4_b m n k a h, lemma_7_1_4_c m n a b h,
    lemma_7_1_4_d m n a c h, lemma_7_1_4_e m n a h, lemma_7_1_4_f m n a b h⟩
abbrev IntegerSumRules := exercise_7_1_1

-- 178:4-13 An interval total is the finite set sum on the closed interval of integers.
theorem proposition_7_1_11_d (n m : ℤ) (a : ℤ → ℝ) (_ : n ≤ m) :
    IntervalTotal n m a = ∑ i ∈ Icc n m, a i := by
  refine sum_bij (fun i _ => n+(i:ℤ)) ?_ ?_ ?_ (by intros; rfl)
  · intro i hi; rw [mem_range] at hi; rw [mem_Icc]; omega
  · intros; omega
  · intro j hj; rw [mem_Icc] at hj
    exact ⟨(j-n).toNat,mem_range.mpr (by omega),by omega⟩
abbrev IntervalAsSetSum := proposition_7_1_11_d

end Tao.Analysis1.Chapter07
