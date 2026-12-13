import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! §3.2. In shifted ranges, the summand at `k` uses the book's index `k+1`. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Finset

variable {ι κ : Type*}

theorem p127_l09 [Fintype ι] (a : ι → ℝ) (e : Equiv.Perm ι) :
    ∑ i, a (e i) = ∑ i, a i := by
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

abbrev FiniteSumPermutation := @p127_l09

theorem p127_l09_group [DecidableEq κ] (I : Finset ι) (J : Finset κ)
    (g : ι → κ) (hg : ∀ i ∈ I, g i ∈ J) (a : ι → ℝ) :
    (∑ j ∈ J, ∑ i ∈ I with g i = j, a i) = ∑ i ∈ I, a i := by
  exact sum_fiberwise_of_maps_to hg a

abbrev FiniteSumGrouping := @p127_l09_group

/-- Define the sum symbolically; enumerating the primes is unnecessary. -/
theorem p127_l10 :
    StrictMono (Nat.nth Nat.Prime) ∧ (∀ k, Nat.Prime (Nat.nth Nat.Prime k)) ∧
    ∃! s : ℕ, s = ∑ k ∈ range (10 ^ 100), Nat.nth Nat.Prime k := by
  exact ⟨Nat.nth_strictMono Nat.infinite_setOf_prime,
    Nat.nth_mem_of_infinite Nat.infinite_setOf_prime, ⟨_, rfl, fun _ h => h⟩⟩

abbrev FirstGoogolPrimesHaveASum := p127_l10

theorem p127_l20 (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Icc 1 n, a i = ∑ k ∈ range n, a (k + 1) := by
  have h : Icc 1 n = Ico 1 (n + 1) := by
    ext k
    simp
  rw [h, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact sum_congr rfl fun k _ => congrArg a (Nat.add_comm 1 k)

abbrev OneBasedFiniteSum := p127_l20

theorem p128_l08 (I : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ I, a i) + (∑ i ∈ I, b i) = ∑ i ∈ I, (a i + b i) := by
  rw [sum_add_distrib]

abbrev FiniteSumAddition := @p128_l08

theorem p128_l17 (I : Finset ι) (a : ι → ℝ) (c : ℝ) :
    ∑ i ∈ I, c * a i = c * ∑ i ∈ I, a i := by
  rw [mul_sum]

abbrev FiniteSumScaling := @p128_l17

theorem p128_l24 (I : Finset ι) (J : Finset κ) (a : ι → ℝ) (b : κ → ℝ) :
    (∑ i ∈ I, a i) * (∑ j ∈ J, b j) = ∑ i ∈ I, ∑ j ∈ J, a i * b j ∧
    (∑ i ∈ I, ∑ j ∈ J, a i * b j) = ∑ j ∈ J, ∑ i ∈ I, a i * b j := by
  exact ⟨sum_mul_sum I J a b, sum_comm⟩

abbrev ProductOfFiniteSums := @p128_l24

theorem p128_l54 (n : ℕ) :
    ∑ k ∈ range n, ((k : ℝ) + 1) = (n : ℝ) * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

abbrev TriangularSum := p128_l54

theorem p128_l64 (n : ℕ) :
    (harmonic n : ℝ) = ∑ k ∈ range n, 1 / ((k : ℝ) + 1) := by
  simp [harmonic, Rat.cast_sum, one_div]

abbrev HarmonicSumRealCast := p128_l64

theorem p129_l11 (s : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range n, (s (k + 1) - s k) = s n - s 0 := by
  exact sum_range_sub s n

abbrev TelescopingDifferences := p129_l11

theorem p129_l33 (x : ℝ) (hx : 0 < x) :
    1 / (x * (x + 1)) = 1 / x - 1 / (x + 1) := by
  have hx' : 0 < x + 1 := by positivity
  field_simp
  ring

abbrev ConsecutiveReciprocalDifference := p129_l33

theorem example_3_1 (n : ℕ) :
    ∑ k ∈ range n, 1 / (((k : ℝ) + 1) * (k + 1 + 1)) = 1 - 1 / ((n : ℝ) + 1) := by
  calc
    _ = ∑ k ∈ range n, (1 / ((k : ℝ) + 1) - 1 / (k + 1 + 1)) :=
      sum_congr rfl fun _ _ => p129_l33 _ (by positivity)
    _ = _ := by
      simpa only [Nat.cast_zero, zero_add, div_one, Nat.cast_succ] using
        sum_range_sub' (fun k : ℕ => 1 / ((k : ℝ) + 1)) n

abbrev SumOfConsecutiveReciprocalProducts := example_3_1

/-- The expansion on the first line ends one summand early. -/
theorem p129_l30_counterexample :
    let a := fun k : ℕ => 1 / (((k : ℝ) + 1) * (k + 1 + 1))
    (∑ k ∈ range 5, a k) ≠ ∑ k ∈ range 4, a k := by
  intro a
  change (∑ k ∈ range (4 + 1), a k) ≠ ∑ k ∈ range 4, a k
  rw [sum_range_succ, ne_eq, add_eq_left]
  norm_num [a]

abbrev MissingFinalReciprocalProduct := p129_l30_counterexample

theorem p129_l30_corrected (n : ℕ) :
    let a := fun k : ℕ => 1 / (((k : ℝ) + 1) * (k + 1 + 1))
    (∑ k ∈ range (n + 1), a k) = (∑ k ∈ range n, a k) + 1 / ((n + 1 : ℝ) * (n + 1 + 1)) := by
  intro a
  exact sum_range_succ a n

abbrev IncludeFinalReciprocalProduct := p129_l30_corrected

theorem p130_l13 (r : ℝ) (n : ℕ) :
    (1 - r) * ∑ k ∈ range (n + 1), r ^ k = 1 - r ^ (n + 1) := by
  rw [mul_sum]
  calc
    _ = ∑ k ∈ range (n + 1), (r ^ k - r ^ (k + 1)) := by
      apply sum_congr rfl
      intro k _
      rw [pow_succ]
      ring
    _ = _ := by rw [sum_range_sub' (fun k => r ^ k), pow_zero]

abbrev GeometricTelescope := p130_l13

theorem p130_l07 (r : ℝ) (hr : r ≠ 1) (n : ℕ) :
    ∑ k ∈ range (n + 1), r ^ k = (1 - r ^ (n + 1)) / (1 - r) := by
  rw [eq_div_iff (sub_ne_zero.mpr hr.symm), mul_comm]
  exact p130_l13 r n

abbrev GeometricProgressionFormula := p130_l07

theorem p130_l11 (n : ℕ) :
    ∑ k ∈ range (n + 1), (1 : ℝ) ^ k = (n : ℝ) + 1 := by
  simp

abbrev UnitRatioProgression := p130_l11

theorem p130_l16 (a r : ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 1), a * r ^ k = a * ∑ k ∈ range (n + 1), r ^ k := by
  exact p128_l17 _ _ _

abbrev FactorGeometricInitialTerm := p130_l16

theorem p130_l35 (a b : ℕ → ℝ) (n : ℕ) :
    let s := fun k => ∑ i ∈ range k, a i
    ∑ k ∈ range (n + 1), a k * b k =
      (∑ k ∈ range n, s (k + 1) * (b k - b (k + 1))) + s (n + 1) * b n := by
  intro s
  have h := sum_range_by_parts b a (n + 1)
  simp only [smul_eq_mul, Nat.add_sub_cancel] at h
  calc
    _ = ∑ k ∈ range (n + 1), b k * a k := sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := by
      rw [h, sub_eq_neg_add, ← sum_neg_distrib, mul_comm (b n)]
      congr 1
      apply sum_congr rfl
      intro k _
      dsimp only [s]
      ring

abbrev AbelSummationByParts := p130_l35

theorem exercise_3_2_1 (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℝ) = (n : ℝ) * (n + 1) / 2 := by
  rw [p127_l20]
  simpa only [Nat.cast_succ] using p128_l54 n

abbrev OneBasedTriangularSum := exercise_3_2_1

theorem exercise_3_2_2 [DecidableEq ι] (a : ι → ℝ) :
    ∃! S : Finset ι → ℝ, S ∅ = 0 ∧ ∀ I i, i ∉ I → S (insert i I) = a i + S I := by
  refine ⟨fun I => ∑ i ∈ I, a i, ⟨sum_empty, fun _ _ hi => sum_insert hi⟩, ?_⟩
  rintro S ⟨he, hs⟩
  funext I
  induction I using Finset.induction_on with
  | empty => simpa only [sum_empty] using he
  | @insert i I hi ih => rw [hs I i hi, ih, sum_insert hi]

abbrev FiniteSumByCardinalityRecursion := @exercise_3_2_2

theorem note_36 [DecidableEq ι] (I : Finset ι) (a : ι → ℝ) (i j : ι)
    (hi : i ∈ I) (hj : j ∈ I) :
    a i + (∑ k ∈ I.erase i, a k) = a j + ∑ k ∈ I.erase j, a k := by
  rw [add_sum_erase _ _ hi, add_sum_erase _ _ hj]

abbrev FiniteSumIndependentOfRemoval := @note_36

theorem exercise_3_2_3 (I : Finset ι) (a b : ι → ℝ) (c : ℝ) :
    (∑ i ∈ I, (a i + b i)) = (∑ i ∈ I, a i) + (∑ i ∈ I, b i) ∧
    (∑ i ∈ I, c * a i) = c * (∑ i ∈ I, a i) ∧
    (∑ i ∈ I, (a i - b i)) = (∑ i ∈ I, a i) - (∑ i ∈ I, b i) := by
  exact ⟨(p128_l08 I a b).symm, p128_l17 I a c, sum_sub_distrib a b⟩

abbrev FiniteLinearSumLaws := @exercise_3_2_3

theorem note_37 [DecidableEq ι] (I J : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ I ∪ J, a i) + (∑ i ∈ I ∩ J, a i) = (∑ i ∈ I, a i) + ∑ i ∈ J, a i := by
  exact sum_union_inter

abbrev FiniteSumInclusionExclusion := @note_37

theorem exercise_3_2_4 [DecidableEq ι] (I J : Finset ι) (a : ι → ℝ) :
    ((∑ i ∈ I ∪ J, a i) = (∑ i ∈ I, a i) + ∑ i ∈ J, a i ↔
      (∑ i ∈ I ∩ J, a i) = 0) ∧
    (Disjoint I J → (∑ i ∈ I ∪ J, a i) = (∑ i ∈ I, a i) + ∑ i ∈ J, a i) := by
  refine ⟨?_, fun h => sum_union h⟩
  rw [← note_37 I J a, eq_comm, add_eq_left]

abbrev UnionSumExactCriterion := @exercise_3_2_4

theorem exercise_3_2_4_counterexample :
    ∃ I J : Finset ℕ, ∃ a : ℕ → ℝ, (∑ i ∈ I ∪ J, a i) ≠ (∑ i ∈ I, a i) + ∑ i ∈ J, a i := by
  exact ⟨{1}, {1}, fun _ => 1, by norm_num⟩

abbrev UnionSumCountsCommonElementTwice := exercise_3_2_4_counterexample

theorem exercise_3_2_5 (m n : ℕ) (a : ℕ → ℕ → ℝ) :
    ∑ p ∈ Icc 1 m ×ˢ Icc 1 n, a p.1 p.2 = ∑ i ∈ Icc 1 m, ∑ j ∈ Icc 1 n, a i j := by
  exact sum_product' _ _ _

abbrev RectangularArraySum := exercise_3_2_5

end Bruckner.ElementaryRealAnalysis.Chapter03
