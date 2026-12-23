import Tao.Analysis2.Chapter01.Metrics
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! §1.1. The finite-dimensional metrics and comparisons (PDF 17–19, 22–23).
Exercise 1.1.5 supplies the inner product estimate used below. -/

namespace Tao.Analysis2.Chapter01

noncomputable section

open Finset Real

variable {n : ℕ}

abbrev Coordinates (n : ℕ) := Fin n → ℝ

theorem exercise_1_1_5 (a b : Coordinates n) :
    (∑ i, a i * b i) ^ 2 +
      1 / 2 * ∑ i, ∑ j, (a i * b j - a j * b i) ^ 2 =
    (∑ i, a i ^ 2) * (∑ j, b j ^ 2) := by
  have expansion (i j : Fin n) :
      (a i * b j - a j * b i) ^ 2 =
        a i ^ 2 * b j ^ 2 + b i ^ 2 * a j ^ 2 - 2 * (a i * b i) * (a j * b j) := by ring
  simp_rw [expansion, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
  rw [← mul_sum]
  ring

abbrev LagrangeIdentity := @exercise_1_1_5

theorem equation_1_3 (a b : Coordinates n) :
    |∑ i, a i * b i| ≤ √(∑ i, a i ^ 2) * √(∑ j, b j ^ 2) := by
  have h : 0 ≤ (1 / 2 : ℝ) * ∑ i, ∑ j, (a i * b j - a j * b i) ^ 2 := by positivity
  rw [← sqrt_mul (by positivity), ← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt ((le_add_of_nonneg_right h).trans_eq (exercise_1_1_5 a b))

abbrev CauchySchwarz := @equation_1_3

theorem p023_l37 (a b : Coordinates n) :
    √(∑ i, (a i + b i) ^ 2) ≤ √(∑ i, a i ^ 2) + √(∑ j, b j ^ 2) := by
  rw [sqrt_le_left (by positivity), add_sq, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  have expansion (i : Fin n) : (a i + b i) ^ 2 = a i ^ 2 + 2 * (a i * b i) + b i ^ 2 := by ring
  simp_rw [expansion, sum_add_distrib, ← mul_sum]
  linarith [(le_abs_self _).trans (equation_1_3 a b)]

abbrev EuclideanTriangle := @p023_l37

def euclideanDistance (x y : Coordinates n) := √(∑ i, (x i - y i) ^ 2)

def taxicabDistance (x y : Coordinates n) := ∑ i, |x i - y i|

def supDistance (x y : Coordinates n) := ⨆ i, |x i - y i|

lemma coordinate_le_euclidean (x y : Coordinates n) (i : Fin n) :
    |x i - y i| ≤ euclideanDistance x y := by
  rw [← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (single_le_sum (f := fun j => (x j - y j) ^ 2)
    (fun j _ => sq_nonneg _) (mem_univ i))

lemma coordinate_le_taxicab (x y : Coordinates n) (i : Fin n) :
    |x i - y i| ≤ taxicabDistance x y :=
  single_le_sum (f := fun j => |x j - y j|) (fun _ _ => abs_nonneg _) (mem_univ i)

lemma coordinate_le_sup (x y : Coordinates n) (i : Fin n) :
    |x i - y i| ≤ supDistance x y :=
  le_ciSup (Set.finite_range (fun j => |x j - y j|)).bddAbove i

lemma separatesCoordinates (d : Coordinates n → Coordinates n → ℝ)
    (lower : ∀ x y i, |x i - y i| ≤ d x y) (x y : Coordinates n) (hne : x ≠ y) :
    0 < d x y := by
  by_contra! h
  apply hne
  exact funext fun i => sub_eq_zero.mp (abs_nonpos_iff.mp ((lower x y i).trans h))

theorem example_1_1_6 (n : ℕ) : MetricLaws (euclideanDistance (n := n)) := by
  refine ⟨fun _ _ => sqrt_nonneg _, fun x => by simp [euclideanDistance],
    separatesCoordinates _ coordinate_le_euclidean, fun x y => ?_, fun x y z => ?_⟩
  · unfold euclideanDistance
    congr 1
    exact sum_congr rfl fun i _ => by ring
  · have h := p023_l37 (fun i => x i - y i) (fun i => y i - z i)
    simpa only [euclideanDistance, sub_add_sub_cancel] using h

abbrev EuclideanMetric := example_1_1_6
abbrev exercise_1_1_6 := example_1_1_6
abbrev VerifyEuclideanMetric := exercise_1_1_6

theorem example_1_1_7 (n : ℕ) : MetricLaws (taxicabDistance (n := n)) := by
  refine ⟨fun _ _ => sum_nonneg fun _ _ => abs_nonneg _, fun x => by simp [taxicabDistance],
    separatesCoordinates _ coordinate_le_taxicab, fun x y => ?_, fun x y z => ?_⟩
  · exact sum_congr rfl fun i _ => abs_sub_comm _ _
  · unfold taxicabDistance
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => abs_sub_le _ _ _

abbrev TaxicabMetric := example_1_1_7
abbrev exercise_1_1_7 := example_1_1_7
abbrev VerifyTaxicabMetric := exercise_1_1_7

theorem equation_1_1 (x y : Coordinates n) :
    euclideanDistance x y ≤ taxicabDistance x y ∧
    taxicabDistance x y ≤ √(n : ℝ) * euclideanDistance x y := by
  constructor
  · rw [euclideanDistance, sqrt_le_left ((example_1_1_7 n).nonneg ..), sq]
    nth_rw 2 [taxicabDistance]
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (coordinate_le_taxicab x y i) (abs_nonneg _)
  · have h := equation_1_3 (fun _ => 1) (fun i => |x i - y i|)
    simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, sq_abs] at h
    exact (le_abs_self _).trans h

abbrev EuclideanTaxicabBounds := @equation_1_1
abbrev exercise_1_1_8 := @equation_1_1
abbrev VerifyEuclideanTaxicabBounds := @exercise_1_1_8

variable [NeZero n]

theorem example_1_1_9 (n : ℕ) [NeZero n] : MetricLaws (supDistance (n := n)) := by
  refine ⟨fun x y => (abs_nonneg _).trans (coordinate_le_sup x y 0),
    fun x => by simp [supDistance], separatesCoordinates _ coordinate_le_sup,
    fun x y => ?_, fun x y z => ?_⟩
  · exact iSup_congr fun i => abs_sub_comm _ _
  · exact ciSup_le fun i => (abs_sub_le (x i) (y i) (z i)).trans
      (add_le_add (coordinate_le_sup _ _ i) (coordinate_le_sup _ _ i))

abbrev SupMetric := example_1_1_9
abbrev exercise_1_1_9 := example_1_1_9
abbrev VerifySupMetric := exercise_1_1_9

theorem equation_1_2 (x y : Coordinates n) :
    1 / √(n : ℝ) * euclideanDistance x y ≤ supDistance x y ∧
    supDistance x y ≤ euclideanDistance x y := by
  refine ⟨?_, ciSup_le (coordinate_le_euclidean x y)⟩
  have hs := (example_1_1_9 n).nonneg x y
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne _)
  rw [one_div, inv_mul_le_iff₀ (by positivity), euclideanDistance,
    sqrt_le_left (by positivity), mul_pow, sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _ : Fin n, supDistance x y ^ 2 := by
      refine sum_le_sum fun i _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (coordinate_le_sup x y i) 2
    _ = _ := by simp

abbrev EuclideanSupBounds := @equation_1_2
abbrev exercise_1_1_10 := @equation_1_2
abbrev VerifyEuclideanSupBounds := @exercise_1_1_10

end
end Tao.Analysis2.Chapter01
