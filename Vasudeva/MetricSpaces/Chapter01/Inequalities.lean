import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter01
open Set Finset

theorem p030_l24 {E : Type*} [NormedAddCommGroup E] (x y z : E) :
    ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by
  simpa only [dist_eq_norm] using dist_triangle x z y
abbrev NormTriangle := @p030_l24

def compress (t : ℝ) := t / (1 + t)

theorem proposition_1_1_1 : StrictMonoOn compress (Set.Ici 0) := by
  intro x xNonneg y yNonneg smaller
  change 0 ≤ x at xNonneg
  change 0 ≤ y at yNonneg
  exact (div_lt_div_iff₀ (by positivity : 0 < 1+x) (by positivity : 0 < 1+y)).2
    (by nlinarith)
abbrev CompressionIncreasing := proposition_1_1_1

lemma compress_nonneg {t : ℝ} (positive : 0 ≤ t) : 0 ≤ compress t := by
  unfold compress
  positivity

lemma compress_subadditive {a b : ℝ} (left : 0 ≤ a) (right : 0 ≤ b) :
    compress (a+b) ≤ compress a + compress b := by
  unfold compress
  rw [add_div]
  exact add_le_add (div_le_div_of_nonneg_left left (by positivity) (by linarith))
    (div_le_div_of_nonneg_left right (by positivity) (by linarith))

theorem theorem_1_1_2 (x y : ℝ) : compress |x+y| ≤ compress |x| + compress |y| :=
  (proposition_1_1_1.monotoneOn (Set.mem_Ici.mpr (abs_nonneg (x+y)))
    (Set.mem_Ici.mpr (add_nonneg (abs_nonneg x) (abs_nonneg y)))
    (abs_add_le x y)).trans (compress_subadditive (abs_nonneg x) (abs_nonneg y))
abbrev CompressedAbsoluteSum := theorem_1_1_2

theorem proposition_1_1_3 {a b weight : ℝ} (left : 0 < a) (right : 0 < b)
    (inside : weight ∈ Set.Ioo (0 : ℝ) 1) :
    a ^ weight * b ^ (1-weight) ≤ weight*a + (1-weight)*b :=
  Real.geom_mean_le_arith_mean2_weighted inside.1.le (sub_nonneg.mpr inside.2.le)
    left.le right.le (by ring)
abbrev WeightedGeometricMean := @proposition_1_1_3

theorem p031_l67 {x y p q : ℝ} (left : 0 ≤ x) (right : 0 ≤ y)
    (large : 1 < p) (dual : 1/p + 1/q = 1) :
    x*y ≤ x^p / p + y^q / q :=
  Real.young_inequality_of_nonneg left right
    (Real.holderConjugate_iff.mpr ⟨large, by simpa [one_div] using dual⟩)
abbrev YoungProductBound := @p031_l67

variable {n : ℕ} {x y : Fin n → ℝ} {p q : ℝ}

theorem theorem_1_1_4 (left : ∀ i, 0 ≤ x i) (right : ∀ i, 0 ≤ y i)
    (dual : p.HolderConjugate q) :
    ∑ i, x i * y i ≤ (∑ i, x i ^ p) ^ (1/p) * (∑ i, y i ^ q) ^ (1/q) :=
  Real.inner_le_Lp_mul_Lq_of_nonneg univ dual (fun i _ => left i) (fun i _ => right i)
abbrev FiniteHolder := @theorem_1_1_4

theorem equation_1_3 (a b : Fin n → ℝ) :
    ∑ i, a i * b i ≤ Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, b i ^ 2) := by
  have dual : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr (by norm_num)
  simpa only [Real.sqrt_eq_rpow, Real.rpow_two, sq_abs] using
    Real.inner_le_Lp_mul_Lq univ a b dual
abbrev SignedCauchySchwarz := @equation_1_3

theorem equation_1_5 (left : ∀ i, 0 ≤ x i) (right : ∀ i, 0 ≤ y i)
    (dual : p.HolderConjugate q) (firstUnit : ∑ i, x i ^ p = 1)
    (secondUnit : ∑ i, y i ^ q = 1) : ∑ i, x i * y i ≤ 1 := by
  simpa [firstUnit, secondUnit] using theorem_1_1_4 left right dual
abbrev NormalizedHolder := @equation_1_5

theorem theorem_1_1_5 (left : ∀ i, 0 ≤ x i) (right : ∀ i, 0 ≤ y i) (large : 1 ≤ p) :
    (∑ i, (x i + y i)^p) ^ (1/p) ≤ (∑ i, x i^p) ^ (1/p) + (∑ i, y i^p) ^ (1/p) :=
  Real.Lp_add_le_of_nonneg univ large (fun i _ => left i) (fun i _ => right i)
abbrev FiniteMinkowski := @theorem_1_1_5

theorem equation_1_7 (left : ∀ i, 0 ≤ x i) (right : ∀ i, 0 ≤ y i) (large : 1 < p) :
    ∑ i, (x i + y i)^p =
      ∑ i, x i * (x i + y i)^(p-1) + ∑ i, y i * (x i + y i)^(p-1) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← add_mul]
  have split := Real.rpow_add_of_nonneg (add_nonneg (left i) (right i))
    (show (0 : ℝ) ≤ 1 by norm_num) (sub_nonneg.mpr large.le)
  simpa only [show 1 + (p-1) = p by ring, Real.rpow_one] using split
abbrev PowerSumDecomposition := @equation_1_7

theorem theorem_1_1_6 {a b : ℕ → ℝ} (large : 1 ≤ p)
    (left : ∀ i, 0 ≤ a i) (right : ∀ i, 0 ≤ b i)
    (firstSum : Summable fun i => a i ^ p) (secondSum : Summable fun i => b i ^ p) :
    (Summable fun i => (a i + b i)^p) ∧
    (∑' i, (a i+b i)^p) ^ (1/p) ≤ (∑' i, a i^p) ^ (1/p) + (∑' i, b i^p) ^ (1/p) :=
  Real.Lp_add_le_tsum_of_nonneg large left right firstSum secondSum
abbrev InfiniteMinkowski := @theorem_1_1_6

theorem theorem_1_1_7 {a b : ℝ} (large : 1 < p) (left : 0 ≤ a) (right : 0 ≤ b) :
    (a+b)^p ≤ (2 : ℝ)^(p-1) * (a^p + b^p) := by
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ⟨a, left⟩ ⟨b, right⟩ large.le
abbrev TwoTermPowerBound := @theorem_1_1_7

end Vasudeva.MetricSpaces.Chapter01
