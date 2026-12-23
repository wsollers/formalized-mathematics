import Wilansky.TopologyForAnalysis.Chapter03.Nets
import Wilansky.TopologyForAnalysis.Chapter03.BoundedDistances
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter03
open Filter Topology Chapter02
variable {D X : Type*} [Preorder D] [IsDirectedOrder D] [Nonempty D]

section
variable {u v : Net D ℂ} {x y : ℂ}

theorem theorem_3_5_1_i (first : NetLimit u x) (second : NetLimit v y) :
    NetLimit (fun i => u i + v i) (x + y) :=
  Filter.Tendsto.add first second
abbrev ComplexNetSum := @theorem_3_5_1_i

theorem theorem_3_5_1_ii (first : NetLimit u x) (second : NetLimit v y) :
    NetLimit (fun i => u i * v i) (x * y) :=
  Filter.Tendsto.mul first second
abbrev ComplexNetProduct := @theorem_3_5_1_ii

theorem theorem_3_5_1_iii (first : Tendsto u atTop (𝓝 x)) (second : Tendsto v atTop (𝓝 y))
    (nonzero : y ≠ 0) : ∀ ε > 0, ∃ start, ∀ i ≥ start,
      v i ≠ 0 ∧ ‖u i / v i - x / y‖ < ε := by
  intro ε positive
  have quotient : Tendsto (fun i => u i / v i) atTop (𝓝 (x / y)) := first.div second nonzero
  have close := Metric.tendsto_nhds.1 quotient ε positive
  simpa only [dist_eq_norm] using eventually_atTop.1
    ((second.eventually (eventually_ne_nhds nonzero)).and close)
abbrev ComplexNetQuotient := @theorem_3_5_1_iii
end

def weight (n : ℕ) : ℝ := (1/2 : ℝ) ^ (n+1)
theorem weightPositive (n : ℕ) : 0 < weight n := by unfold weight; positivity
theorem weightSum : Summable weight := by
  change Summable (fun n : ℕ => (1/2 : ℝ) ^ (n+1))
  simpa only [pow_succ] using
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_right (1/2)

def weighted (n : ℕ) (value : ℝ) := weight n * Compress value

theorem p063_l55 (n : ℕ) {value : ℝ} (positive : 0 ≤ value) :
    0 ≤ weighted n value ∧ weighted n value < weight n :=
  ⟨mul_nonneg (weightPositive n).le (compressBounds positive).1,
    mul_lt_of_lt_one_right (weightPositive n) (compressBounds positive).2.1⟩
abbrev FrechetTermBounds := @p063_l55

theorem weightedBound (n : ℕ) {value : ℝ} (positive : 0 ≤ value) :
    ‖weighted n value‖ ≤ weight n := by
  rw [Real.norm_eq_abs,abs_of_nonneg (p063_l55 n positive).1]
  exact (p063_l55 n positive).2.le

def definition_3_5_1 (u : ℕ → Net D ℝ) (_positive : ∀ n i, 0 ≤ u n i) (i : D) :=
  ∑' n, weighted n (u n i)
abbrev FrechetCombination := @definition_3_5_1

theorem p063_l54 {u : ℕ → ℝ} (positive : ∀ n, 0 ≤ u n) :
    Summable fun n => weighted n (u n) :=
  weightSum.of_norm_bounded fun n => weightedBound n (positive n)
abbrev FrechetSeriesSummable := @p063_l54

variable (u : ℕ → Net D ℝ) (positive : ∀ n i, 0 ≤ u n i)

theorem problem_3_5_102_a :
    TendstoUniformly (fun N => fun i => ∑ n ∈ Finset.range N, weighted n (u n i))
      (FrechetCombination u positive) atTop :=
  tendstoUniformly_tsum_nat weightSum (fun n i => weightedBound n (positive n i))
abbrev UniformFrechetSeries := @problem_3_5_102_a

theorem problem_3_5_102_b (limits : ∀ n, Tendsto (u n) atTop (𝓝 0)) :
    Tendsto (FrechetCombination u positive) atTop (𝓝 (∑' n, weighted n 0)) := by
  apply tendsto_tsum_of_dominated_convergence (f := fun i n => weighted n (u n i))
    (g := fun n => weighted n 0) weightSum
  · intro n
    have limit := (p048_l43 (positive n)).2 (limits n)
    simpa only [weighted,Compress,p048_l24,Chapter02.compress,zero_div] using limit.const_mul (weight n)
  · exact Eventually.of_forall fun i n => weightedBound n (positive n i)
abbrev InterchangeFrechetSumAndLimit := @problem_3_5_102_b

theorem theorem_3_5_2 : Tendsto (FrechetCombination u positive) atTop (𝓝 0) ↔
    ∀ n, Tendsto (u n) atTop (𝓝 0) := by
  constructor
  · intro limit n
    have term : Tendsto (fun i => weighted n (u n i)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds limit
        (fun i => (p063_l55 n (positive n i)).1)
        (fun i => (p063_l54 (fun k => positive k i)).le_tsum n
          (fun k _ => (p063_l55 k (positive k i)).1))
    apply (p048_l43 (positive n)).1
    simpa [weighted, mul_div_cancel_left₀, (weightPositive n).ne'] using term.div_const (weight n)
  · intro limits
    simpa [weighted,Compress,p048_l24,Chapter02.compress] using problem_3_5_102_b u positive limits
abbrev FrechetNullCriterion := @theorem_3_5_2

def p064_l26 (d : ℕ → X → X → ℝ) (x y : X) := ∑' n, weighted n (d n x y)
abbrev CombinedDistance := @p064_l26

variable {d : ℕ → X → X → ℝ}
theorem problem_3_5_101_a (valid : ∀ n, IsSemimetric (d n)) :
    IsSemimetric (CombinedDistance d) := by
  have converges (x y : X) := p063_l54 fun n => (valid n).nonnegative x y
  refine ⟨fun x y => tsum_nonneg fun n => (p063_l55 n ((valid n).nonnegative x y)).1,?_,?_,?_⟩
  · intro x y
    exact tsum_congr fun n => by rw [(valid n).symmetric x y]
  · intro x
    have zero (n : ℕ) : weighted n (d n x x) = 0 := by
      simp [weighted,Compress,p048_l24,Chapter02.compress,(valid n).diagonal]
    simp [CombinedDistance,p064_l26,zero]
  · intro x y z
    unfold CombinedDistance p064_l26
    rw [← (converges x y).tsum_add (converges y z)]
    apply (converges x z).tsum_le_tsum _ ((converges x y).add (converges y z))
    intro n
    unfold weighted
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left ((example_3_1_7_a (valid n)).triangle x y z)
      (weightPositive n).le
abbrev FrechetSemimetric := @problem_3_5_101_a

theorem problem_3_5_101_b (valid : ∀ n, IsSemimetric (d n)) (v : Net D X) (x : X) :
    Tendsto v atTop (@nhds X (DistanceTopology (CombinedDistance d)) x) ↔
      ∀ n, Tendsto v atTop (@nhds X (DistanceTopology (d n)) x) := by
  rw [distanceLimit (problem_3_5_101_a valid)]
  exact (theorem_3_5_2 (fun n i => d n (v i) x) (fun n i => (valid n).nonnegative _ _)).trans
    (forall_congr' fun n => (distanceLimit (valid n) v x atTop).symm)
abbrev FrechetDistanceNetCriterion := @problem_3_5_101_b

end Wilansky.TopologyForAnalysis.Chapter03
