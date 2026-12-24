import OSearcoid.MetricSpaces.Chapter12.Dimension
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter12

open Chapter07 Filter Metric Set
open scoped Topology

private abbrev Space := AbsolutelySummableSequences
private def weight (i : ℕ) : ℝ := 1 - 1 / ((i : ℝ) + 1)

private theorem weights (n : ℕ) : weight n ∈ Ico (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (div_le_one_of_le₀ (by simp) (by positivity)), sub_lt_self _ (by positivity)⟩

private theorem termBound (x : Space) (i : ℕ) : ‖weight i * x i‖ ≤ |x i| := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weights i).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (weights i).2.le

private theorem absolute (x : Space) : Summable (fun i => |x i|) :=
  (example_7_4_5_one _).mp (lp.memℓp x)

private theorem weighted (x : Space) : Summable (fun i => weight i * x i) :=
  Summable.of_norm_bounded (absolute x) (termBound x)

private def functional : Space →ₗ[ℝ] ℝ where
  toFun x := ∑' i, weight i * x i
  map_add' x y := by
    simp only [lp.coeFn_add, Pi.add_apply, mul_add]
    exact (weighted x).tsum_add (weighted y)
  map_smul' c x := by
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_left_comm (weight _) c, tsum_mul_left]

private theorem below (x : Space) (nonzero : x ≠ 0) : ‖functional x‖ < ‖x‖ := by
  obtain ⟨j, different⟩ : ∃ j, x j ≠ 0 := by
    by_contra! all
    exact nonzero (by ext i; exact all i)
  have strict : ‖weight j * x j‖ < |x j| := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weights j).1]
    exact mul_lt_of_lt_one_left (abs_pos.mpr different) (weights j).2
  rw [example_7_4_5_norm_one]
  exact (norm_tsum_le_tsum_norm (weighted x).norm).trans_lt
    (Summable.tsum_lt_tsum_of_nonneg (fun _ => norm_nonneg _) (termBound x) strict (absolute x))

private theorem valueOnAxis (i : ℕ) : functional (unitVector 1 i) = weight i := by
  change ∑' j, weight j * unitVector 1 i j = weight i
  rw [tsum_eq_single i]
  · simp [unitVector]
  intro j different
  rw [unitVector, lp.single_apply_ne _ _ _ different, mul_zero]

theorem p237_l19 :
    ∃ S : Submodule ℝ AbsolutelySummableSequences, IsClosed (S : Set Space) ∧
      S ≠ ⊤ ∧ ¬ FiniteDimensional ℝ S ∧ ∀ x : Space, ‖x‖ = 1 → infDist x (S : Set Space) < 1 := by
  let S := LinearMap.ker functional
  have bound (x : Space) : ‖functional x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    by_cases zero : x = 0
    · simp [zero]
    exact (below x zero).le
  have continuous : Continuous functional := (functional.mkContinuous 1 bound).continuous
  have proper : S ≠ ⊤ := by
    intro full
    have zero : functional (unitVector 1 1) = 0 :=
      LinearMap.mem_ker.mp (show unitVector 1 1 ∈ S by rw [full]; trivial)
    rw [valueOnAxis] at zero
    norm_num [weight] at zero
  have close (x : Space) (unit : ‖x‖ = 1) : infDist x (S : Set Space) < 1 := by
    have small := (below x (norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero))).trans_eq unit
    have limit : Tendsto weight atTop (𝓝 1) := by
      unfold weight
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    obtain ⟨i, larger⟩ := (limit.eventually (lt_mem_nhds small)).exists
    have positive := (norm_nonneg _).trans_lt larger
    let c := functional x / weight i
    have member : x - c • unitVector 1 i ∈ (S : Set Space) := by
      apply LinearMap.mem_ker.mpr
      rw [map_sub, map_smul, valueOnAxis, smul_eq_mul, div_mul_cancel₀ _ positive.ne', sub_self]
    apply (infDist_le_dist_of_mem member).trans_lt
    rw [dist_eq_norm, sub_sub_cancel, norm_smul, unitVector, lp.norm_single zero_lt_one,
      norm_one, mul_one, Real.norm_eq_abs, abs_div, abs_of_pos positive, div_lt_one positive]
    exact larger
  refine ⟨S, isClosed_eq continuous continuous_const, proper, ?_, close⟩
  intro finite
  obtain ⟨x, unit, distance⟩ := exercise_12_18 S proper
  exact (close x unit).ne distance
abbrev AClosedInfiniteDimensionalHyperplaneWithNoUnitVectorAtGapOne := p237_l19

end OSearcoid.MetricSpaces.Chapter12
