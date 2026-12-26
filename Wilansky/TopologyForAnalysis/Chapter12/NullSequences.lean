import Wilansky.TopologyForAnalysis.Chapter12.Duality
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.LiminfLimsup

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Filter Topology Set
open scoped ZeroAtInfty

abbrev p289_l28 := C₀(ℕ, ℝ)
abbrev RealNullSequences := p289_l28 -- 289:27-29 =ZeroAtInftyContinuousMap

theorem p289_l29 : CompleteSpace RealNullSequences := inferInstance
abbrev NullSequencesCompleteForSupNorm := p289_l29 -- 289:28-29

private theorem coordinateBound (x : RealNullSequences) (n : ℕ) : |x n| ≤ ‖x‖ :=
  x.toBCF.norm_coe_le_norm n

private def signedCutoff (a : ℕ → ℝ) (m : ℕ) : RealNullSequences where
  toFun k := if k < m then (if 0 ≤ a k then 1 else -1) else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_atTop]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with k large using (if_neg (not_lt.mpr large)).symm

private theorem cutoffBound (a : ℕ → ℝ) (m : ℕ) : ‖signedCutoff a m‖ ≤ 1 := by
  change ‖(signedCutoff a m).toBCF‖ ≤ 1
  apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
  intro k
  change ‖if k < m then (if 0 ≤ a k then (1 : ℝ) else -1) else 0‖ ≤ 1
  split_ifs <;> norm_num

private theorem signedSum (a : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, a k * signedCutoff a m k = ∑ k ∈ Finset.range m, |a k| := by
  apply Finset.sum_congr rfl
  intro k member
  change a k * (if k < m then (if 0 ≤ a k then 1 else -1) else 0) = _
  rw [if_pos (Finset.mem_range.mp member)]
  split
  next nonnegative => rw [mul_one,abs_of_nonneg nonnegative]
  next negative => rw [mul_neg_one,abs_of_neg (lt_of_not_ge negative)]

private theorem productBound (a : ℕ → ℝ) (x : RealNullSequences) (k : ℕ) :
    ‖a k * x k‖ ≤ |a k| * ‖x‖ := by
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (coordinateBound x k) (abs_nonneg _)

theorem example_12_4_5 (a : ℕ → ℝ) (absolute : Summable fun k => |a k|) :
    ∃ f : StrongDual ℝ RealNullSequences,
      (∀ x, HasSum (fun k => a k * x k) (f x)) ∧ ‖f‖ = ∑' k, |a k| := by
  have summable (x : RealNullSequences) : Summable fun k => a k * x k :=
    (absolute.mul_right ‖x‖).of_norm_bounded (productBound a x)
  let series : RealNullSequences →ₗ[ℝ] ℝ := {
    toFun := fun x => ∑' k, a k * x k
    map_add' := by
      intro x y
      change ∑' k, a k * (x k + y k) = _
      simp only [mul_add,(summable x).tsum_add (summable y)]
    map_smul' := by
      intro c x
      change ∑' k, a k * (c * x k) = c * ∑' k, a k * x k
      simp only [mul_left_comm (a _) c,tsum_mul_left] }
  have estimate (x : RealNullSequences) : ‖series x‖ ≤ (∑' k, |a k|) * ‖x‖ :=
    tsum_of_norm_bounded (absolute.hasSum.mul_right ‖x‖) (productBound a x)
  let f := series.mkContinuous _ estimate
  refine ⟨f,fun x => (summable x).hasSum,le_antisymm
    (f.opNorm_le_bound (tsum_nonneg fun _ => abs_nonneg _) estimate) ?_⟩
  apply le_of_tendsto absolute.hasSum.tendsto_sum_nat
  filter_upwards with m
  have value : f (signedCutoff a m) = ∑ k ∈ Finset.range m, |a k| := by
    change ∑' k, a k * signedCutoff a m k = _
    rw [tsum_eq_sum (s := Finset.range m) (fun k outside => by
      change a k * (if k < m then (if 0 ≤ a k then 1 else -1) else 0) = 0
      rw [if_neg (mt Finset.mem_range.mpr outside),mul_zero]),signedSum]
  rw [← value]
  exact (le_abs_self _).trans (by simpa using f.le_opNorm_of_le (cutoffBound a m))
abbrev AbsoluteCoefficientsGiveExactDualNorm := example_12_4_5 -- 289:27-35

private def truncateForm (a : ℕ → ℝ) (m : ℕ) : StrongDual ℝ RealNullSequences :=
  LinearMap.mkContinuous
    { toFun := fun x => ∑ k ∈ Finset.range m, a k * x k
      map_add' := by
        intro x y
        change ∑ k ∈ Finset.range m, a k * (x k + y k) = _
        simp only [mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        change ∑ k ∈ Finset.range m, a k * (c * x k) = c * ∑ k ∈ Finset.range m, a k * x k
        simp only [mul_left_comm (a _) c,Finset.mul_sum] }
    (∑ k ∈ Finset.range m, |a k|) (by
      intro x
      change ‖∑ k ∈ Finset.range m, a k * x k‖ ≤ _
      rw [Finset.sum_mul]
      exact (norm_sum_le (Finset.range m) (fun k => a k * x k)).trans
        (Finset.sum_le_sum fun k _ => productBound a x k))

theorem example_12_4_7 (a : ℕ → ℝ)
    (converges : ∀ x : ℕ → ℝ, Tendsto x atTop (𝓝 0) →
      ∃ s, Tendsto (fun m => ∑ k ∈ Finset.range m, a k * x k) atTop (𝓝 s)) :
    Summable (fun k => |a k|) := by
  have bounded (x : RealNullSequences) : ∃ M, ∀ m, ‖truncateForm a m x‖ ≤ M := by
    obtain ⟨s,limit⟩ := converges x (by simpa using zero_at_infty x)
    obtain ⟨M,bound⟩ := limit.norm.bddAbove_range
    exact ⟨M,fun m => bound (mem_range_self m)⟩
  obtain ⟨M,bound⟩ := theorem_12_4_4 (truncateForm a) bounded
  apply summable_of_sum_range_le (fun k => abs_nonneg _) (c := M)
  intro m
  rw [← signedSum]
  change truncateForm a m (signedCutoff a m) ≤ M
  have estimate := (truncateForm a m).le_of_opNorm_le_of_le (bound m) (cutoffBound a m)
  rw [mul_one,Real.norm_eq_abs] at estimate
  exact (le_abs_self _).trans estimate
abbrev ConvergenceOnAllNullSequencesForcesAbsoluteSummability := example_12_4_7 -- 293:25-33

theorem p293_l28 (a : ℕ → ℝ)
    (converges : ∀ x : ℕ → ℝ, Tendsto x atTop (𝓝 0) →
      ∃ s, Tendsto (fun m => ∑ k ∈ Finset.range m, a k * x k) atTop (𝓝 s)) :
    Continuous (fun x : RealNullSequences => ∑' k, a k * x k) := by
  obtain ⟨f,values,_⟩ := example_12_4_5 a (example_12_4_7 a converges)
  exact f.continuous.congr fun x => (values x).tsum_eq.symm
abbrev EverywhereConvergentSeriesDefinesContinuousNullSequenceForm := p293_l28 -- 293:28-29

theorem p293_l29 (a : ℕ → ℝ) (diverges : ¬ Summable fun k => |a k|) :
    ∃ x : ℕ → ℝ, Tendsto x atTop (𝓝 0) ∧
      ¬ ∃ s, Tendsto (fun m => ∑ k ∈ Finset.range m, a k * x k) atTop (𝓝 s) := by
  by_contra absent
  apply diverges
  apply example_12_4_7
  intro x limit
  exact Classical.byContradiction fun bad => absent ⟨x,limit,bad⟩
abbrev DivergenceWitnessAmongNullSequences := p293_l29 -- 293:28-30

end Wilansky.TopologyForAnalysis.Chapter12
