import Tao.Analysis2.Chapter04.WeightedPowerRatios

/-! Exercise 4.1.2(a) (PDF 81). With every coefficient equal to one,
the nth term xⁿ has constant magnitude one at either endpoint. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Chapter03 Filter Topology
open scoped ENNReal

def atUnitRadius (c : ℕ → ℝ) (x : ℝ) := NumericalSeriesConverges (terms 0 c x)

/-- The constant coefficient has no effect on endpoint convergence. -/
lemma convergenceAfterConstant (u : ℕ → ℝ) :
    NumericalSeriesConverges (fun i => u (1+i)) ↔ NumericalSeriesConverges u := by
  refine ⟨convergenceFromTail 1, ?_⟩
  rintro ⟨L, limit⟩
  refine ⟨L - u 0, ?_⟩
  apply ((limit.comp (tendsto_add_atTop_nat 1)).sub_const (u 0)).congr'
  filter_upwards with n
  simp only [Function.comp_apply, Finset.sum_range_succ', add_sub_cancel_right, Nat.add_comm 1]

theorem constantUnitRadius : Radius (fun _ => 1) = 1 := by
  have roots : Tendsto (coefficientRoots (fun _ => 1)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr
    intro i
    rw [coefficientRootAt, abs_one, Real.one_rpow]
  rw [Radius, definition_4_1_3, rootUpperLimitOfTendsto roots,
    EReal.real_coe_toENNReal, ENNReal.ofReal_one, inv_one]

theorem constantConverges (x : ℝ) : atUnitRadius (fun _ => 1) x ↔ |x| < 1 := by
  constructor
  · intro converges
    have decay := numericalTermsTendToZero converges
    obtain ⟨n, small⟩ := (Metric.tendsto_nhds.mp decay 1 zero_lt_one).exists
    simp only [Real.dist_eq, sub_zero, terms, PowerTerm, definition_4_1_1, one_mul, abs_pow] at small
    exact lt_of_not_ge fun large => small.not_ge (one_le_pow₀ large)
  · intro inside
    have point : x ∈ convergenceInterval 0 (fun _ => 1) := by
      change ENNReal.ofReal |x-0| < Radius (fun _ => 1)
      rw [sub_zero, constantUnitRadius, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr inside
    exact ⟨_, p080_l49 point⟩

theorem exercise_4_1_2_a :
    ∃ c, Radius c = 1 ∧ ¬ atUnitRadius c 1 ∧ ¬ atUnitRadius c (-1) :=
  ⟨fun _ => 1, constantUnitRadius, by simp [constantConverges], by simp [constantConverges]⟩

abbrev BothEndpointsDiverge := exercise_4_1_2_a

end

end Tao.Analysis2.Chapter04
