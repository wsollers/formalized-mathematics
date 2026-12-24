import Tao.Analysis2.Chapter03.Pointwise
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Topology.Order.MonotoneConvergence

/-! §3.2. The discontinuous pointwise limit on the closed unit segment (PDF 57). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Filter Set Topology

def endpointValue (x : ℝ) : ℝ := if x = 1 then 1 else 0

def segmentPower (n : ℕ) (x : Chapter01.UnitSegment) := (x : ℝ) ^ n

theorem endpointJump : ¬ ContinuousOn endpointValue Chapter01.UnitSegment := by
  intro continuous
  have atOne := (continuousOn_iff_continuous_restrict.mp continuous).continuousAt (x := rightEnd)
  obtain ⟨δ, positive, controls⟩ := continuousAtBridge.mpr atOne 1 zero_lt_one
  obtain ⟨x, near, inSegment⟩ := example_1_3_2.1 δ positive
  have small := controls ⟨x, inSegment.1, inSegment.2.le⟩ near
  norm_num [Set.restrict, Real.dist_eq, rightEnd, endpointValue, inSegment.2.ne] at small

theorem example_3_2_4 :
    (∀ n, ContinuousIn dist RealDistance (segmentPower n)) ∧
    (∀ n : ℕ, DifferentiableOn ℝ (fun x : ℝ => x ^ n) Chapter01.UnitSegment) ∧
    PointwiseIn RealDistance segmentPower (fun x => endpointValue x) ∧
    ¬ ContinuousOn endpointValue Chapter01.UnitSegment ∧
    ¬ DifferentiableOn ℝ endpointValue Chapter01.UnitSegment := by
  refine ⟨fun n => continuousBridge.mpr (continuous_subtype_val.pow n),
    fun n => (differentiable_id.pow n).differentiableOn, fun x => convergenceBridge.mpr ?_,
    endpointJump, fun differentiable => endpointJump differentiable.continuousOn⟩
  rcases x.property.2.eq_or_lt with atOne | belowOne
  · simp [segmentPower, atOne, endpointValue]
  · simp only [endpointValue, if_neg belowOne.ne]
    let powers (n : ℕ) := (x : ℝ) ^ n
    have decreasing : Antitone powers :=
      fun _ _ ordered => pow_le_pow_of_le_one x.property.1 belowOne.le ordered
    have bounded : BddBelow (range powers) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact pow_nonneg x.property.1 n
    let L := ⨅ n, powers n
    have converges : Tendsto powers atTop (𝓝 L) := tendsto_atTop_ciInf decreasing bounded
    -- Removing the first term leaves the limit unchanged and multiplies each term by x.
    have shifted := (tendsto_add_atTop_iff_nat 1).mpr converges
    have same : L = L * (x : ℝ) := by
      apply tendsto_nhds_unique shifted
      simpa only [powers, pow_succ] using converges.mul_const (x : ℝ)
    have zeroLimit : L = 0 := by
      have vanishes : L * (1 - (x : ℝ)) = 0 := by rw [mul_sub, mul_one, sub_eq_zero, ← same]
      exact (mul_eq_zero.mp vanishes).resolve_right (sub_pos.mpr belowOne).ne'
    rw [zeroLimit] at converges
    exact converges

abbrev PowersHaveDiscontinuousLimit := example_3_2_4

end
end Tao.Analysis2.Chapter03
