import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.Compact

namespace Zoerich.MathematicalAnalysis1.ExaminationTopics
noncomputable section
open Filter Topology Set
open scoped NNReal

-- 577:3–4. The uniform norm supplements the Euclidean and scalar examples.
theorem topic_2_1_15_uniform {a b : ℝ} (f : C(Icc a b, ℝ)) :
    ‖f‖ = ⨆ x : Icc a b, |f x| := by
  simpa only [Real.norm_eq_abs] using ContinuousMap.norm_eq_iSup_norm f
abbrev IntervalUniformNorm := @topic_2_1_15_uniform

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

-- 577:4–5. Taking nonnegative bounds also works for the zero source space.
theorem topic_2_1_15_norm (T : E →L[𝕜] F) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ x, ‖T x‖ ≤ C * ‖x‖} ‖T‖ :=
  T.isLeast_opNorm
abbrev LeastOperatorBound := @topic_2_1_15_norm

theorem topic_2_1_15_continuity (T : E →ₗ[𝕜] F) :
    Continuous T ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖T x‖ ≤ C * ‖x‖ := by
  constructor
  · intro h
    let L : E →L[𝕜] F := ⟨T, h⟩
    exact ⟨‖L‖, (topic_2_1_15_norm L).1⟩
  · rintro ⟨C, _, bound⟩
    exact (T.mkContinuous C bound).continuous
abbrev FiniteLinearBoundIffContinuous := @topic_2_1_15_continuity

variable {M : Type*} [MetricSpace M] {K : ℝ≥0} {f : M → M}

-- 577:25. The constant is uniform over all pairs and strictly below one.
theorem topic_2_1_24_contraction : ContractingWith K f ↔
    K < 1 ∧ ∀ x y, dist (f x) (f y) ≤ (K : ℝ) * dist x y := by
  rw [ContractingWith, lipschitzWith_iff_dist_le_mul]
abbrev ContractionDistanceTest := @topic_2_1_24_contraction

theorem topic_2_1_24 [Nonempty M] [CompleteSpace M] (h : ContractingWith K f) :
    ∃ p, f p = p ∧ (∀ y, f y = y → y = p) ∧
      ∀ x, Tendsto (fun n : ℕ => f^[n] x) atTop (𝓝 p) ∧
        ∀ n : ℕ, dist (f^[n] x) p ≤ dist x (f x) * (K : ℝ)^n / (1 - (K : ℝ)) :=
  ⟨ContractingWith.fixedPoint f h, h.fixedPoint_isFixedPt,
    fun _ hy => h.fixedPoint_unique hy,
    fun x => ⟨h.tendsto_iterate_fixedPoint x, h.apriori_dist_iterate_fixedPoint_le x⟩⟩
abbrev PicardBanachIteration := @topic_2_1_24

end
end Zoerich.MathematicalAnalysis1.ExaminationTopics
