import Bruckner.ElementaryRealAnalysis.Chapter13.FunctionMetrics
import Bruckner.ElementaryRealAnalysis.Chapter13.MetricSets
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Linarith

/-! §13.5, Example 13.20 and Figure 13.2. Compactness matters for passing
from strict inequalities at every argument to a strict sup bound. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set

variable {a b ε : ℝ} (f g : ContinuousIntervalMaps a b) (hε : 0 < ε)
include hε

theorem example_13_20_1 :
    g ∈ Metric.ball f ε ↔ ∀ t, |f t - g t| < ε := by
  rw [Metric.mem_ball', ContinuousMap.dist_lt_iff hε]
  simp only [Real.dist_eq]

abbrev ContinuousBallByStrictPointwiseErrors := @example_13_20_1

theorem example_13_20_2 :
    g ∈ frontier (Metric.ball f ε) ↔
      (∀ t, |f t - g t| ≤ ε) ∧ ∃ t, |f t - g t| = ε := by
  rw [frontier_ball f hε.ne', Metric.mem_sphere']
  have hle : dist f g ≤ ε ↔ ∀ t, |f t - g t| ≤ ε := by
    simpa only [Real.dist_eq] using (ContinuousMap.dist_le (f := f) (g := g) hε.le)
  have hlt : dist f g < ε ↔ ∀ t, |f t - g t| < ε :=
    Metric.mem_ball'.symm.trans (example_13_20_1 f g hε)
  constructor
  · intro he
    have hb := hle.mp he.le
    refine ⟨hb, ?_⟩
    by_contra hn
    exact he.not_lt (hlt.mpr fun t => (hb t).lt_of_ne fun ht => hn ⟨t, ht⟩)
  · rintro ⟨hb, t, ht⟩
    exact (hle.mpr hb).eq_of_not_lt fun h => ht.not_lt (hlt.mp h t)

abbrev ContinuousBallBoundaryByAttainedError := @example_13_20_2

theorem example_13_20_3 :
    g ∈ Metric.ball f ε ↔ ∀ t, f t - ε < g t ∧ g t < f t + ε := by
  rw [example_13_20_1 f g hε]
  apply forall_congr'
  intro t
  rw [abs_lt]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

abbrev GraphInsideOpenVerticalBand := @example_13_20_3

theorem example_13_20_4 :
    g ∈ frontier (Metric.ball f ε) ↔ (∀ t, f t - ε ≤ g t ∧ g t ≤ f t + ε) ∧
      ∃ t, g t = f t + ε ∨ g t = f t - ε := by
  rw [example_13_20_2 f g hε]
  apply and_congr
  · apply forall_congr'
    intro t
    rw [abs_le]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  · apply exists_congr
    intro t
    rw [abs_eq hε.le]
    constructor
    · rintro (h | h)
      · right; linarith
      · left; linarith
    · rintro (h | h)
      · right; linarith
      · left; linarith

abbrev GraphTouchesEdgeOfClosedVerticalBand := @example_13_20_4

theorem figure_13_2 :
    (g ∈ Metric.ball f ε ↔ ∀ t, f t - ε < g t ∧ g t < f t + ε) ∧
    (g ∈ frontier (Metric.ball f ε) ↔ (∀ t, f t - ε ≤ g t ∧ g t ≤ f t + ε) ∧
      ∃ t, g t = f t + ε ∨ g t = f t - ε) :=
  ⟨example_13_20_3 f g hε, example_13_20_4 f g hε⟩

abbrev SupBallAndFrontierByTheTwoBoundingGraphs := @figure_13_2

end Bruckner.ElementaryRealAnalysis.Chapter13
