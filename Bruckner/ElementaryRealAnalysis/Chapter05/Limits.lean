import Bruckner.ElementaryRealAnalysis.Chapter04.PointExamples
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! §5.1.1. The function is extended arbitrarily outside its domain.
The source filter ignores both the extension and the center. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology

variable {E : Set ℝ} {x : ℝ}

theorem p285_l11 (E : Set ℝ) (x : ℝ) :
    x ∈ derivedSet E ↔ (𝓝[E \ {x}] x).NeBot := by
  exact accPt_principal_iff_nhdsWithin

abbrev AccumulationIffNontrivialPuncturedFilter := p285_l11

theorem p286_l11 {f g : ℝ → ℝ} (h : EqOn f g (E \ {x})) (L : ℝ) :
    Tendsto f (𝓝[E \ {x}] x) (𝓝 L) ↔ Tendsto g (𝓝[E \ {x}] x) (𝓝 L) := by
  exact tendsto_congr' h.eventuallyEq_nhdsWithin

abbrev ChangingTheCenterPreservesTheLimit := @p286_l11

theorem p286_l14 (hx : x ∉ derivedSet E) (f : ℝ → ℝ) (L : ℝ) :
    Tendsto f (𝓝[E \ {x}] x) (𝓝 L) := by
  rw [not_neBot.mp (mt (p285_l11 E x).mpr hx)]
  exact tendsto_bot

abbrev VacuousLimitAwayFromAccumulationPoints := @p286_l14

theorem definition_5_1 (hx : x ∈ derivedSet E) (f : ℝ → ℝ) (L : ℝ) :
    Tendsto f (𝓝[E \ {x}] x) (𝓝 L) ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ y ∈ E, y ≠ x → |y - x| < δ → |f y - L| < ε := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  simp only [Set.mem_sdiff, mem_singleton_iff, Real.dist_eq, and_imp]

abbrev LimitByPuncturedEpsilonDelta := @definition_5_1

theorem p286_l24 (x y δ : ℝ) :
    (0 < |y - x| ∧ |y - x| < δ ↔ y ∈ Ioo (x - δ) (x + δ) ∧ y ≠ x) ∧
    (y ∈ Ioo (x - δ) (x + δ) ↔ x - δ < y ∧ y < x + δ) := by
  refine ⟨?_, Iff.rfl⟩
  rw [abs_pos, sub_ne_zero, abs_lt, mem_Ioo]
  constructor
  · rintro ⟨hne, hl, hr⟩
    exact ⟨⟨by linarith, by linarith⟩, hne⟩
  · rintro ⟨⟨hl, hr⟩, hne⟩
    exact ⟨hne, by linarith, by linarith⟩

abbrev EquivalentDeletedIntervalConditions := p286_l24

theorem p287_l14 (f : ℝ → ℝ) (x d : ℝ) :
    HasDerivAt f d x ↔ Tendsto (fun y => (f y - f x) / (y - x)) (𝓝[≠] x) (𝓝 d) := by
  rw [hasDerivAt_iff_tendsto_slope]
  exact tendsto_congr (fun y => slope_def_field f x y)

abbrev DerivativeAsDeletedQuotientLimit := p287_l14

theorem p287_l21 {f : ℝ → ℝ} {L ε δ : ℝ}
    (h : ∀ y ∈ E, y ≠ x → |y - x| < δ → |f y - L| < ε) {r : ℝ} (hr : r ≤ δ) :
    ∀ y ∈ E, y ≠ x → |y - x| < r → f y ∈ Ioo (L - ε) (L + ε) := by
  intro y hy hn hd
  obtain ⟨hl, hu⟩ := abs_lt.mp (h y hy hn (hd.trans_le hr))
  exact ⟨by linarith, by linarith⟩

abbrev SmallerRadiusPreservesTargetStrip := @p287_l21

end Bruckner.ElementaryRealAnalysis.Chapter05
