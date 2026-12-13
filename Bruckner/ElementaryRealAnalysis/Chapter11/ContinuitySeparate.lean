import Bruckner.ElementaryRealAnalysis.Chapter11.ContinuityCounterexamples
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! Exercise 11.7.13 and Note 271. The first radius in the proposed argument
may depend on the moving first coordinate. Equicontinuity of the vertical
slices makes that choice independent of this coordinate, not necessarily of
the base height. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11

open Filter Set Topology

variable {f : Rn 2 → ℝ}

theorem p701_l05 (f : Rn 2 → ℝ) (x y x₀ y₀ : ℝ) :
    |f !₂[x, y] - f !₂[x₀, y₀]| ≤
      |f !₂[x, y] - f !₂[x, y₀]| + |f !₂[x, y₀] - f !₂[x₀, y₀]| :=
  dist_triangle (f !₂[x, y]) (f !₂[x, y₀]) (f !₂[x₀, y₀])

abbrev TriangleEstimateThroughTheMixedPoint := p701_l05

theorem p701_l06 (hf : SeparatelyContinuousOnPlane f) (x₀ y₀ ε : ℝ) (hε : 0 < ε) :
    (∀ x : ℝ, ∃ δ₁ > 0, ∀ ⦃y : ℝ⦄, |y - y₀| < δ₁ →
      |f !₂[x, y] - f !₂[x, y₀]| < ε / 2) ∧
    (∃ δ₂ > 0, ∀ ⦃x : ℝ⦄, |x - x₀| < δ₂ →
      |f !₂[x, y₀] - f !₂[x₀, y₀]| < ε / 2) :=
  ⟨fun x => Metric.continuousAt_iff.mp ((hf.1 x).continuousAt (x := y₀)) _ (half_pos hε),
    Metric.continuousAt_iff.mp ((hf.2 y₀).continuousAt (x := x₀)) _ (half_pos hε)⟩

abbrev SeparateContinuityGivesPointDependentRadii := @p701_l06

theorem exercise_11_7_13_a :
    SeparatelyContinuousOnPlane ParabolicRatio ∧
    (∀ x : ℝ, ∃ δ > 0, ∀ ⦃y : ℝ⦄, |y - 0| < δ →
      |ParabolicRatio !₂[x, y] - ParabolicRatio !₂[x, 0]| < 1 / 2) ∧
    (∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ x y : ℝ, |x| < η ∧ |y| < δ ∧
      1 / 2 ≤ |ParabolicRatio !₂[x, y] - ParabolicRatio !₂[x, 0]|) := by
  have hs := exercise_11_7_12_separate.2
  refine ⟨hs, (p701_l06 hs 0 0 1 zero_lt_one).1, ?_⟩
  intro η hη δ hδ
  obtain ⟨x, hx, hxm⟩ := exists_between (lt_min hη (lt_min zero_lt_one hδ))
  obtain ⟨hxη, hx'⟩ := lt_min_iff.mp hxm
  obtain ⟨hx1, hxδ⟩ := lt_min_iff.mp hx'
  refine ⟨x, x ^ 2, by rwa [abs_of_pos hx], ?_, ?_⟩
  · rw [abs_of_nonneg (sq_nonneg x)]
    exact lt_trans (by nlinarith : x ^ 2 < x) hxδ
  · have hzero : ParabolicRatio !₂[x, 0] = 0 := by
      change 2 * x ^ 2 * 0 / (x ^ 4 + 0 ^ 2) = 0
      simp
    rw [note_270_value hx.ne', hzero]
    norm_num

abbrev NoCommonVerticalRadiusEvenForNearbyFirstCoordinates := exercise_11_7_13_a

theorem note_271_b (f : Rn 2 → ℝ) (y₀ : ℝ) :
    EquicontinuousAt (fun x y : ℝ => f !₂[x, y]) y₀ ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x y : ℝ, |y - y₀| < δ → |f !₂[x, y] - f !₂[x, y₀]| < ε := by
  rw [Metric.equicontinuousAt_iff]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hh⟩ := h ε hε
    refine ⟨δ, hδ, fun x y hy => ?_⟩
    rw [← Real.dist_eq, dist_comm]
    exact hh y hy x
  · intro h ε hε
    obtain ⟨δ, hδ, hh⟩ := h ε hε
    refine ⟨δ, hδ, fun y hy x => ?_⟩
    rw [dist_comm]
    exact hh x y hy

abbrev AVerticalRadiusUniformInTheFirstCoordinate := note_271_b

theorem note_271_a :
    ¬ EquicontinuousAt (fun x y : ℝ => ParabolicRatio !₂[x, y]) 0 := by
  intro h
  obtain ⟨δ, hδ, hh⟩ := (note_271_b ParabolicRatio 0).mp h (1 / 2) (by norm_num)
  obtain ⟨x, y, _, hy, hbad⟩ := exercise_11_7_13_a.2.2 1 zero_lt_one δ hδ
  exact (not_lt_of_ge hbad) (hh x y (by simpa using hy))

abbrev ParabolicSlicesFailEquicontinuityAtZero := note_271_a

theorem p701_l10 (f : Rn 2 → ℝ) {x₀ y₀ ε δ₁ δ₂ : ℝ}
    (hy : ∀ x y : ℝ, |y - y₀| < δ₁ → |f !₂[x, y] - f !₂[x, y₀]| < ε / 2)
    (hx : ∀ ⦃x : ℝ⦄, |x - x₀| < δ₂ → |f !₂[x, y₀] - f !₂[x₀, y₀]| < ε / 2)
    (x y : ℝ) (hx' : |x - x₀| < min δ₁ δ₂) (hy' : |y - y₀| < min δ₁ δ₂) :
    |f !₂[x, y] - f !₂[x₀, y₀]| < ε := by
  refine lt_of_le_of_lt (p701_l05 f x y x₀ y₀) ?_
  have h₁ := hy x y (lt_of_lt_of_le hy' (min_le_left _ _))
  have h₂ := hx (lt_of_lt_of_le hx' (min_le_right _ _))
  linarith

abbrev MinimumRadiusWorksWithUniformVerticalControl := @p701_l10

private theorem pairOfCoordinates (z : Rn 2) : (!₂[z 0, z 1] : Rn 2) = z := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

theorem exercise_11_7_13_b (hf : SeparatelyContinuousOnPlane f)
    (hu : Equicontinuous (fun x y : ℝ => f !₂[x, y])) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ₁, h₁, hy⟩ := (note_271_b f (a 1)).mp (hu (a 1)) (ε / 2) (half_pos hε)
  obtain ⟨δ₂, h₂, hx⟩ := (p701_l06 hf (a 0) (a 1) ε hε).2
  refine ⟨min δ₁ δ₂, lt_min h₁ h₂, ?_⟩
  intro z hz
  have h := p701_l10 f hy hx (z 0) (z 1)
    (lt_of_le_of_lt (PiLp.dist_apply_le z a 0) hz)
    (lt_of_le_of_lt (PiLp.dist_apply_le z a 1) hz)
  simpa only [pairOfCoordinates, Real.dist_eq] using h

abbrev SeparateContinuityWithEquicontinuousVerticalSlices := @exercise_11_7_13_b

/-- Each order of iteration has an actual inner-limit function, not just
a choice of a value for a possibly nonexistent limit. -/
abbrev p701_l15 (f : Rn 2 → ℝ) (x₀ y₀ L : ℝ) : Prop :=
  (∃ g : ℝ → ℝ, (∀ x : ℝ, Tendsto (fun y : ℝ => f !₂[x, y]) (𝓝[≠] y₀) (𝓝 (g x))) ∧
    Tendsto g (𝓝[≠] x₀) (𝓝 L)) ∧
  (∃ h : ℝ → ℝ, (∀ y : ℝ, Tendsto (fun x : ℝ => f !₂[x, y]) (𝓝[≠] x₀) (𝓝 (h y))) ∧
    Tendsto h (𝓝[≠] y₀) (𝓝 L))

abbrev BothIteratedPlaneLimitsEqual := p701_l15

private theorem sliceLimit {g : ℝ → ℝ} (hg : Continuous g) (a : ℝ) :
    Tendsto g (𝓝[≠] a) (𝓝 (g a)) :=
  hg.continuousWithinAt.tendsto

theorem exercise_11_7_13_c (hf : SeparatelyContinuousOnPlane f) (x₀ y₀ : ℝ) :
    BothIteratedPlaneLimitsEqual f x₀ y₀ (f !₂[x₀, y₀]) :=
  ⟨⟨fun x => f !₂[x, y₀], fun x => sliceLimit (hf.1 x) y₀, sliceLimit (hf.2 y₀) x₀⟩,
    ⟨fun y => f !₂[x₀, y], fun y => sliceLimit (hf.2 y) x₀, sliceLimit (hf.1 x₀) y₀⟩⟩

abbrev SeparateContinuityGivesBothIteratedLimits := @exercise_11_7_13_c

theorem note_271_c :
    (BothIteratedPlaneLimitsEqual DiagonalRatio 0 0 0 ∧
      ¬ ∃ L, Tendsto DiagonalRatio (𝓝[≠] 0) (𝓝 L)) ∧
    (BothIteratedPlaneLimitsEqual ParabolicRatio 0 0 0 ∧
      ¬ ∃ L, Tendsto ParabolicRatio (𝓝[≠] 0) (𝓝 L)) := by
  have hz : (!₂[0, 0] : Rn 2) = 0 := pairOfCoordinates 0
  refine ⟨⟨?_, example_11_42.2.2.2⟩, ⟨?_, exercise_11_7_12_b.2⟩⟩
  · simpa only [hz, example_11_42.1] using exercise_11_7_13_c example_11_42.2.1 0 0
  · simpa only [hz, exercise_11_7_12_separate.1] using
      exercise_11_7_13_c exercise_11_7_12_separate.2 0 0

abbrev TwoRatiosWithEqualIteratedButNoJointLimit := note_271_c

theorem exercise_11_7_13_c_joint :
    ∃ g : Rn 2 → ℝ, SeparatelyContinuousOnPlane g ∧
      (∀ x y : ℝ, BothIteratedPlaneLimitsEqual g x y (g !₂[x, y])) ∧
      ¬ ∃ L, Tendsto g (𝓝[≠] 0) (𝓝 L) :=
  ⟨DiagonalRatio, example_11_42.2.1, exercise_11_7_13_c example_11_42.2.1, note_271_c.1.2⟩

abbrev EverywhereEqualIteratedLimitsNeedNotGiveAJointLimit := exercise_11_7_13_c_joint

end Bruckner.ElementaryRealAnalysis.Chapter11
