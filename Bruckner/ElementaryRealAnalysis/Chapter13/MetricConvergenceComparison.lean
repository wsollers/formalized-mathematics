import Bruckner.ElementaryRealAnalysis.Chapter13.MetricConvergence
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! §13.4, Exercises 9–12. Comparing distances without replacing the
ambient topology on the carrier. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Filter Chapter11
open scoped Topology

variable {X : Type*}

theorem note_300 (t : ℝ) (ht : 0 ≤ t) :
    t / (1 + t) ≤ t ∧ (t ≤ 1 → t / 4 ≤ t / (1 + t)) :=
  ⟨div_le_self ht (by linarith), fun h =>
    div_le_div_of_nonneg_left ht (by linarith) (by linarith)⟩

abbrev BoundsForCompressedDistance := note_300

private theorem compressed_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    s / (1 + s) ≤ t / (1 + t) := by
  rw [div_le_div_iff₀ (by linarith : 0 < 1 + s) (by linarith : 0 < 1 + t)]
  linarith

theorem note_301 [MetricSpace X] :
    MetricLaws (fun x y : X => min 1 (dist x y)) ∧
    MetricLaws (fun x y : X => dist x y / (1 + dist x y)) := by
  constructor
  · refine ⟨fun _ _ => le_min zero_le_one dist_nonneg, ?_, ?_, ?_⟩
    · intro x y
      by_cases h : x = y
      · simp [h]
      · exact iff_of_false (lt_min zero_lt_one (dist_pos.mpr h)).ne' h
    · intro x y
      dsimp only
      rw [dist_comm x y]
    · intro x y z
      have hx : 0 ≤ min 1 (dist x z) := le_min zero_le_one dist_nonneg
      have hy : 0 ≤ min 1 (dist z y) := le_min zero_le_one dist_nonneg
      dsimp only
      rcases le_total 1 (dist x z) with h | h
      · rw [min_eq_left h]
        exact (min_le_left _ _).trans (le_add_of_nonneg_right hy)
      rcases le_total 1 (dist z y) with k | k
      · rw [min_eq_left k]
        exact (min_le_left _ _).trans (le_add_of_nonneg_left hx)
      rw [min_eq_right h, min_eq_right k]
      exact (min_le_right _ _).trans (dist_triangle _ _ _)
  · refine ⟨fun _ _ => div_nonneg dist_nonneg (by positivity), ?_, ?_, ?_⟩
    · intro x y
      have h : 1 + dist x y ≠ 0 := by positivity
      simp [div_eq_zero_iff, h]
    · intro x y
      dsimp only
      rw [dist_comm x y]
    · intro x y z
      refine (compressed_mono dist_nonneg (dist_triangle x z y)).trans ?_
      rw [add_div]
      exact add_le_add
        (div_le_div_of_nonneg_left dist_nonneg (by positivity) (by linarith [dist_nonneg (x := z) (y := y)]))
        (div_le_div_of_nonneg_left dist_nonneg (by positivity) (by linarith [dist_nonneg (x := x) (y := z)]))

abbrev BothBoundedTransformsAreMetrics := @note_301

theorem exercise_13_4_10 [MetricSpace X] (u : ℕ → X) (x : X) :
    (Tendsto u atTop (𝓝 x) ↔ Tendsto (fun k => min 1 (dist (u k) x)) atTop (𝓝 0)) ∧
    (Tendsto u atTop (𝓝 x) ↔
      Tendsto (fun k => dist (u k) x / (1 + dist (u k) x)) atTop (𝓝 0)) := by
  rw [tendsto_iff_dist_tendsto_zero (f := u)]
  constructor
  · constructor
    · exact fun h => squeeze_zero (fun _ => le_min zero_le_one dist_nonneg)
        (fun _ => min_le_right _ _) h
    · intro h
      apply h.congr'
      filter_upwards [h.eventually_lt_const zero_lt_one] with k hk
      exact min_eq_right (le_of_lt ((min_lt_iff.mp hk).resolve_left (lt_irrefl _)))
  · constructor
    · exact fun h => squeeze_zero (fun _ => div_nonneg dist_nonneg (by positivity))
        (fun _ => (note_300 _ dist_nonneg).1) h
    · intro h
      have h4 := h.const_mul 4
      rw [mul_zero] at h4
      refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h4
      filter_upwards [h.eventually_lt_const (show (0 : ℝ) < 1 / (1 + 1) by norm_num)] with k hk
      have hsmall : dist (u k) x ≤ 1 :=
        le_of_not_gt fun hg => hk.not_ge (compressed_mono zero_le_one hg.le)
      linarith [(note_300 _ dist_nonneg).2 hsmall]

abbrev BoundedMetricTransformsPreserveLimits := @exercise_13_4_10

theorem exercise_13_4_9_a (u : ℕ → ℝ) (x : ℝ) :
    Tendsto u atTop (𝓝 x) ↔ Tendsto (fun k => |u k - x|) atTop (𝓝 0) :=
  p832_l31 u x

abbrev OrdinaryRealMetricLimit := exercise_13_4_9_a

theorem exercise_13_4_9_b (u : ℕ → ℝ) (x : ℝ) :
    Tendsto u atTop (𝓝 x) ↔ Tendsto (fun k => min 1 |u k - x|) atTop (𝓝 0) := by
  simpa only [Real.dist_eq] using (exercise_13_4_10 u x).1

abbrev TruncatedRealMetricLimit := exercise_13_4_9_b

theorem exercise_13_4_9_c (u : ℕ → ℝ) (x : ℝ) :
    Tendsto u atTop (𝓝 x) ↔
      Tendsto (fun k => |u k - x| / (1 + |u k - x|)) atTop (𝓝 0) := by
  simpa only [Real.dist_eq] using (exercise_13_4_10 u x).2

abbrev CompressedRealMetricLimit := exercise_13_4_9_c

theorem p836_l12 :
    ∃ x y : ℝ, |x - y| / (1 + |x - y|) < min 1 |x - y| ∧ min 1 |x - y| < |x - y| :=
  ⟨2, 0, by norm_num⟩

abbrev ThreeDistinctRealDistances := p836_l12

theorem exercise_13_4_11 (u : ℕ → Rn 2) (x : Rn 2) :
    (Tendsto u atTop (𝓝 x) ↔
      Tendsto (fun k => |u k 0 - x 0| + |u k 1 - x 1|) atTop (𝓝 0)) ∧
    (Tendsto u atTop (𝓝 x) ↔
      Tendsto (fun k => max |u k 0 - x 0| |u k 1 - x 1|) atTop (𝓝 0)) := by
  have coord (h : Tendsto u atTop (𝓝 x)) (i : Fin 2) :=
    (p832_l31 _ _).mp ((exercise_13_4_2 u x).mp h i)
  constructor
  · constructor
    · intro h
      simpa only [add_zero] using (coord h 0).add (coord h 1)
    · exact fun h => tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero (fun _ => dist_nonneg) (fun k => (p833_l22 (u k) x).2.2) h)
  · constructor
    · intro h
      simpa only [max_self] using (coord h 0).max (coord h 1)
    · intro h
      apply (example_13_16 _ _).mpr
      exact ⟨(p832_l31 _ _).mpr (squeeze_zero (fun _ => abs_nonneg _) (fun _ => le_max_left _ _) h),
        (p832_l31 _ _).mpr (squeeze_zero (fun _ => abs_nonneg _) (fun _ => le_max_right _ _) h)⟩

abbrev PlaneSumAndMaximumMetricsPreserveLimits := exercise_13_4_11

theorem p836_l18 :
    ∃ x y : Rn 2, max |x 0 - y 0| |x 1 - y 1| < dist x y ∧
      dist x y < |x 0 - y 0| + |x 1 - y 1| := by
  let x : Rn 2 := WithLp.toLp 2 ![(1 : ℝ), 1]
  let y : Rn 2 := WithLp.toLp 2 ![(0 : ℝ), 0]
  refine ⟨x, y, ?_⟩
  have hs := PiLp.dist_sq_eq_of_L2 x y
  rw [Fin.sum_univ_two, Real.dist_eq, Real.dist_eq] at hs
  change dist x y ^ 2 = |(1 : ℝ) - 0| ^ 2 + |(1 : ℝ) - 0| ^ 2 at hs
  change max |(1 : ℝ) - 0| |(1 : ℝ) - 0| < dist x y ∧ dist x y < |(1 : ℝ) - 0| + |(1 : ℝ) - 0|
  norm_num at hs ⊢
  constructor <;> nlinarith [show 0 ≤ dist x y from dist_nonneg]

abbrev ThreeDistinctPlaneDistances := p836_l18

section Comparison
variable {d₁ d₂ : X → X → ℝ} {m M : ℝ} {u : ℕ → X} {z : X}

theorem exercise_13_4_12_a (hd₁ : MetricLaws d₁) (_hd₂ : MetricLaws d₂) (_hM : 0 < M)
    (h : ∀ x y, d₁ x y ≤ M * d₂ x y)
    (hu : Tendsto (fun k => d₂ (u k) z) atTop (𝓝 0)) :
    Tendsto (fun k => d₁ (u k) z) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => hd₁.1 _ _) (fun _ => h _ _) ?_
  simpa only [mul_zero] using hu.const_mul M

abbrev DominationTransfersMetricLimits := @exercise_13_4_12_a

theorem exercise_13_4_12_b (hd₁ : MetricLaws d₁) (hd₂ : MetricLaws d₂) (hm : 0 < m)
    (h : ∀ x y, m * d₁ x y ≤ d₂ x y)
    (hu : Tendsto (fun k => d₂ (u k) z) atTop (𝓝 0)) :
    Tendsto (fun k => d₁ (u k) z) atTop (𝓝 0) := by
  refine exercise_13_4_12_a hd₁ hd₂ (inv_pos.mpr hm) (fun x y => ?_) hu
  rw [inv_mul_eq_div, le_div_iff₀ hm, mul_comm]
  exact h x y

abbrev PositiveLowerComparisonTransfersLimits := @exercise_13_4_12_b

theorem exercise_13_4_12_c (hd₁ : MetricLaws d₁) (hd₂ : MetricLaws d₂) (hm : 0 < m)
    (hM : 0 < M) (h : ∀ x y, m * d₁ x y ≤ d₂ x y ∧ d₂ x y ≤ M * d₁ x y) :
    Tendsto (fun k => d₁ (u k) z) atTop (𝓝 0) ↔
      Tendsto (fun k => d₂ (u k) z) atTop (𝓝 0) :=
  ⟨exercise_13_4_12_a hd₂ hd₁ hM (fun x y => (h x y).2),
    exercise_13_4_12_b hd₁ hd₂ hm (fun x y => (h x y).1)⟩

abbrev TwoSidedMetricComparisonPreservesLimits := @exercise_13_4_12_c

end Comparison

end Bruckner.ElementaryRealAnalysis.Chapter13
