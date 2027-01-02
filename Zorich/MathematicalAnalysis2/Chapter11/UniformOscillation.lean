import Zorich.MathematicalAnalysis2.Chapter09.GlobalContinuity

namespace Zorich.MathematicalAnalysis2.Chapter11
open Set Filter Topology Metric Chapter09
open Zorich.MathematicalAnalysis1.Chapter03
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X]

-- PDF 128:27–34. Oscillation on a set is a supremum of differences.
-- The pointwise oscillation is the limit for shrinking balls.
theorem p128_l27 (f : X → ℝ) (E : Set X) (x : X) :
    osc f E = (⨆ a ∈ E, ⨆ b ∈ E, ENNReal.ofReal |f a - f b|) ∧
    Tendsto (fun r => osc f (ball x r)) (𝓝[>] 0) (𝓝 (oscillation f x)) :=
  ⟨definition_3_2_16 f E, p049_l09 f x⟩

abbrev SetAndPointOscillation := @p128_l27

-- Keep the balls in X even if only their centers are restricted
-- to a compact set. This also applies to relative balls when X
-- is the domain of f equipped with its subspace metric.
theorem uniformOscillationOnCompactPart {Y : Type*} [MetricSpace Y] {K : Set X} (compact : IsCompact K)
    (f : X → Y) {threshold : ℝ≥0∞}
    (below : ∀ x ∈ K, oscillation f x < threshold) :
    ∃ δ > 0, ∀ x ∈ K, osc f (ball x δ) < threshold := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨a, member⟩
  · exact ⟨1, zero_lt_one, fun x hx => (notMem_empty x hx).elim⟩
  have localBound (x : K) : ∃ r > 0, osc f (ball x.val r) < threshold := by
    have small := (p049_l09 f x.val).eventually (gt_mem_nhds (below x.val x.property))
    obtain ⟨r, width, positive⟩ := (small.and self_mem_nhdsWithin).exists
    exact ⟨r, positive, width⟩
  choose radius positive small using localBound
  let halfBall := fun x : K => ball x.val (radius x / 2)
  have cover : K ⊆ ⋃ x, halfBall x := fun y hy =>
    mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (half_pos (positive ⟨y, hy⟩))⟩
  obtain ⟨centers, finiteCover⟩ := (definition_9_3_1 _).mp compact halfBall
    (fun _ => isOpen_ball) cover
  obtain ⟨first, selected, _⟩ := mem_iUnion₂.mp (finiteCover member)
  obtain ⟨m, _, minimal⟩ := centers.exists_min_image (fun x => radius x / 2) ⟨first, selected⟩
  refine ⟨radius m / 2, half_pos (positive m), ?_⟩
  intro x hx
  obtain ⟨c, chosen, near⟩ := mem_iUnion₂.mp (finiteCover hx)
  -- The half-radius margin accommodates the entire ball at x.
  have inclusion : ball x (radius m / 2) ⊆ ball c.val (radius c) := by
    intro y hy
    have center : dist x c.val < radius c / 2 := mem_ball.mp near
    apply mem_ball.mpr
    linarith [mem_ball.mp hy, minimal c chosen, dist_triangle y x c.val]
  exact (Metric.ediam_mono (image_mono inclusion)).trans_lt (small c)

-- PDF 128:35–38. The compact domain itself plays the role of X.
-- Oscillations may be infinite in general, but the common upper
-- bound ω₀ in this statement is finite.
theorem lemma_11_1_4 (compact : IsCompact (univ : Set X)) (f : X → ℝ)
    (ω₀ : ℝ≥0) (bound : ∀ x, oscillation f x ≤ ω₀) {ε : ℝ} (positive : 0 < ε) :
    ∃ δ > 0, ∀ x, osc f (ball x δ) < ENNReal.ofReal (ω₀ + ε) := by
  have threshold : (ω₀ : ℝ≥0∞) < ENNReal.ofReal (ω₀ + ε) := by
    rw [ENNReal.ofReal_add ω₀.coe_nonneg positive.le, ENNReal.ofReal_coe_nnreal]
    exact ENNReal.lt_add_right ENNReal.coe_ne_top (ENNReal.ofReal_pos.mpr positive).ne'
  obtain ⟨δ, radius, small⟩ := uniformOscillationOnCompactPart compact f
    (fun x _ => (bound x).trans_lt threshold)
  exact ⟨δ, radius, fun x => small x (mem_univ x)⟩

abbrev UniformBoundForLocalOscillations := @lemma_11_1_4

-- PDF 128:39–42. With ω₀ = 0 this recovers Cantor's theorem.
theorem p128_l39 (compact : IsCompact (univ : Set X)) {f : X → ℝ}
    (continuous : Continuous f) : UniformContinuous f := by
  have vanishes (x) : oscillation f x ≤ ((0 : ℝ≥0) : ℝ≥0∞) :=
    ((proposition_9_6_5 f x).mp continuous.continuousAt).le
  apply Metric.uniformContinuous_iff.mpr
  intro ε positive
  obtain ⟨δ, radius, small⟩ := lemma_11_1_4 compact f 0 vanishes positive
  simp only [NNReal.coe_zero, zero_add] at small
  refine ⟨δ, radius, fun x y near => ?_⟩
  have comparison := Metric.edist_le_ediam_of_mem
    (mem_image_of_mem f (mem_ball.mpr near)) (mem_image_of_mem f (mem_ball_self radius))
  have gap := comparison.trans_lt (small y)
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff positive] at gap
  exact gap

abbrev CantorFromZeroOscillation := @p128_l39

end Zorich.MathematicalAnalysis2.Chapter11
