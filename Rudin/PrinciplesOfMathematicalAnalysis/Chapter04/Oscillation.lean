import Rudin.PrinciplesOfMathematicalAnalysis.Chapter04.Connected

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
open Filter Topology Set
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

open Real

-- Real inversion is total with zero inverse zero, so the prescribed origin value is included.
noncomputable def example_4_27d (x : ℝ) : ℝ := sin (1 / x)
noncomputable abbrev OscillatingSineReciprocal := @example_4_27d

theorem example_4_27d_away {x : ℝ} (hx : x ≠ 0) : ContinuousAt example_4_27d x :=
  continuous_sin.continuousAt.comp (continuousAt_const.div continuousAt_id hx)
abbrev SineReciprocalContinuousOffZero := @example_4_27d_away

theorem helper_sine_right {b : ℝ} (hb : 0 < b) :
    Icc (-1 : ℝ) 1 ⊆ example_4_27d '' Ioo 0 b := by
  intro y hy
  obtain ⟨x, _, hx⟩ := surjOn_sin hy
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 / b - x) / (2 * π))
  have h := (div_lt_iff₀ two_pi_pos).mp hn
  let z := x + n * (2 * π)
  have hz : 1 / b < z := by unfold z; linarith
  have hp : 0 < z := lt_trans (by positivity) hz
  refine ⟨1 / z, ⟨by positivity, (div_lt_iff₀ hp).mpr ?_⟩, ?_⟩
  · rw [mul_comm]
    exact (div_lt_iff₀ hb).mp hz
  · rw [example_4_27d, one_div_one_div]
    exact (sin_add_nat_mul_two_pi x n).trans hx
abbrev EverySineValueArbitrarilyCloseOnRight := @helper_sine_right

theorem helper_sine_left {a : ℝ} (ha : a < 0) :
    Icc (-1 : ℝ) 1 ⊆ example_4_27d '' Ioo a 0 := by
  intro y hy
  obtain ⟨x, hx, e⟩ := helper_sine_right (neg_pos.mpr ha)
    (show -y ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [hy.2], by linarith [hy.1]⟩)
  refine ⟨-x, ⟨by linarith [hx.2], neg_neg_of_pos hx.1⟩, ?_⟩
  simp [example_4_27d, div_neg, sin_neg] at e ⊢
  linarith
abbrev EverySineValueArbitrarilyCloseOnLeft := @helper_sine_left

theorem helper_no_sine_limit (s : Set ℝ)
    (h : ∀ δ > 0, Icc (-1 : ℝ) 1 ⊆ example_4_27d '' (s ∩ Metric.ball 0 δ)) :
    ¬∃ q, Tendsto example_4_27d (𝓝[s] 0) (𝓝 q) := by
  rintro ⟨q, hq⟩
  obtain ⟨δ, hd, H⟩ := Metric.tendsto_nhdsWithin_nhds.mp hq 1 one_pos
  have hr : ∀ y ∈ Icc (-1 : ℝ) 1, |y - q| < 1 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := h δ hd hy
    simpa only [Real.dist_eq] using H hx.1 (Metric.mem_ball.mp hx.2)
  linarith [(abs_lt.mp (hr 1 ⟨by norm_num, le_rfl⟩)).2,
    (abs_lt.mp (hr (-1) ⟨le_rfl, by norm_num⟩)).1]
abbrev FullOscillationRulesOutLimit := @helper_no_sine_limit

theorem example_4_27d_sides :
    (¬∃ q, Tendsto example_4_27d (𝓝[>] 0) (𝓝 q)) ∧
    (¬∃ q, Tendsto example_4_27d (𝓝[<] 0) (𝓝 q)) := by
  constructor
  · apply helper_no_sine_limit
    intro δ hd
    refine (helper_sine_right hd).trans (image_mono ?_)
    intro x hx
    exact ⟨hx.1, by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hx.1] using hx.2⟩
  apply helper_no_sine_limit
  intro δ hd
  refine (helper_sine_left (neg_neg_of_pos hd)).trans (image_mono ?_)
  intro x hx
  exact ⟨hx.2, by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hx.2]; linarith [hx.1]⟩
abbrev SineReciprocalHasNeitherSideLimit := @example_4_27d_sides

theorem remark_4_24 : ¬ContinuousAt example_4_27d 0 ∧
    ∀ a b : ℝ, a < b →
      Ioo (example_4_27d a) (example_4_27d b) ∪ Ioo (example_4_27d b) (example_4_27d a)
        ⊆ example_4_27d '' Ioo a b := by
  refine ⟨fun h => example_4_27d_sides.1 ⟨_, h.continuousWithinAt⟩, ?_⟩
  intro a b hab
  by_cases h : (0 : ℝ) ∈ Icc a b
  · have hs : Icc (-1 : ℝ) 1 ⊆ example_4_27d '' Ioo a b := by
      rcases lt_or_eq_of_le h.1 with ha | ha
      · exact (helper_sine_left ha).trans (image_mono (Ioo_subset_Ioo le_rfl h.2))
      subst a
      exact helper_sine_right hab
    have ha : example_4_27d a ∈ Icc (-1 : ℝ) 1 := sin_mem_Icc _
    have hb : example_4_27d b ∈ Icc (-1 : ℝ) 1 := sin_mem_Icc _
    apply Subset.trans _ hs
    rintro y (hy | hy)
    · exact ⟨ha.1.trans hy.1.le, hy.2.le.trans hb.2⟩
    exact ⟨hb.1.trans hy.1.le, hy.2.le.trans ha.2⟩
  have hc : ContinuousOn example_4_27d (Icc a b) :=
    fun x hx => (example_4_27d_away (fun e => h (e ▸ hx))).continuousWithinAt
  exact union_subset (theorem_4_23 hab.le hc).1 (theorem_4_23 hab.le hc).2
abbrev IntermediateValuesWithoutContinuity := @remark_4_24

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
