import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Index

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section

open Complex Real
variable {a b : ℝ} {f g : ℝ → ℂ}

theorem exercise_8_24 (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (h : f a = f b)
    (hs : ∀ t ∈ Icc a b, f t ∈ slitPlane) : helper_index a b f = 0 := by
  rw [helper_index_eq hab (L := fun t => Complex.log (f t))
    ⟨hf.clog hs, fun t ht => Complex.exp_log (slitPlane_ne_zero (hs t ht))⟩, h, sub_self, zero_div]
noncomputable abbrev SlitIndex := @exercise_8_24

theorem exercise_8_24_translation (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (h : f a = f b) (hs : ∀ t ∈ Icc a b, f t ∈ slitPlane) :
    let F := fun c : ℝ => helper_index a b (fun t => f t + c)
    (∀ c ≥ 0, F c = 0) ∧ ContinuousOn F (Ici 0) ∧ Tendsto F atTop (𝓝 0) := by
  intro F
  have H : ∀ c ≥ 0, F c = 0 := by
    intro c hc
    apply exercise_8_24 (f := fun t => f t + c) hab (hf.add continuousOn_const) (by rw [h])
    intro t ht
    simp only [mem_slitPlane_iff, add_re, ofReal_re, add_im, ofReal_im, add_zero]
    exact (mem_slitPlane_iff.mp (hs t ht)).imp_left fun q => by linarith
  exact ⟨H, continuousOn_const.congr (fun c hc => H c hc),
    tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun c hc => (H c hc).symm)⟩
noncomputable abbrev TranslatedSlitIndex := @exercise_8_24_translation

theorem helper_index_ratio (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (h : f a = f b)
    (hn : ∀ t ∈ Icc a b, f t ≠ 0) (hg : ContinuousOn g (Icc a b)) (k : g a = g b)
    (hs : ∀ t ∈ Icc a b, g t / f t ∈ slitPlane) :
    helper_index a b g = helper_index a b f := by
  obtain ⟨L, H⟩ := helper_lift_exists hab hf hn
  have J : helper_lift a b g (fun t => L t + Complex.log (g t / f t)) := by
    refine ⟨H.1.add ((hg.div hf hn).clog hs), fun t ht => ?_⟩
    rw [Complex.exp_add, Complex.exp_log (slitPlane_ne_zero (hs t ht)), H.2 t ht,
      mul_div_cancel₀ _ (hn t ht)]
  rw [helper_index_eq hab J, helper_index_eq hab H, h, k, add_sub_add_right_eq_sub]
noncomputable abbrev SlitQuotientIndex := @helper_index_ratio

theorem exercise_8_25 (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (h : f a = f b)
    (hg : ContinuousOn g (Icc a b)) (k : g a = g b)
    (hs : ∀ t ∈ Icc a b, ‖g t - f t‖ < ‖f t‖) :
    helper_index a b g = helper_index a b f := by
  have hn : ∀ t ∈ Icc a b, f t ≠ 0 :=
    fun t ht => norm_pos_iff.mp ((norm_nonneg _).trans_lt (hs t ht))
  apply helper_index_ratio hab hf h hn hg k
  intro t ht
  apply ball_one_subset_slitPlane
  rw [Metric.mem_ball, dist_eq_norm, div_sub_one (hn t ht), norm_div,
    div_lt_iff₀ (norm_pos_iff.mpr (hn t ht)), one_mul]
  exact hs t ht
noncomputable abbrev IndexStability := @exercise_8_25

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
