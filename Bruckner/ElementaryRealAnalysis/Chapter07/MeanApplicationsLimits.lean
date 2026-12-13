import Bruckner.ElementaryRealAnalysis.Chapter03.Criteria
import Bruckner.ElementaryRealAnalysis.Chapter07.MeanApplications

/-! §7.6.2, Exercises 12–15. Limits of derivatives are taken only where
the derivative exists. At zero on a half-line only the right derivative is used. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set Filter
open scoped Topology

variable {a b C x : ℝ} {f d : ℝ → ℝ}

theorem note_189 (hd : DifferentiableOn ℝ f (Ici 0)) (hx : 0 ≤ x) (hxa : 0 ≤ x + a) :
    ∃ ξ ∈ Icc (min x (x + a)) (max x (x + a)), f (x + a) - f x = a * deriv f ξ := by
  by_cases ha : a = 0
  · exact ⟨x, by simp [ha], by simp [ha]⟩
  have hsub : Icc (min x (x + a)) (max x (x + a)) ⊆ Ici 0 :=
    fun _ ht => (le_min hx hxa).trans ht.1
  obtain ⟨ξ, hξ, he⟩ := MeanApplications.chord (hd.continuousOn.mono hsub)
    (hd.mono (Ioo_subset_Icc_self.trans hsub))
    (show x ∈ Icc _ _ from ⟨min_le_left _ _, le_max_left _ _⟩)
    (show x + a ∈ Icc _ _ from ⟨min_le_right _ _, le_max_right _ _⟩)
    (by intro h; exact ha (by linarith))
  rw [slope_def_field, add_sub_cancel_left] at he
  exact ⟨ξ, Ioo_subset_Icc_self hξ, by rw [he, mul_div_cancel₀ _ ha]⟩

abbrev TranslatedIncrementAtIntermediateDerivative := @note_189

theorem exercise_7_6_12 (a : ℝ) (hd : DifferentiableOn ℝ f (Ici 0))
    (hl : Tendsto (deriv f) atTop (𝓝 C)) :
    Tendsto (fun x => f (x + a) - f x) atTop (𝓝 (a * C)) := by
  refine tendsto_iff_forall_eventually_mem.mpr fun S hS => ?_
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((hl.const_mul a).eventually_mem hS)
  filter_upwards [eventually_ge_atTop (max 0 T), eventually_ge_atTop (max 0 T - a)]
    with x hx hxa
  have hx' := max_le_iff.mp hx
  have hxa' := max_le_iff.mp (sub_le_iff_le_add.mp hxa)
  obtain ⟨ξ, hξ, he⟩ := note_189 hd hx'.1 hxa'.1
  rw [he]
  exact hT ξ ((le_min hx'.2 hxa'.2).trans hξ.1)

abbrev LimitOfFixedIncrementsAtInfinity := @exercise_7_6_12

theorem note_190 (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (hd : DifferentiableOn ℝ f (Ioo a b)) (hl : Tendsto (deriv f) (𝓝[>] a) (𝓝 C)) :
    Tendsto (fun x => (f x - f a) / (x - a)) (𝓝[>] a) (𝓝 C) := by
  refine tendsto_iff_forall_eventually_mem.mpr fun S hS => ?_
  obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hl.eventually_mem hS)
  filter_upwards [Ioo_mem_nhdsGT hab, Ioo_mem_nhdsGT hu] with t ht htu
  obtain ⟨ξ, hξ, he⟩ := exists_deriv_eq_slope f ht.1
    (hc.mono (Icc_subset_Icc le_rfl ht.2.le)) (hd.mono (Ioo_subset_Ioo le_rfl ht.2.le))
  rw [← he]
  exact hs ⟨hξ.1, hξ.2.trans htu.2⟩

abbrev RightSecantLimitByMeanValues := @note_190

theorem exercise_7_6_13 (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (hd : DifferentiableOn ℝ f (Ioo a b)) (hl : Tendsto (deriv f) (𝓝[>] a) (𝓝 C)) :
    HasDerivWithinAt f C (Ici a) a := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
  rw [show slope f a = fun x => (f x - f a) / (x - a) from funext (slope_def_field f a)]
  exact note_190 hab hc hd hl

abbrev RightDerivativeEqualsLimitOfDerivatives := @exercise_7_6_13

theorem exercise_7_6_14 (hc : Continuous f)
    (hd : ∀ᶠ y in 𝓝[≠] x, DifferentiableAt ℝ f y)
    (hl : Tendsto (deriv f) (𝓝[≠] x) (𝓝 C)) : HasDerivAt f C x := by
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · refine tendsto_iff_forall_eventually_mem.mpr fun S hS => ?_
    have hh := (hd.and (hl.eventually_mem hS)).filter_mono (nhdsLT_le_nhdsNE x)
    obtain ⟨u, hu, hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hh
    filter_upwards [Ioo_mem_nhdsLT hu] with t ht
    have hsub := Ioo_subset_Ioo ht.1.le (le_refl x)
    obtain ⟨ξ, hξ, he⟩ := exists_deriv_eq_slope' f ht.2 hc.continuousOn
      (fun _ hy => (hs (hsub hy)).1.differentiableWithinAt)
    rw [slope_comm, ← he]
    exact (hs (hsub hξ)).2
  · obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (hd.filter_mono (nhdsGT_le_nhdsNE x))
    have hr := exercise_7_6_13 hu hc.continuousOn
      (fun _ hy => (hs hy).differentiableWithinAt) (hl.mono_left (nhdsGT_le_nhdsNE x))
    rwa [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at hr

abbrev RemovableGapInDerivative := @exercise_7_6_14

theorem note_191 (hc : Continuous f) (hd : ∀ᶠ y in 𝓝[≠] x, DifferentiableAt ℝ f y)
    (hl : Tendsto (deriv f) (𝓝[≠] x) (𝓝 C)) : ContinuousAt (deriv f) x := by
  rw [continuousAt_iff_punctured_nhds, (exercise_7_6_14 hc hd hl).deriv]
  exact hl

abbrev DerivativeContinuousAtFilledGap := @note_191

theorem exercise_7_6_14_continuity (hc : Continuous f)
    (hd : ∀ᶠ y in 𝓝[≠] x, DifferentiableAt ℝ f y)
    (hl : Tendsto (deriv f) (𝓝[≠] x) (𝓝 C)) :
    DifferentiableAt ℝ f x ∧ ContinuousAt (deriv f) x :=
  ⟨(exercise_7_6_14 hc hd hl).differentiableAt, note_191 hc hd hl⟩

abbrev DifferentiabilityAndDerivativeContinuityAtLimitPoint := @exercise_7_6_14_continuity

theorem note_192 (hd : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt f (d x) (Ici 0) x)
    (hp : ∀ x ∈ Ici (0 : ℝ), 0 < d x) (hm : StrictAntiOn d (Ici 0)) :
    StrictMonoOn f (Ici 0) ∧ ∀ n : ℕ,
      f ((n : ℝ) + 1) - f 1 ≤ ∑ k ∈ Finset.range n, d ((k : ℝ) + 1) ∧
      (∑ k ∈ Finset.range n, d ((k : ℝ) + 1)) ≤ f n - f 0 := by
  have hc : ContinuousOn f (Ici 0) := fun x hx => (hd x hx).continuousWithinAt
  have hstep (t : ℝ) (ht : 0 ≤ t) :
      d (t + 1) < f (t + 1) - f t ∧ f (t + 1) - f t < d t := by
    obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope f d (lt_add_one t)
      (hc.mono fun _ hy => ht.trans hy.1)
      (fun y hy => (hd y (ht.trans hy.1.le)).hasDerivAt (Ici_mem_nhds (ht.trans_lt hy.1)))
    rw [add_sub_cancel_left, div_one] at he
    have hξ' : ξ ∈ Ici (0 : ℝ) := ht.trans hξ.1.le
    rw [← he]
    exact ⟨hm hξ' (ht.trans (lt_add_one t).le) hξ.2, hm ht hξ' hξ.1⟩
  refine ⟨strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _) hc
    (fun x hx => (hd x (interior_subset hx)).mono interior_subset)
    (fun x hx => hp x (interior_subset hx)), fun n => ⟨?_, ?_⟩⟩
  · have hsum := Finset.sum_range_sub (fun k : ℕ => f ((k : ℝ) + 1)) n
    simp only [Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one] at hsum
    rw [← hsum]
    exact Finset.sum_le_sum fun k _ => (hstep ((k : ℝ) + 1) (by positivity)).2.le
  · have hsum := Finset.sum_range_sub (fun k : ℕ => f k) n
    simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] at hsum
    rw [← hsum]
    exact Finset.sum_le_sum fun k _ => (hstep k (Nat.cast_nonneg _)).1.le

abbrev TelescopingBoundsForDecreasingDerivative := @note_192

theorem exercise_7_6_15 (hd : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt f (d x) (Ici 0) x)
    (hp : ∀ x ∈ Ici (0 : ℝ), 0 < d x) (hm : StrictAntiOn d (Ici 0)) :
    (∃ s, Chapter03.OrderedSum (fun k => d ((k : ℝ) + 1)) s) ↔
      ∃ M : ℝ, ∀ x ∈ Ici (0 : ℝ), |f x| ≤ M := by
  obtain ⟨hf, hsum⟩ := note_192 hd hp hm
  have hpos (k : ℕ) : 0 ≤ d ((k : ℝ) + 1) :=
    (hp _ (show 0 ≤ (k : ℝ) + 1 by positivity)).le
  rw [Chapter03.p154_l31 hpos]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨max (-f 0) (M + f 1), fun x hx => abs_le.mpr ⟨?_, ?_⟩⟩
    · have hl := hf.monotoneOn (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) hx hx
      linarith [le_max_left (-f 0) (M + f 1)]
    · obtain ⟨n, hn⟩ := exists_nat_gt x
      have hu := hf hx (show 0 ≤ (n : ℝ) + 1 by positivity) (hn.trans (lt_add_one _))
      exact le_trans (by linarith [(hsum n).1.trans (hM n)] : f x ≤ M + f 1) (le_max_right _ _)
  · rintro ⟨M, hM⟩
    exact ⟨M - f 0, fun n => (hsum n).2.trans
      (sub_le_sub ((le_abs_self _).trans (hM n (mem_Ici.mpr (Nat.cast_nonneg _)))) le_rfl)⟩

abbrev DerivativeSeriesIffBoundedOnHalfLine := @exercise_7_6_15

end Bruckner.ElementaryRealAnalysis.Chapter07
