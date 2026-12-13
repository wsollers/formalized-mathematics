import Bruckner.ElementaryRealAnalysis.Chapter07.ConvexExercisesInflection
import Bruckner.ElementaryRealAnalysis.Chapter07.DerivativeContinuityNowhere
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Monotone

/-! Note 211, continuation on p. 482. Weak tangent contact permits
affine germs, which must be excluded from the analytic equivalence. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set Filter MeasureTheory
open scoped Topology

theorem note_211_analytic_counterexample :
    ∃ F : ℝ → ℝ, AnalyticOnNhd ℝ F univ ∧
      InflectionC F (-1) 1 0 ∧ ¬ InflectionB F (-1) 1 0 := by
  refine ⟨fun _ => 0, fun _ _ => analyticAt_const, ?_, ?_⟩
  · exact ⟨-1, ⟨le_rfl, by norm_num⟩, 1, ⟨by norm_num, le_rfl⟩, .inl (by simp)⟩
  · rintro ⟨l, hl, r, hr, h⟩
    obtain ⟨u, hu, hur⟩ := exists_between hr.1
    have hmem : u ∈ Ioo l r := ⟨hl.2.trans hu, hur⟩
    rcases h with h | h <;> simpa using h u hmem hu.ne'

abbrev AnalyticAffineContactDoesNotForceStrictExtremum := note_211_analytic_counterexample

private theorem oneCurvature {f : ℝ → ℝ} {S : Set ℝ} (hS : Convex ℝ S)
    (ha : AnalyticOnNhd ℝ f S) (hn : ∀ t ∈ interior S, deriv (deriv f) t ≠ 0) :
    StrictConvexOn ℝ S f ∨ StrictConcaveOn ℝ S f := by
  have hd (t) (ht : t ∈ interior S) :
      HasDerivWithinAt (deriv f) (deriv (deriv f) t) (interior S) t :=
    (ha t (interior_subset ht)).deriv.differentiableAt.hasDerivAt.hasDerivWithinAt
  have hc : ContinuousOn f S := fun t ht => (ha t ht).continuousAt.continuousWithinAt
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne hS.interior hd hn with h | h
  · exact .inr (strictConcaveOn_of_deriv2_neg hS hc h)
  · exact .inl (strictConvexOn_of_deriv2_pos hS hc h)

theorem note_211_analytic_corrected {f : ℝ → ℝ} {a b x : ℝ}
    (ha : AnalyticOnNhd ℝ f (Ioo a b)) (hx : x ∈ Ioo a b)
    (hn : ¬ ∀ᶠ t in 𝓝 x, deriv (deriv f) t = 0) :
    (InflectionA f a b x ↔ InflectionB f a b x) ∧
      (InflectionB f a b x ↔ InflectionC f a b x) := by
  have hd : DifferentiableOn ℝ f (Ioo a b) :=
    fun t ht => (ha t ht).differentiableAt.differentiableWithinAt
  have ca : InflectionC f a b x → InflectionA f a b x := by
    rintro ⟨l, hl, r, hr, h⟩
    have hne := ((ha x hx).deriv.deriv.eventually_eq_zero_or_eventually_ne_zero).resolve_left hn
    obtain ⟨p, q, hpq, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (inter_mem (Ioo_mem_nhds hl.2 hr.1) (eventually_nhdsWithin_iff.mp hne))
    have hlr : Ioo p q ⊆ Ioo l r := fun _ ht => (hs ht).1
    have hpqr := (Ioo_subset_Ioo_iff (hpq.1.trans hpq.2)).mp hlr
    have hp : p ∈ Ico a x := ⟨hl.1.trans hpqr.1, hpq.1⟩
    have hq : q ∈ Ioc x b := ⟨hpq.2, hpqr.2.trans hr.2⟩
    have hl' : Ioo p x ⊆ Ioo l x := Ioo_subset_Ioo_left hpqr.1
    have hr' : Ioo x q ⊆ Ioo x r := Ioo_subset_Ioo_right hpqr.2
    have hL : Ioc p x ⊆ Ioo a b := fun _ ht =>
      ⟨hp.1.trans_lt ht.1, ht.2.trans_lt hx.2⟩
    have hR : Ico x q ⊆ Ioo a b := fun _ ht =>
      ⟨hx.1.trans_le ht.1, ht.2.trans_le hq.2⟩
    have hleft := oneCurvature (convex_Ioc p x) (ha.mono hL) (by
      rw [interior_Ioc]
      intro t ht
      exact (hs ⟨ht.1, ht.2.trans hpq.2⟩).2 ht.2.ne)
    have hright := oneCurvature (convex_Ico x q) (ha.mono hR) (by
      rw [interior_Ico]
      intro t ht
      exact (hs ⟨hpq.1.trans ht.1, ht.2⟩).2 ht.1.ne')
    obtain ⟨u, hu⟩ := nonempty_Ioo.mpr hpq.1
    obtain ⟨v, hv⟩ := nonempty_Ioo.mpr hpq.2
    have dx := (ha x hx).differentiableAt
    have hux : u ∈ Ioc p x := ⟨hu.1, hu.2.le⟩
    have hxv : v ∈ Ico x q := ⟨hv.1.le, hv.2⟩
    have hxL : x ∈ Ioc p x := ⟨hpq.1, le_rfl⟩
    have hxR : x ∈ Ico x q := ⟨le_rfl, hpq.2⟩
    apply (exercise_7_10_14_e hd).mpr
    refine ⟨p, hp, q, hq, ?_⟩
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · left
      constructor
      · refine hleft.resolve_right fun hn' => ?_
        have h' := hn'.deriv_lt_slope hux hxL hu.2 dx
        rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hu.2)] at h'
        linarith [h₁ u (hl' hu)]
      · refine hright.resolve_left fun hn' => ?_
        have h' := hn'.deriv_lt_slope hxR hxv hv.1 dx
        rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hv.1)] at h'
        linarith [h₂ v (hr' hv)]
    · right
      constructor
      · refine hleft.resolve_left fun hn' => ?_
        have h' := hn'.slope_lt_deriv hux hxL hu.2 dx
        rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hu.2)] at h'
        linarith [h₁ u (hl' hu)]
      · refine hright.resolve_right fun hn' => ?_
        have h' := hn'.slope_lt_deriv hxR hxv hv.1 dx
        rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hv.1)] at h'
        linarith [h₂ v (hr' hv)]
  exact ⟨⟨exercise_7_10_14_a hd, fun h => ca (exercise_7_10_14_b hd h)⟩,
    ⟨exercise_7_10_14_b hd, fun h => exercise_7_10_14_a hd (ca h)⟩⟩

abbrev AnalyticInflectionTestsAgreeAwayFromAffineGerms := @note_211_analytic_corrected

theorem note_211_nowhere_curved :
    ∃ F : ℝ → ℝ, Differentiable ℝ F ∧ ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ¬ ConvexOn ℝ (Ioo a b) F ∧ ¬ ConcaveOn ℝ (Ioo a b) F := by
  obtain ⟨g, hc, hn⟩ := note_168
  let G := IccExtend (zero_le_one : (0 : ℝ) ≤ 1) (fun t => g t)
  have hG : Continuous G := continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_restrict.mp hc)
  have he : EqOn g G (Icc 0 1) := by
    intro t ht
    exact (IccExtend_of_mem zero_le_one (fun y => g y) ht).symm
  let F := fun t : ℝ => ∫ u in (0 : ℝ)..t, G u
  have hD (t : ℝ) : HasDerivAt F (G t) t := (hG.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hd : Differentiable ℝ F := fun t => (hD t).differentiableAt
  have de : deriv F = G := funext fun t => (hD t).deriv
  refine ⟨F, hd, fun a b ha hab hb => ?_⟩
  have hne := isOpen_Ioo.measure_ne_zero (volume : Measure ℝ) (nonempty_Ioo.mpr hab)
  have impossible (t) (ht : t ∈ Ioo a b) (h : DifferentiableAt ℝ G t) : False := by
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩
    exact hn t ht' (h.differentiableWithinAt.congr (fun _ hy => he hy) (he ht'))
  constructor
  · intro hf
    have hm := hf.monotoneOn_deriv (fun t _ => hd t)
    rw [de] at hm
    obtain ⟨t, ht, ht'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hne
      (hm.ae_differentiableWithinAt measurableSet_Ioo)
    exact impossible t ht (ht'.differentiableAt (isOpen_Ioo.mem_nhds ht))
  · intro hf
    have hm := hf.antitoneOn_deriv (fun t _ => hd t)
    rw [de] at hm
    obtain ⟨t, ht, ht'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hne
      (hm.neg.ae_differentiableWithinAt measurableSet_Ioo)
    apply impossible t ht
    simpa using (ht'.differentiableAt (isOpen_Ioo.mem_nhds ht)).neg

abbrev DifferentiableWithNeitherCurvatureOnAnySubinterval := note_211_nowhere_curved

end Bruckner.ElementaryRealAnalysis.Chapter07
