import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.ExercisesSecond
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
open Filter Topology Set
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
variable {a b x y m : ℝ} {f g F G : ℝ → ℝ}

open Real
variable {c p : ℝ}

theorem helper_phase (hc : 0 < c) (t : ℝ) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝[>] 0) ∧
      ∀ᶠ n in atTop, sin (u n ^ (-c)) = sin t ∧ cos (u n ^ (-c)) = cos t := by
  let v := fun n : ℕ => t + n * (2*π)
  have hv : Tendsto v atTop atTop :=
    tendsto_atTop_add_const_left _ t (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  refine ⟨fun n => v n ^ (-(1/c)), tendsto_nhdsWithin_iff.mpr
    ⟨(tendsto_rpow_neg_atTop (by positivity : 0 < 1/c)).comp hv, ?_⟩, ?_⟩
  · filter_upwards [hv.eventually (eventually_gt_atTop 0)] with n hn
    exact Real.rpow_pos_of_pos hn _
  filter_upwards [hv.eventually (eventually_gt_atTop 0)] with n hn
  rw [← Real.rpow_mul hn.le, show -(1/c)*(-c) = 1 by field_simp,Real.rpow_one]
  exact ⟨Real.sin_add_nat_mul_two_pi t n,Real.cos_add_nat_mul_two_pi t n⟩
noncomputable abbrev RepeatedOscillationPhase := @helper_phase

theorem helper_power_zero (hp : 0 < p) :
    Tendsto (fun t : ℝ => |t| ^ p) (𝓝[≠] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa [Real.zero_rpow hp.ne'] using ht.abs.rpow_const (p := p) (Or.inr hp.le)
noncomputable abbrev AbsolutePositivePowerLimit := @helper_power_zero

noncomputable def helper_envelope (f : ℝ → ℝ) (p : ℝ) : Prop :=
  ∃ M : ℝ, ∀ t : ℝ, t ≠ 0 → |t| ≤ 1 → |f t| ≤ M * |t| ^ p
noncomputable abbrev PuncturedPowerBound := @helper_envelope

theorem helper_decay (h : helper_envelope f p) (hp : 0 < p) :
    Tendsto f (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨M,H⟩ := h
  have L := (helper_power_zero hp).const_mul M
  rw [mul_zero] at L
  apply squeeze_zero_norm' _ L
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0:ℝ) zero_lt_one)] with t ht hb
  exact H t ht (by simpa [Metric.mem_ball,Real.dist_eq] using (Metric.mem_ball.mp hb).le)
noncomputable abbrev DecayUnderPowerBound := @helper_decay

theorem helper_obstruction {u : ℕ → ℝ} {r : ℝ}
    (hu : Tendsto u atTop (𝓝[>] 0)) (hr : r ≠ 0)
    (h : Tendsto (fun n => u n ^ (-p) * f (u n)) atTop (𝓝 r))
    (B : ∃ M : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), |f t| ≤ M) : 0 ≤ p := by
  by_contra! hp
  obtain ⟨M,H⟩ := B
  have hn := (helper_power_zero (neg_pos.mpr hp)).comp
    (hu.mono_right (nhdsGT_le_nhdsNE 0))
  have L := hn.mul_const M
  rw [zero_mul] at L
  apply hr
  refine tendsto_nhds_unique h (squeeze_zero_norm' ?_ L)
  filter_upwards [hu.eventually H,hu.eventually self_mem_nhdsWithin] with n hb hn'
  have hn0 : 0 < u n := hn'
  simp only [Function.comp_apply,Real.norm_eq_abs,abs_mul,abs_of_pos hn0,
    abs_of_pos (Real.rpow_pos_of_pos hn0 (-p))]
  exact mul_le_mul_of_nonneg_left hb (by positivity)
noncomputable abbrev GrowingPhasePrecludesBoundedness := @helper_obstruction


theorem helper_threshold {A B : ℝ → ℝ} (hc : 0 < c)
    (ha : ContinuousAt A 0) (hb : ContinuousAt B 0)
    (hn : A 0 ≠ 0 ∨ B 0 ≠ 0)
    (he : ∀ t : ℝ, 0 < t → t ^ (-p) * f t =
      A t * sin (t ^ (-c)) + B t * cos (t ^ (-c))) :
    ((∃ M : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), |f t| ≤ M) → 0 ≤ p) ∧
    ((∃ l, Tendsto f (𝓝[≠] 0) (𝓝 l)) → 0 < p) := by
  have phase (t : ℝ) : ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝[>] 0) ∧
      Tendsto (fun n => u n ^ (-p) * f (u n)) atTop (𝓝 (A 0 * sin t + B 0 * cos t)) := by
    obtain ⟨u,hu,hs⟩ := helper_phase hc t
    have h0 := hu.mono_right nhdsWithin_le_nhds
    refine ⟨u,hu,(((ha.tendsto.comp h0).mul_const (sin t)).add
      ((hb.tendsto.comp h0).mul_const (cos t))).congr' ?_⟩
    filter_upwards [hs,hu.eventually self_mem_nhdsWithin] with n h1 h2
    rw [he _ h2,h1.1,h1.2]; rfl
  obtain ⟨t,ht⟩ : ∃ t, A 0 * sin t + B 0 * cos t ≠ 0 := by
    rcases hn with h|h
    · exact ⟨π/2, by simpa⟩
    exact ⟨0, by simpa⟩
  obtain ⟨u,hu,H⟩ := phase t
  have bound := helper_obstruction hu ht H
  refine ⟨bound,?_⟩
  rintro ⟨l,hl⟩
  have h' := hl.mono_left (nhdsGT_le_nhdsNE 0)
  have ge := bound ⟨|l|+1,h'.abs.eventually (ge_mem_nhds (by linarith))⟩
  rcases ge.eq_or_lt with e|e
  · subst p
    obtain ⟨v,hv,K⟩ := phase (t+π)
    simp only [neg_zero,Real.rpow_zero,one_mul,sin_add_pi,cos_add_pi] at H K
    have e1 := tendsto_nhds_unique H (h'.comp hu)
    have e2 := tendsto_nhds_unique K (h'.comp hv)
    exact (ht (by linarith)).elim
  exact e
noncomputable abbrev SharpOscillationThreshold := @helper_threshold


theorem helper_classify {A B : ℝ → ℝ} (hc : 0 < c)
    (ha : ContinuousAt A 0) (hb : ContinuousAt B 0)
    (hn : A 0 ≠ 0 ∨ B 0 ≠ 0)
    (he : ∀ t : ℝ, 0 < t → t ^ (-p) * f t =
      A t * sin (t ^ (-c)) + B t * cos (t ^ (-c)))
    (h : helper_envelope f p) :
    ((∃ M, ∀ t ∈ Icc (-1:ℝ) 1, |f t| ≤ M) ↔ 0 ≤ p) ∧
    (ContinuousAt f 0 ↔ 0 < p ∧ f 0 = 0) ∧
    (f 0 = 0 → (DifferentiableAt ℝ f 0 ↔ 1 < p) ∧ (1 < p → HasDerivAt f 0 0)) := by
  have K := helper_threshold hc ha hb hn he
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · rintro ⟨M,H⟩
    exact K.1 ⟨M,(eventually_mem_nhdsWithin.and
      (eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds zero_lt_one))).mono
      fun t ht => H t ⟨by have : 0 < t := ht.1; linarith,ht.2⟩⟩
  · intro hp
    obtain ⟨M,H⟩ := h
    refine ⟨max |M| |f 0|,fun t ht => ?_⟩
    by_cases e : t = 0
    · subst t; exact le_max_right _ _
    have ht' := abs_le.mpr ht
    exact (H t e ht').trans ((mul_le_mul (le_abs_self M)
      (Real.rpow_le_one (abs_nonneg _) ht' hp) (by positivity) (abs_nonneg _)).trans
        (by rw [mul_one]; exact le_max_left _ _))
  · intro hf
    have l := hf.continuousWithinAt (s := {(0:ℝ)}ᶜ) |>.tendsto
    have hp := K.2 ⟨_,l⟩
    exact ⟨hp,tendsto_nhds_unique l (helper_decay h hp)⟩
  · rintro ⟨hp,h0⟩
    rw [continuousAt_iff_punctured_nhds]
    rw [h0]
    exact helper_decay h hp
  intro h0
  let g := fun t : ℝ => t⁻¹ * f t
  have HD (l : ℝ) : HasDerivAt f l 0 ↔ Tendsto g (𝓝[≠] 0) (𝓝 l) := by
    simp [hasDerivAt_iff_tendsto_slope_zero,g,h0]
  have D (hp : 1 < p) : HasDerivAt f 0 0 := by
    obtain ⟨M,H⟩ := h
    apply (HD 0).mpr
    apply helper_decay _ (sub_pos.mpr hp)
    refine ⟨M,fun t ht hu => ?_⟩
    simp only [g,abs_mul,abs_inv,Real.rpow_sub_one (abs_ne_zero.mpr ht)]
    exact (mul_le_mul_of_nonneg_left (H t ht hu) (by positivity : 0 ≤ |t|⁻¹)).trans_eq (by ring)
  refine ⟨⟨fun H => ?_,fun hp => (D hp).differentiableAt⟩,D⟩
  apply sub_pos.mp
  refine (helper_threshold (p := p-1) (f := g) hc ha hb hn ?_).2
    ⟨_,(HD _).mp H.hasDerivAt⟩
  intro t ht
  rw [← he _ ht,neg_sub,sub_eq_add_neg,Real.rpow_add ht,Real.rpow_one]
  unfold g
  field_simp
noncomputable abbrev PowerBoundAndDerivativeClassification := @helper_classify

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
