import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.PowerThreshold

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
open Filter Topology Set
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
variable {a b x y m : ℝ} {f g F G : ℝ → ℝ}

open Real
variable {c p : ℝ}

noncomputable def exercise_5_13_even (a c t : ℝ) : ℝ :=
  if t = 0 then 0 else |t| ^ a * sin (|t| ^ (-c))
noncomputable abbrev EvenOscillatoryPower := @exercise_5_13_even

theorem exercise_5_13_first (a c : ℝ) (hx : x ≠ 0) {s : ℝ}
    (hs : HasDerivAt (|·|) s x) :
    HasDerivAt (exercise_5_13_even a c)
      (s * |x| ^ (a-1) * (a*sin (|x| ^ (-c)) - c*|x| ^ (-c)*cos (|x| ^ (-c)))) x := by
  have D (u : ℝ) := hs.rpow_const (p := u) (Or.inl (abs_ne_zero.mpr hx))
  apply HasDerivAt.congr_of_eventuallyEq (f := fun t => |t| ^ a * sin (|t| ^ (-c))) _ _
  · convert! (D a).mul (D (-c)).sin using 1
    simp only [Pi.sub_apply,Pi.mul_apply,Real.rpow_sub_one (abs_ne_zero.mpr hx)]
    ring
  filter_upwards [eventually_ne_nhds hx] with t ht
  simp [exercise_5_13_even,ht]
noncomputable abbrev OscillatoryPowerDerivative := @exercise_5_13_first

theorem exercise_5_13_second (a c : ℝ) (hx : x ≠ 0) :
    HasDerivAt (deriv (exercise_5_13_even a c))
      (|x| ^ (a-1-1) * ((a*(a-1)-c^2*(|x| ^ (-c))^2)*sin (|x| ^ (-c)) +
        c*(1+c-2*a)*|x| ^ (-c)*cos (|x| ^ (-c)))) x := by
  obtain ⟨s,hss,h⟩ : ∃ s : ℝ, s*s = 1 ∧ ∀ᶠ t in 𝓝 x, HasDerivAt (|·|) s t := by
    rcases hx.lt_or_gt with h|h
    · exact ⟨-1,by norm_num,(gt_mem_nhds h : ∀ᶠ t in 𝓝 x, t < 0).mono fun _ ht => hasDerivAt_abs_neg ht⟩
    exact ⟨1,by norm_num,(lt_mem_nhds h : ∀ᶠ t in 𝓝 x, 0 < t).mono fun _ ht => hasDerivAt_abs_pos ht⟩
  have D (u : ℝ) := h.self_of_nhds.rpow_const (p := u) (Or.inl (abs_ne_zero.mpr hx))
  have T := D (-c)
  have E := ((D (a-1)).const_mul s).mul ((T.sin.const_mul a).sub ((T.const_mul c).mul T.cos))
  apply HasDerivAt.congr_of_eventuallyEq (f := fun t => s * |t| ^ (a-1) *
    (a*sin (|t| ^ (-c)) - c*|t| ^ (-c)*cos (|t| ^ (-c)))) _ _
  · convert! E using 1
    simp only [Pi.sub_apply,Pi.mul_apply,Real.rpow_sub_one (abs_ne_zero.mpr hx)]
    linear_combination -( |x| ^ a / |x| / |x| *
      ((a*(a-1)-c^2*(|x| ^ (-c))^2)*sin (|x| ^ (-c)) +
        c*(1+c-2*a)*|x| ^ (-c)*cos (|x| ^ (-c)))) * hss
  filter_upwards [eventually_ne_nhds hx,h] with t ht hs
  exact (exercise_5_13_first a c ht hs).deriv
noncomputable abbrev OscillatoryPowerSecondDerivative := @exercise_5_13_second


theorem helper_wave {A B : ℝ → ℝ} (hc : 0 < c)
    (ha : Continuous A) (hb : Continuous B)
    (hn : A 0 ≠ 0 ∨ B 0 ≠ 0)
    (hs : ∀ t : ℝ, t ≠ 0 → |f t| = |f (|t|)|)
    (he : ∀ t : ℝ, 0 < t → t ^ (-p) * f t =
      A t * sin (t ^ (-c)) + B t * cos (t ^ (-c))) :
    ((∃ M, ∀ t ∈ Icc (-1:ℝ) 1, |f t| ≤ M) ↔ 0 ≤ p) ∧
    (ContinuousAt f 0 ↔ 0 < p ∧ f 0 = 0) ∧
    (f 0 = 0 → (DifferentiableAt ℝ f 0 ↔ 1 < p) ∧ (1 < p → HasDerivAt f 0 0)) := by
  apply helper_classify hc ha.continuousAt hb.continuousAt hn he
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (ha.abs.add hb.abs).continuousOn
  refine ⟨M,fun t ht hu => ?_⟩
  have h := abs_pos.mpr ht
  have H := hM |t| ⟨h.le,hu⟩
  simp only [Pi.add_apply,Real.norm_eq_abs] at H
  rw [hs t ht,← div_le_iff₀ (Real.rpow_pos_of_pos h p),div_eq_inv_mul,
    ← Real.rpow_neg h.le,← abs_of_pos (Real.rpow_pos_of_pos h (-p)),← abs_mul,he _ h]
  exact (abs_add_le _ _).trans ((add_le_add
    (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
    (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))).trans
      ((le_abs_self _).trans H))
noncomputable abbrev ClassificationByContinuousWaveCoefficients := @helper_wave

theorem exercise_5_13_ab (a : ℝ) (hc : 0 < c) :
    (ContinuousAt (exercise_5_13_even a c) 0 ↔ 0 < a) ∧
    (DifferentiableAt ℝ (exercise_5_13_even a c) 0 ↔ 1 < a) ∧
    (1 < a → HasDerivAt (exercise_5_13_even a c) 0 0) := by
  have hz : exercise_5_13_even a c 0 = 0 := by simp [exercise_5_13_even]
  have H := helper_wave (p := a) (f := exercise_5_13_even a c)
    (A := fun _ => 1) (B := fun _ => 0) hc continuous_const continuous_const
    (Or.inl one_ne_zero) (by intro t ht; simp [exercise_5_13_even,ht,abs_ne_zero.mpr ht]) (by
      intro t ht
      simp [exercise_5_13_even,ht.ne',abs_of_pos ht,Real.rpow_neg ht.le,
        inv_mul_cancel_left₀ (Real.rpow_pos_of_pos ht a).ne'])
  exact ⟨by simpa [hz] using H.2.1,H.2.2 hz⟩
noncomputable abbrev OscillatoryContinuityAndDifferentiability := @exercise_5_13_ab

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
