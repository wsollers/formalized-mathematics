import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.PowerDerivatives

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
open Filter Topology Set
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
variable {a b x y m : ℝ} {f g F G : ℝ → ℝ}

open Real
variable {c p : ℝ}

theorem exercise_5_13_cde (a : ℝ) (hc : 0 < c) :
    let f := exercise_5_13_even a c
    ((∃ M, ∀ t ∈ Icc (-1:ℝ) 1, |deriv f t| ≤ M) ↔ 1+c ≤ a) ∧
    (ContinuousAt (deriv f) 0 ↔ 1+c < a) ∧
    (DifferentiableAt ℝ f 0 ∧ DifferentiableAt ℝ (deriv f) 0 ↔ 2+c < a) ∧
    (2+c < a → HasDerivAt (deriv f) 0 0) := by
  intro f
  have D := exercise_5_13_ab a hc
  have Z : deriv f 0 = 0 := by
    by_cases h : 1 < a
    · exact (D.2.2 h).deriv
    exact deriv_zero_of_not_differentiableAt (mt D.2.1.mp h)
  have H := helper_wave (p := a-1-c) (f := deriv f)
    (A := fun t => a * t ^ c) (B := fun _ => -c) hc
    (continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr hc.le)))
    continuous_const (Or.inr (neg_ne_zero.mpr hc.ne')) (by
      intro t ht
      unfold f
      rw [(exercise_5_13_first a c (abs_pos.mpr ht).ne' (hasDerivAt_abs_pos (abs_pos.mpr ht))).deriv]
      rcases ht.lt_or_gt with h|h
      · rw [(exercise_5_13_first a c ht (hasDerivAt_abs_neg h)).deriv]
        simp
      rw [(exercise_5_13_first a c ht (hasDerivAt_abs_pos h)).deriv]
      simp) (by
      intro t ht
      unfold f
      rw [(exercise_5_13_first a c ht.ne' (hasDerivAt_abs_pos ht)).deriv,abs_of_pos ht,
        neg_sub,sub_eq_add_neg c,Real.rpow_add ht,Real.rpow_neg ht.le,Real.rpow_neg ht.le]
      have ha := Real.rpow_pos_of_pos ht (a-1)
      have hb := Real.rpow_pos_of_pos ht c
      field_simp
      ring)
  rw [H.1,H.2.1,(H.2.2 Z).1,D.2.1]
  exact ⟨by constructor <;> intro <;> linarith,by simp [Z]; constructor <;> intro <;> linarith,
    by constructor <;> intros <;> first | constructor <;> linarith | linarith,
    fun h => (H.2.2 Z).2 (by linarith)⟩
noncomputable abbrev FirstDerivativeAndSecondDerivativeThresholds := @exercise_5_13_cde

theorem exercise_5_13_fg (a : ℝ) (hc : 0 < c) :
    let f := exercise_5_13_even a c
    ((∃ M, ∀ t ∈ Icc (-1:ℝ) 1, |deriv (deriv f) t| ≤ M) ↔ 2+2*c ≤ a) ∧
    (ContinuousAt (deriv (deriv f)) 0 ↔ 2+2*c < a) := by
  intro f
  have C : Continuous (fun t : ℝ => t ^ c) :=
    continuous_id.rpow_const (fun _ => Or.inr hc.le)
  have H := helper_wave (p := a-1-1-(c+c)) (f := deriv (deriv f))
    (A := fun t => a*(a-1)*(t ^ c)^2-c^2) (B := fun t => c*(1+c-2*a)*t ^ c) hc
    ((continuous_const.mul (C.pow 2)).sub continuous_const)
    (continuous_const.mul C) (Or.inl (by simp [Real.zero_rpow hc.ne',hc.ne'])) (by
      intro t ht
      unfold f
      rw [(exercise_5_13_second a c ht).deriv,(exercise_5_13_second a c (abs_pos.mpr ht).ne').deriv]
      simp) (by
      intro t ht
      unfold f
      rw [(exercise_5_13_second a c ht.ne').deriv,abs_of_pos ht,neg_sub,sub_eq_add_neg (c+c),
        Real.rpow_add ht,Real.rpow_add ht,Real.rpow_neg ht.le,Real.rpow_neg ht.le]
      have ha := Real.rpow_pos_of_pos ht (a-1-1)
      have hb := Real.rpow_pos_of_pos ht c
      field_simp)
  rw [H.1,H.2.1]
  refine ⟨by constructor <;> intro <;> linarith,fun h => by linarith,fun h => ⟨by linarith,?_⟩⟩
  exact ((exercise_5_13_cde a hc).2.2.2 (by linarith)).deriv
noncomputable abbrev SecondDerivativeBoundAndContinuity := @exercise_5_13_fg

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
