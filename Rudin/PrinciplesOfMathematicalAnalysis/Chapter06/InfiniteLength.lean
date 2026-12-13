import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.Circles
import Mathlib.Analysis.PSeries

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

open Real

def helper_node (n : ℕ) := 1/(((n:ℝ)+1)*(2*π))
noncomputable abbrev OscillationZero := @helper_node

theorem helper_peak (n : ℕ) :
    ∃ t ∈ Ioo (OscillationZero (n+1)) (OscillationZero n),
      1/((n:ℝ)+1) ≤ π * ‖(CirclePoint ∘ OscillatingAngle) (OscillationZero n) -
        (CirclePoint ∘ OscillatingAngle) t‖ := by
  let d := ((n:ℝ)+1)*(2*π)
  let t := 1/(π/2+d)
  have p : 0 < d := by unfold d; positivity
  have q : 0 < π/2+d := by positivity
  have k : 2*π ≤ d := by unfold d; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) pi_pos.le]
  refine ⟨t,⟨?_,one_div_lt_one_div_of_lt p (by linarith [pi_pos] : d < π/2+d)⟩,?_⟩
  · unfold OscillationZero helper_node
    rw [Nat.cast_succ]
    apply one_div_lt_one_div_of_lt q
    unfold d; linarith [pi_pos]
  have E : OscillatingAngle (OscillationZero n) = 0 := by
    unfold OscillatingAngle exercise_6_18_phase OscillationZero helper_node
    rw [one_div_one_div,← Nat.cast_succ,show sin (↑(n+1)*(2*π)) = 0 by simpa using sin_add_nat_mul_two_pi 0 (n+1)]; ring
  have F : OscillatingAngle t = 2*π*t := by
    unfold OscillatingAngle exercise_6_18_phase
    rw [show 1/t = π/2+d by unfold t; rw [one_div_one_div]]
    unfold d; rw [← Nat.cast_succ,sin_add_nat_mul_two_pi,sin_pi_div_two,mul_one]
  have B : 2*π*t ≤ 1 := by unfold t; field_simp; linarith [pi_pos]
  have S := mul_le_sin (by unfold t; positivity : 0 ≤ 2*π*t) (by linarith [pi_gt_three])
  rw [Function.comp_apply,Function.comp_apply,E,F,norm_sub_rev]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) pi_pos.le)
  unfold CirclePoint helper_circle
  rw [Complex.sub_im,Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_im,sin_zero,sub_zero]
  apply le_trans _ (mul_le_mul_of_nonneg_left (S.trans (le_abs_self _)) pi_pos.le)
  unfold t
  field_simp
  unfold d
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) pi_pos.le,pi_pos]
noncomputable abbrev HarmonicLowerBoundForPeakChord := @helper_peak

theorem helper_chord_lower (γ : ℝ → ℂ) (a b : ℝ) (P : List ℝ) :
    ‖γ b-γ a‖ ≤ PolygonalLength γ a b P := by
  apply definition_6_26_refine (P := []) γ
  intro t ht
  rcases ht with e|e|⟨h,_⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  simp at h
noncomputable abbrev ChordBelowPolygonalLength := @helper_chord_lower

theorem exercise_6_18 :
    ParametrizedCurve (CirclePoint ∘ OscillatingAngle) 0 (2*π) ∧
    ¬Rectifiable (CirclePoint ∘ OscillatingAngle) 0 (2*π) := by
  let γ := CirclePoint ∘ OscillatingAngle
  have H (n : ℕ) : 0 < OscillationZero n ∧ OscillationZero n < 2*π := by
    unfold OscillationZero helper_node
    refine ⟨by positivity,lt_trans (b := (1:ℝ)) ?_ (by linarith [pi_gt_three])⟩
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) pi_pos.le,pi_gt_three]
  have L (n : ℕ) : ∃ P, (∑ i ∈ Finset.range n, (1/((i:ℝ)+1))) ≤
      π*PolygonalLength γ (OscillationZero n) (2*π) P := by
    induction n with
    | zero => exact ⟨[],by rw [Finset.range_zero,Finset.sum_empty]; exact mul_nonneg pi_pos.le (norm_nonneg _)⟩
    | succ n ih =>
      obtain ⟨P,R⟩ := ih
      obtain ⟨t,⟨i,j⟩,K⟩ := helper_peak n
      refine ⟨OscillationZero n::t::P,?_⟩
      rw [Finset.sum_range_succ,add_comm]
      unfold PolygonalLength definition_6_26_polygon
      rw [helper_cons,if_pos ⟨i.trans j,(H n).2⟩,helper_cons,if_pos ⟨i,j⟩,
        helper_cons,if_neg (fun h => j.not_ge h.1.le),mul_add]
      apply add_le_add _ R
      apply K.trans
      apply mul_le_mul_of_nonneg_left _ pi_pos.le
      exact (helper_chord_lower γ t (OscillationZero n) P).trans
        (le_add_of_nonneg_left ((norm_nonneg _).trans (helper_chord_lower γ _ _ P)))
  refine ⟨⟨two_pi_pos.le,Continuous.continuousOn (Continuous.comp
    (show Continuous CirclePoint by unfold CirclePoint helper_circle; fun_prop) helper_angle_continuous)⟩,?_⟩
  rintro ⟨_,M,B⟩
  obtain ⟨n,hn⟩ := (tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_gt_atTop (π*M))).exists
  obtain ⟨P,U⟩ := L n
  apply hn.not_ge
  apply U.trans
  apply mul_le_mul_of_nonneg_left _ pi_pos.le
  apply le_trans _ (B (mem_range_self (f := PolygonalLength γ 0 (2*π)) (OscillationZero n::P)))
  unfold PolygonalLength definition_6_26_polygon
  rw [helper_cons,if_pos (H n)]
  exact le_add_of_nonneg_left ((norm_nonneg _).trans (helper_chord_lower γ _ _ P))
noncomputable abbrev ContinuousCurveWithUnboundedPolygonalLength := @exercise_6_18

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
