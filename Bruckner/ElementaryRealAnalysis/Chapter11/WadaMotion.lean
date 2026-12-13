import Bruckner.ElementaryRealAnalysis.Chapter11.Coordinates
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Topology.Connected.Clopen

/-! §11.10, PDF p. 705. Ambient motions for the lakes construction. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter11.Wada

open Set Metric
open scoped NNReal

private theorem moveInBall {D : Set (Rn 2)} {a b : Rn 2} {r : ℝ} (hr : 0 < r)
    (hD : ball a r ⊆ D) (hb : b ∈ ball a r) :
    ∃ e : Rn 2 ≃ₜ Rn 2, e a = b ∧ ∀ z ∉ D, e z = z := by
  let v := r⁻¹ • (b - a)
  let w (z : Rn 2) := max (r - dist z a) 0
  let f (z : Rn 2) := w z • v + z
  have hw (s t : Rn 2) : |w s - w t| ≤ ‖s - t‖ := by
    refine (abs_max_sub_max_le_abs (r - dist s a) (r - dist t a) 0).trans ?_
    rw [sub_sub_sub_cancel_left, abs_sub_comm, ← dist_eq_norm]
    exact abs_dist_sub_le s t a
  have hf : ApproximatesLinearOn f
      (ContinuousLinearEquiv.refl ℝ (Rn 2) : Rn 2 →L[ℝ] Rn 2) univ ‖v‖₊ := by
    intro s _ t _
    change ‖w s • v + s - (w t • v + t) - (s - t)‖ ≤ ‖v‖ * ‖s - t‖
    rw [add_sub_add_comm, add_sub_cancel_right, ← sub_smul, norm_smul, Real.norm_eq_abs,
      mul_comm]
    exact mul_le_mul_of_nonneg_left (hw s t) (norm_nonneg v)
  have hsmall : ‖v‖₊ < ‖ContinuousLinearMap.id ℝ (Rn 2)‖₊⁻¹ := by
    rw [ContinuousLinearMap.nnnorm_id, inv_one]
    change ‖r⁻¹ • (b - a)‖ < (1 : ℝ)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr,
      mul_one, ← dist_eq_norm]
    exact mem_ball.mp hb
  refine ⟨hf.toHomeomorph f (Or.inr hsmall), ?_, ?_⟩
  · change w a • v + a = b
    simp only [w, dist_self, sub_zero, max_eq_left hr.le, v, smul_inv_smul₀ hr.ne',
      sub_add_cancel]
  · intro z hz
    have hle : r ≤ dist z a := le_of_not_gt fun h => hz (hD (mem_ball.mpr h))
    change w z • v + z = z
    rw [show w z = 0 from max_eq_right (sub_nonpos.mpr hle), zero_smul, zero_add]

theorem move {D : Set (Rn 2)} (ho : IsOpen D) (hc : IsPreconnected D)
    {x y : Rn 2} (hx : x ∈ D) (hy : y ∈ D) :
    ∃ e : Rn 2 ≃ₜ Rn 2, e x = y ∧ ∀ z ∉ D, e z = z := by
  refine hc.induction₂ (fun a b => ∃ e : Rn 2 ≃ₜ Rn 2, e a = b ∧ ∀ z ∉ D, e z = z)
    ?_ ?_ ?_ hx hy
  · intro a ha
    obtain ⟨r, hr, hD⟩ := Metric.isOpen_iff.mp ho a ha
    refine Metric.nhdsWithin_basis_ball.eventually_iff.mpr ⟨r, hr, ?_⟩
    intro b hb
    exact moveInBall hr hD hb.1
  · rintro a b c _ _ _ ⟨e, hea, he⟩ ⟨f, hfb, hf⟩
    refine ⟨e.trans f, ?_, ?_⟩
    · rw [Homeomorph.trans_apply, hea, hfb]
    · intro z hz
      rw [Homeomorph.trans_apply, he z hz, hf z hz]
  · rintro a b _ _ ⟨e, hea, he⟩
    exact ⟨e.symm, e.symm_apply_eq.mpr hea.symm,
      fun z hz => e.symm_apply_eq.mpr (he z hz).symm⟩

end Bruckner.ElementaryRealAnalysis.Chapter11.Wada
