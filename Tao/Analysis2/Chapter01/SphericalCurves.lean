import Tao.Analysis2.Chapter01.Metrics
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Topology.EMetricSpace.VariationOnFromTo

/-! Example 1.1.12 (PDF 19). A lower bound for lengths of arbitrary spherical
curves, obtained by successively crossing levels of the angle from the start. -/

namespace Tao.Analysis2.Chapter01

noncomputable section

open InnerProductGeometry Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal

abbrev AmbientSpace := EuclideanSpace ℝ (Fin 3)
abbrev UnitSphere := {x : AmbientSpace // ‖x‖ = 1}

def arcDistance (x y : UnitSphere) := angle x.val y.val

theorem unitVectorNeZero {x : AmbientSpace} (h : ‖x‖ = 1) : x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)

lemma chordLength {x y : AmbientSpace} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    dist x y = 2 * sin (angle x y / 2) := by
  have hpos := sin_nonneg_of_nonneg_of_le_pi (div_nonneg (angle_nonneg x y) (by norm_num : (0 : ℝ) ≤ 2))
    (show angle x y / 2 ≤ π by linarith [angle_le_pi x y, pi_pos])
  have hsq : dist x y ^ 2 = (2 * sin (angle x y / 2)) ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, hx, hy, inner_eq_cos_angle_of_norm_eq_one hx hy,
      mul_pow, sin_sq_eq_half_sub, mul_div_cancel₀ _ (two_ne_zero (α := ℝ))]
    ring
  exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq

theorem p019_l27 : MetricLaws arcDistance := by
  refine ⟨fun _ _ => angle_nonneg .., fun x => angle_self (unitVectorNeZero x.property),
    fun x y hne => ?_, fun _ _ => angle_comm .., fun _ _ _ => angle_le_angle_add_angle ..⟩
  apply (angle_nonneg x.val y.val).lt_of_ne
  intro h
  apply hne
  apply Subtype.ext
  apply dist_eq_zero.mp
  rw [chordLength x.property y.property, ← h]
  simp

abbrev AngularMetric := p019_l27

/-- Split a curve at an intermediate angle. Each complete step of angle δ
contributes at least the length of its chord to the total variation. -/
lemma angularSteps {f : ℝ → AmbientSpace} {T δ : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (hu : ∀ t ∈ Icc 0 T, ‖f t‖ = 1)
    (hb : BoundedVariationOn f (Icc 0 T)) (hδ : 0 ≤ δ)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) (hkt : k * δ ≤ angle (f 0) (f t)) :
    (k : ℝ) * (2 * sin (δ / 2)) ≤ variationOnFromTo f (Icc 0 T) 0 t := by
  have h0 := left_mem_Icc.mpr hT
  have ha : ContinuousOn (fun r => angle (f 0) (f r)) (Icc 0 T) := by
    have hi : ContinuousOn (fun r => ⟪f 0, f r⟫) (Icc 0 T) := continuousOn_const.inner hf
    apply (Real.continuous_arccos.comp_continuousOn hi).congr
    intro r hr
    simp [angle, hu 0 h0, hu r hr]
  induction k generalizing t with
  | zero =>
    simpa using variationOnFromTo.nonneg_of_le f (Icc 0 T) ht.1
  | succ k ih =>
    push_cast at hkt ⊢
    obtain ⟨s, hs, hsangle⟩ := intermediate_value_Icc ht.1
      (ha.mono (Icc_subset_Icc_right ht.2))
      (show (k : ℝ) * δ ∈ Icc (angle (f 0) (f 0)) (angle (f 0) (f t)) from
        ⟨by rw [angle_self (unitVectorNeZero (hu 0 h0))]; positivity, by linarith⟩)
    have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hstep : δ ≤ angle (f s) (f t) := by
      change angle (f 0) (f s) = _ at hsangle
      linarith [angle_le_angle_add_angle (f 0) (f s) (f t)]
    have hc : 2 * sin (δ / 2) ≤ dist (f s) (f t) := by
      rw [chordLength (hu s hs') (hu t ht)]
      gcongr
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
        (by linarith [angle_le_pi (f s) (f t)]) (by linarith)
    have hd : dist (f s) (f t) ≤ variationOnFromTo f (Icc 0 T) s t := by
      rw [variationOnFromTo.eq_of_le _ _ hs.2]
      exact (hb.locallyBoundedVariationOn s t hs' ht).dist_le
        ⟨hs', left_mem_Icc.mpr hs.2⟩ ⟨ht, right_mem_Icc.mpr hs.2⟩
    rw [← variationOnFromTo.add hb.locallyBoundedVariationOn h0 hs' ht, add_mul, one_mul]
    exact add_le_add (ih hs' hsangle.ge) (hc.trans hd)

theorem angle_le_curveLength {f : ℝ → AmbientSpace} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (hu : ∀ t ∈ Icc 0 T, ‖f t‖ = 1) :
    ENNReal.ofReal (angle (f 0) (f T)) ≤ eVariationOn f (Icc 0 T) := by
  by_cases hb : BoundedVariationOn f (Icc 0 T)
  · let θ := angle (f 0) (f T)
    have hθ : 0 ≤ θ := angle_nonneg ..
    have hlim : Tendsto (fun n : ℕ => θ - θ ^ 3 / 24 * (1 / (n : ℝ)) ^ 2)
        atTop (𝓝 θ) := by
      simpa using (tendsto_const_nhds (x := θ)).sub
        ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2 |>.const_mul (θ ^ 3 / 24))
    rw [ENNReal.ofReal_le_iff_le_toReal hb]
    apply le_of_tendsto hlim
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hstep := angularSteps hT hf hu hb (show 0 ≤ θ / n by positivity) n
      (right_mem_Icc.mpr hT) (by change (n : ℝ) * (θ / n) ≤ θ; rw [mul_div_cancel₀ _ hn'.ne'])
    rw [variationOnFromTo.eq_of_le _ _ hT, inter_self] at hstep
    refine le_trans ?_ hstep
    have hsin := sin_ge_sub_cube (show 0 ≤ θ / n / 2 by positivity)
    calc
      _ = (n : ℝ) * (2 * (θ / n / 2 - (θ / n / 2) ^ 3 / 6)) := by field_simp; ring
      _ ≤ _ := by gcongr
  · rw [show eVariationOn f (Icc 0 T) = ⊤ from not_ne_iff.mp hb]
    exact le_top

end
end Tao.Analysis2.Chapter01
