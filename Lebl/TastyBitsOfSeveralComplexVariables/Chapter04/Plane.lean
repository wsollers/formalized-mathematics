import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Derivatives
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter00 Filter Set Function Complex Metric MeasureTheory
open scoped ComplexConjugate ContDiff Topology Real

theorem p130_l29 (v w : ℂ) :
    v * conj w - w * conj v = -2 * I * (v.re * (w.im : ℂ) - w.re * (v.im : ℂ)) := by
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
abbrev PlaneAreaOrientation := p130_l29

theorem p130_l31 (f : ℂ → ℂ) (z v : ℂ) :
    fderiv ℝ f z v = Dz f z * v + Dbar f z * conj v := by
  let D := fderiv ℝ f z
  have e : D v = v.re • D 1 + v.im • D I := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp [Complex.real_smul, re_add_im]
  rw [show fderiv ℝ f z v = _ from e, Complex.real_smul, Complex.real_smul,
    Complex.re_eq_add_conj, Complex.im_eq_sub_conj]
  unfold D Dz Dbar p007_l49 p007_l61
  field_simp
  ring_nf
  rw [I_sq]; ring
abbrev PlaneDifferential := p130_l31

def areaTerm (U : Set ℂ) (g : ℂ → ℂ) (z : ℂ) :=
  -(π : ℂ)⁻¹ * ∫ w in U, g w / (w - z)

theorem p130_l27 {U : Set ℂ} {f : ℂ → ℂ} (o : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (z : ℂ) : areaTerm U (Dbar f) z = 0 := by
  have h : EqOn (fun w => Dbar f w / (w-z)) 0 U := by
    intro w hw
    have d := hf.differentiableAt (o.mem_nhds hw)
    have b : Dbar f w = 0 := (p008_l40 _ _).mpr (by
      simp [d.hasDerivAt.complexToReal_fderiv.fderiv, mul_comm])
    simp [b]
  simp [areaTerm, setIntegral_congr_fun o.measurableSet h]
abbrev HolomorphicAreaTerm := @p130_l27

lemma inverse_weight (R : ℝ) :
    Integrable ((ball (0:ℂ) R).indicator fun w => ‖w‖⁻¹) volume := by
  rw [integrable_indicator_iff measurableSet_ball]
  exact integrableOn_ball_of_norm_le_rpow (by simp) (α := 1) (C := 1) (by simp)
    (Eventually.of_forall fun w => by simp [Real.rpow_neg_one, abs_of_nonneg])
    (by measurability)

theorem exercise_4_1_1 {U : Set ℂ} (o : IsOpen U) (b : Bornology.IsBounded U)
    {g : ℂ → ℂ} (c : ContinuousOn g U) {M : ℝ} (h : ∀ w ∈ U, ‖g w‖ ≤ M) (z : ℂ) :
    IntegrableOn (fun w => g w / (w - z)) U := by
  obtain ⟨R,_,hr⟩ := b.exists_pos_norm_lt
  refine Integrable.mono' (((inverse_weight (R+‖z‖)).comp_sub_right z).const_mul M
    |>.integrableOn) ((c.aemeasurable o.measurableSet).div (by measurability)
      |>.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem o.measurableSet] with w hw
  have t : w-z ∈ ball (0:ℂ) (R+‖z‖) :=
    mem_ball_zero_iff.mpr ((norm_sub_le _ _).trans_lt (add_lt_add_left (hr w hw) _))
  simpa [indicator_of_mem t, norm_div, div_eq_mul_inv, Function.comp_def] using
    mul_le_mul_of_nonneg_right (h w hw) (inv_nonneg.mpr (norm_nonneg (w-z)))
abbrev IntegrableSimplePole := @exercise_4_1_1

lemma bar_zero {f : ℂ → ℂ} {z} (d : DifferentiableAt ℂ f z) : Dbar f z = 0 :=
  (p008_l40 _ _).mpr (by simp [d.hasDerivAt.complexToReal_fderiv.fderiv, mul_comm])

theorem p131_l32 {f : ℂ → ℂ} {w z : ℂ} (h : DifferentiableAt ℝ f w) (ne : w ≠ z) :
    Dbar (fun x => f x / (x-z)) w = Dbar f w / (w-z) := by
  have d : DifferentiableAt ℂ (fun x => (x-z)⁻¹) w :=
    (differentiableAt_id.sub_const _).inv (sub_ne_zero.mpr ne)
  have a := bar_zero d
  simp only [div_eq_mul_inv, Dbar, p007_l61] at a ⊢
  rw [show (fun x => f x * (x-z)⁻¹) = f * (fun x => (x-z)⁻¹) from rfl, fderiv_mul h (d.restrictScalars ℝ)]
  simp only [
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  linear_combination f w * a
abbrev DifferentiateQuotientOffPole := @p131_l32

theorem p131_l38 {U : Set ℂ} (o : IsOpen U) {g : ℂ → ℂ} (h : IntegrableOn g U) (z : ℂ) :
    Tendsto (fun r : ℝ => ∫ w in U \ closedBall z r, g w) (𝓝[>] 0)
      (𝓝 (∫ w in U, g w)) := by
  let F (r : ℝ) := (U \ closedBall z r).indicator g
  have m (r) := o.measurableSet.diff (measurableSet_closedBall (x := z) (ε := r))
  have H := h.integrable_indicator o.measurableSet
  have hlim : Tendsto (fun r => ∫ w, F r w) (𝓝[>] 0) (𝓝 (∫ w, U.indicator g w)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun w => ‖U.indicator g w‖)
    · exact Eventually.of_forall fun r => ((h.mono_set sdiff_subset).integrable_indicator
        (m r)).aestronglyMeasurable
    · exact Eventually.of_forall fun r => Eventually.of_forall fun w => by
        by_cases a : w ∈ U <;> by_cases b : w ∈ closedBall z r <;>
          simp [F, indicator, a, b]
    · exact H.norm
    filter_upwards [show ∀ᵐ w ∂(volume : Measure ℂ), w ≠ z by
      rw [ae_iff]; simp] with w hw
    apply tendsto_const_nhds.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (dist_pos.mpr hw))] with r hr
    have nw : w ∉ closedBall z r := not_le.mpr hr
    by_cases a : w ∈ U
    · rw [indicator_of_mem a, show F r w = g w from indicator_of_mem (show w ∈ U \ closedBall z r from ⟨a,nw⟩) g]
    · rw [indicator_of_notMem a, show F r w = 0 from indicator_of_notMem (show w ∉ U \ closedBall z r from fun h => a h.1) g]
  simpa only [F, integral_indicator (m _), integral_indicator o.measurableSet] using hlim
abbrev ExcisedAreaLimit := @p131_l38

def trimmedPole (b : ContDiffBump (0:ℂ)) (z : ℂ) := (1 - (b z : ℂ)) / z

lemma trimmed_smooth (b : ContDiffBump (0:ℂ)) : ContDiff ℝ ∞ (trimmedPole b) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases e : z = 0
  · subst z
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [closedBall_mem_nhds _ b.rIn_pos] with w hw
    simp [trimmedPole, b.one_of_mem_closedBall hw]
  unfold trimmedPole
  simp only [div_eq_mul_inv]
  exact (contDiffAt_const.sub (ofRealCLM.contDiff.comp b.contDiff).contDiffAt).mul (contDiffAt_id.inv e)

lemma trimmed_tail (b : ContDiffBump (0:ℂ)) {z : ℂ} (h : b.rOut < ‖z‖) :
    trimmedPole b =ᶠ[𝓝 z] fun w => w⁻¹ := by
  filter_upwards [continuous_norm.continuousAt.preimage_mem_nhds (lt_mem_nhds h)] with w hw
  simp [trimmedPole, b.zero_of_le_dist (show b.rOut ≤ dist w 0 by
    simpa using (show b.rOut < ‖w‖ from hw).le)]

lemma trimmed_bar (b : ContDiffBump (0:ℂ)) {z : ℂ} (h : b.rOut < ‖z‖) :
    Dbar (trimmedPole b) z = 0 := by
  have ne := norm_pos_iff.mp (b.rIn_pos.trans (b.rIn_lt_rOut.trans h))
  exact bar_zero ((differentiableAt_id.inv ne).congr_of_eventuallyEq (trimmed_tail b h))

theorem exercise_4_1_3_b {ε : ℝ} (he : 0 < ε) :
    ∃ f : ℂ → ℂ, ContDiff ℝ 1 f ∧ (∀ z, ε ≤ ‖z‖ → Dbar f z = 0) ∧
      ¬ ∃ F, DiffContOnCl ℂ F (ball 0 1) ∧ EqOn F f (sphere 0 1) := by
  let r := min ε 1
  have hr : 0 < r := lt_min he one_pos
  let b : ContDiffBump (0:ℂ) := ⟨r/4,r/2,by positivity,by linarith⟩
  refine ⟨trimmedPole b, (trimmed_smooth b).of_le (by simp), fun z hz =>
    trimmed_bar b ((half_lt_self hr).trans_le ((min_le_left _ _).trans hz)), ?_⟩
  rintro ⟨F,d,e⟩
  have eq : EqOn (fun w => w * F w) (fun _ => 1) (frontier (ball (0:ℂ) 1)) := by
    rw [frontier_ball _ (by norm_num : (1:ℝ) ≠ 0)]
    intro w hw
    have nw : ‖w‖ = 1 := by simpa [mem_sphere] using hw
    have lt : b.rOut < ‖w‖ := nw.symm ▸ (half_lt_self hr).trans_le (min_le_right ε 1)
    dsimp only
    rw [e hw, (trimmed_tail b lt).eq_of_nhds, mul_inv_cancel₀ (norm_pos_iff.mp (by simp [nw]))]
  have bad := Complex.eqOn_of_eqOn_frontier isBounded_ball
    (show DiffContOnCl ℂ (fun w => w * F w) (ball 0 1) from
      ⟨differentiableOn_id.mul d.1, continuousOn_id.mul d.2⟩)
    ⟨differentiableOn_const (1:ℂ), continuousOn_const⟩ eq (mem_ball_self one_pos)
  simp at bad
abbrev LocalizedBarWithBadTrace := @exercise_4_1_3_b

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
