import Lebl.BasicAnalysis2.Chapter08.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter08
open Set Filter Real
open scoped Topology

def cutRing : Set ℂ := Complex.slitPlane ∩ {z : ℂ | (1:ℝ)/2 < ‖z‖^2 ∧ ‖z‖^2 < 2}

theorem p047_l13 {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z.arg = 2*arctan (z.im/(z.re+√(z.re^2+z.im^2))) := by
  have h : z.arg < π := Complex.arg_lt_pi_iff.mpr
    ((Complex.mem_slitPlane_iff.mp hz).imp_left le_of_lt)
  have l : -(π/2) < z.arg/2 := by linarith [Complex.neg_pi_lt_arg z]
  have u : z.arg/2 < π/2 := by linarith
  have n := norm_ne_zero_iff.mpr (Complex.slitPlane_ne_zero hz)
  have c := cos_pos_of_mem_Ioo (show z.arg/2 ∈ Ioo (-(π/2)) (π/2) from ⟨l,u⟩)
  have e : z.im/(z.re+‖z‖) = tan (z.arg/2) := by
    have a : z.im = ‖z‖*(2*sin (z.arg/2)*cos (z.arg/2)) := by
      rw [← sin_two_mul,mul_div_cancel₀ _ two_ne_zero,Complex.norm_mul_sin_arg]
    have b : z.re+‖z‖ = ‖z‖*(2*cos (z.arg/2)^2) := by
      rw [← Complex.norm_mul_cos_arg z,show cos z.arg = 2*cos (z.arg/2)^2-1 by
        rw [← cos_two_mul,mul_div_cancel₀ _ two_ne_zero]]
      ring
    rw [a,b,tan_eq_sin_div_cos]
    field_simp
    <;> ring
  rw [← Complex.norm_eq_sqrt_sq_add_sq,e,arctan_tan l u]; ring
abbrev HalfAngleArgument := @p047_l13 -- 47:13-22 The half-angle formula recovers the branch with values strictly between minus and plus pi.

def approachCut (t : ℝ) : ℂ := -1 + (t : ℂ) * Complex.I
theorem p047_l31 (z : ℂ) (hz : z ∈ cutRing) :
    DifferentiableAt ℝ Complex.arg z ∧ ‖fderiv ℝ Complex.arg z‖ ≤ 2 := by
  have k := Complex.imCLM.hasFDerivAt.comp z ((Complex.hasDerivAt_log hz.1).hasFDerivAt.restrictScalars ℝ)
  rw [show Complex.imCLM ∘ Complex.log = Complex.arg by funext z; exact Complex.log_im z] at k
  refine ⟨k.differentiableAt,?_⟩
  rw [k.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  rw [Real.norm_eq_abs]
  change |(v*z⁻¹).im| ≤ 2*‖v‖
  apply (Complex.abs_im_le_norm _).trans
  rw [norm_mul,norm_inv,mul_comm]
  have h : 1/2 < ‖z‖ := by nlinarith [hz.2.1,norm_nonneg z]
  exact mul_le_mul_of_nonneg_right ((inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)) (norm_nonneg _)
abbrev BoundedAngularDifferential := p047_l31 -- 47:30-32 Take the imaginary projection of the logarithm derivative and use the inner radius bound.

theorem p047_l33 :
    Tendsto (fun t => (approachCut t).arg) (𝓝[>] (0:ℝ)) (𝓝 π) ∧
    Tendsto (fun t => (approachCut (-t)).arg) (𝓝[>] (0:ℝ)) (𝓝 (-π)) ∧
    ∀ t : ℝ, 0 < t → ‖approachCut t-approachCut (-t)‖ = 2*t := by
  have c : Continuous approachCut := by unfold approachCut; fun_prop
  have a : Tendsto approachCut (𝓝[>] 0) (𝓝 (-1)) := by
    simpa [approachCut] using (c.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have b : Tendsto (fun t => approachCut (-t)) (𝓝[>] (0:ℝ)) (𝓝 (-1)) := by
    simpa [approachCut,Function.comp_def] using ((c.comp continuous_neg).continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  refine ⟨(Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
    (z := -1) (by simp) (by simp)).comp (tendsto_nhdsWithin_iff.mpr ⟨a,?_⟩),
    (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero
    (z := -1) (by simp) (by simp)).comp (tendsto_nhdsWithin_iff.mpr ⟨b,?_⟩),?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simpa [approachCut] using le_of_lt (show 0 < t from ht)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simpa [approachCut] using (show 0 < t from ht)
  · intro t ht
    rw [show approachCut t - approachCut (-t) = (2:ℂ)*t*Complex.I by simp [approachCut]; ring]
    simp [norm_mul,abs_of_pos ht]
abbrev OppositeCutLimits := p047_l33 -- 47:32-46 The two approaches have a full turn of limiting separation while the chord length tends to zero.

theorem example_8_4_3 : IsOpen cutRing ∧ ¬ Convex ℝ cutRing ∧
    ¬∃ M : ℝ, ∀ z ∈ cutRing, ∀ w ∈ cutRing, |z.arg-w.arg| ≤ M*‖z-w‖ := by
  let V := {z : ℂ | (1:ℝ)/2 < ‖z‖^2 ∧ ‖z‖^2 < 2}
  have op : IsOpen V := (isOpen_lt (continuous_const (y := (1:ℝ)/2)) (continuous_id.norm.pow 2)).inter (isOpen_lt (continuous_id.norm.pow 2) (continuous_const (y := (2:ℝ))))
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), approachCut t ∈ cutRing ∧ approachCut (-t) ∈ cutRing := by
    have c : Continuous approachCut := by unfold approachCut; fun_prop
    have h0 : approachCut 0 ∈ V := by norm_num [V,approachCut]
    have a := (c.tendsto 0).eventually (op.mem_nhds h0)
    have b := ((c.comp continuous_neg).tendsto 0).eventually (op.mem_nhds (by simpa using h0 : (approachCut ∘ Neg.neg) 0 ∈ V))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds a,mem_nhdsWithin_of_mem_nhds b] with t ht ha hb
    have ht' : t ≠ 0 := ne_of_gt ht
    exact ⟨⟨Or.inr (by simp [approachCut,ht']),ha⟩,⟨Or.inr (by simp [approachCut,ht']),hb⟩⟩
  refine ⟨Complex.isOpen_slitPlane.inter op,?_,?_⟩
  · intro k
    obtain ⟨t,ht,hu⟩ := h.exists
    have m := k ht hu (show 0 ≤ (1:ℝ)/2 by norm_num) (show 0 ≤ (1:ℝ)/2 by norm_num) (by norm_num)
    have e : (1/2:ℝ) • approachCut t + (1/2:ℝ) • approachCut (-t) = -1 := by
      simp [approachCut,Complex.real_smul]; ring
    rw [e] at m
    have a := m.1; norm_num [Complex.mem_slitPlane_iff] at a
  · rintro ⟨M,b⟩
    obtain ⟨l,r,d⟩ := p047_l33
    have c : Tendsto (fun t : ℝ => M*(2*t)) (𝓝[>] 0) (𝓝 0) := by
      simpa using! ((continuous_const.mul (continuous_const.mul continuous_id) :
        Continuous (fun t : ℝ => M*(2*t))).continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
    have q := le_of_tendsto_of_tendsto (l.sub r) c (by
      filter_upwards [h,self_mem_nhdsWithin] with t ht hp
      exact (le_abs_self _).trans (by rw [← d t hp]; exact b _ ht.1 _ ht.2))
    linarith [pi_pos]
abbrev CutAnnulus := example_8_4_3 -- 47:3-47 The branch on the nonconvex annulus admits no Lipschitz bound despite the bounded differential.

end Lebl.BasicAnalysis2.Chapter08
