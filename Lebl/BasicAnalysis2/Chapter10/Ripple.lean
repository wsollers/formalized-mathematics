import Lebl.BasicAnalysis2.Chapter10.Discs
import Lebl.BasicAnalysis2.Chapter10.Oscillation

import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open Metric Real Set Filter Function
open scoped Topology

def radial (a : ℝ) (z : ℂ) := Real.sqrt (1-a⁻¹) • z
lemma radialValue {a : ℝ} {z : ℂ} (h : 1 ≤ a) (u : ‖z‖ = 1) :
    radial a z ∈ unitDisc ∧ Ripple (radial a z) = sin a := by
  have e : ‖radial a z‖ = Real.sqrt (1-a⁻¹) := by
    rw [radial,norm_smul,u,mul_one,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  have p : 0 < a⁻¹ := inv_pos.mpr (zero_lt_one.trans_le h)
  have q := sq_sqrt (sub_nonneg.mpr (inv_le_one_of_one_le₀ h))
  constructor
  · rw [unitDisc,mem_ball,dist_zero_right,e]
    nlinarith [sqrt_nonneg (1-a⁻¹)]
  rw [Ripple,p100_l23,e,q,sub_sub_cancel,one_div,inv_inv]

theorem p100_l27 : RelativeSupport unitDisc Ripple = unitDisc := by
  refine inter_eq_self_of_subset_left ?_
  intro z hz
  by_cases w : Ripple z = 0
  · have nz : z ≠ 0 := by
      intro u
      have v : 0 < sin 1 := sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [pi_gt_three])
      simp [u,Ripple,p100_l23,v.ne'] at w
    have l : ‖z‖ < 1 := by simpa [unitDisc,mem_ball] using hz
    have d := norm_pos_iff.mpr nz
    let a := 1/(1-‖z‖^2)
    have h : 1 < a := (lt_div_iff₀ (by nlinarith : 0 < 1-‖z‖^2)).mpr (by nlinarith)
    let u := ‖z‖⁻¹ • z
    have k : ‖u‖ = 1 := by simp [u,norm_smul,abs_of_pos d,d.ne']
    have q : radial a u = z := by
      simp [radial,a,u,sqrt_sq (norm_nonneg z),smul_smul,d.ne']
    have t : Tendsto (fun r : ℝ => radial (a+r) u) (𝓝[>] 0) (𝓝 z) := by
      have v : ContinuousAt (fun r : ℝ => radial (a+r) u) 0 := by
        have m : a + 0 ≠ 0 := by linarith
        unfold radial; fun_prop
      simpa [q] using (v.continuousWithinAt (s := Ioi 0)).tendsto
    apply mem_closure_of_tendsto t
    filter_upwards [Ioo_mem_nhdsGT pi_pos] with r hr
    have m := radialValue (show 1 ≤ a+r by linarith [hr.1]) k
    refine ⟨m.1,?_⟩
    change sin a = 0 at w
    have n : cos a ≠ 0 := by
      intro e; have b := sin_sq_add_cos_sq a; simp [w,e] at b
    rw [mem_support,m.2,sin_add,w,zero_mul,zero_add]
    exact mul_ne_zero n (sin_pos_of_pos_of_lt_pi hr.1 hr.2).ne'
  exact subset_closure ⟨hz,w⟩
abbrev FullRippleSupport := p100_l27 -- 100:26-27 Even a zero of the sine is approached by nonzeros along its radius.

lemma rimLimit {g : ℂ → ℝ} (h : EqOn g Ripple unitDisc) (c : Continuous g) (a : ℝ) :
    g 1 = sin a := by
  let v := fun n : ℕ => a + (n:ℝ)*(2*π)
  have hv : Tendsto v atTop atTop :=
    tendsto_atTop_add_const_left _ a (tendsto_natCast_atTop_atTop.atTop_mul_const two_pi_pos)
  have e : Tendsto (fun n => radial (v n) 1) atTop (𝓝 1) := by
    simpa [radial] using (((tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_inv_atTop_zero.comp hv)).sqrt.smul (tendsto_const_nhds (x := (1:ℂ))))
  apply tendsto_nhds_unique ((c.tendsto _).comp e)
  apply tendsto_const_nhds.congr'
  filter_upwards [hv.eventually (eventually_ge_atTop 1)] with n hn
  have m := radialValue hn (norm_one (α := ℂ))
  exact ((h m.1).trans (m.2.trans (sin_add_nat_mul_two_pi a n))).symm

theorem example_10_1_18 : ContinuousOn Ripple unitDisc ∧
    RelativeSupport unitDisc Ripple = unitDisc ∧ ¬CompactIn unitDisc Ripple ∧
    ¬∃ g, Continuous g ∧ EqOn g Ripple unitDisc := by
  refine ⟨p100_l26,p100_l27,?_,?_⟩
  · rw [CompactIn,p099_l13,p100_l27]
    intro k
    have e : (1:ℂ) ∈ closure unitDisc := by
      rw [unitDisc,closure_ball _ one_ne_zero]; simp
    rw [k.isClosed.closure_eq] at e
    simpa [unitDisc] using e
  rintro ⟨g,c,h⟩
  have w := (rimLimit h c 0).symm.trans (rimLimit h c (π/2))
  simp at w
abbrev RippleNoExtension := example_10_1_18 -- 100:23-30 Two sequences tending to the same rim point have different constant values; no continuous ambient extension exists.

def p117_l34 (x : ℝ) := sin (1/x)
abbrev RapidSine := p117_l34 -- 117:33-35 The zero convention for division gives the specified value at the origin.
theorem p117_l35 (x : ℝ) : Osc univ RapidSine x = if x = 0 then 2 else 0 := by
  split
  · subst x
    have hit (r : ℝ) (h : 0 < r) (a : ℝ) : sin a ∈ RapidSine '' (ball 0 r ∩ univ) := by
      let v := fun n : ℕ => a + (n:ℝ)*(2*π)
      have hv : Tendsto v atTop atTop :=
        tendsto_atTop_add_const_left _ a (tendsto_natCast_atTop_atTop.atTop_mul_const two_pi_pos)
      obtain ⟨n,k⟩ := ((tendsto_inv_atTop_zero.comp hv).eventually (ball_mem_nhds 0 h)).exists
      exact ⟨(v n)⁻¹,⟨k,mem_univ _⟩,by rw [RapidSine,p117_l34,one_div,inv_inv]; exact sin_add_nat_mul_two_pi a n⟩
    apply le_antisymm
    · apply iInf_le_of_le (1:ℝ)
      apply iInf_le_of_le zero_lt_one
      apply ediam_image_le_iff.mpr
      intro y _ z _
      rw [edist_dist,dist_eq_norm]
      have b (x) : ‖RapidSine x‖ ≤ 1 := abs_sin_le_one _
      have d : ‖RapidSine y - RapidSine z‖ ≤ 2 := by
        linarith [norm_sub_le (RapidSine y) (RapidSine z),b y,b z]
      exact (ENNReal.ofReal_le_ofReal d).trans (by norm_num)
    refine le_iInf fun r => le_iInf fun hr => ?_
    have v := edist_le_ediam_of_mem (hit r hr (π/2)) (hit r hr (-(π/2)))
    norm_num [sin_neg,edist_dist,Real.dist_eq] at v
    simpa [Spread,p117_l10] using v
  rename_i h
  exact (proposition_10_4_1 (mem_univ x)).mp
    ((continuous_sin.continuousAt.comp (continuousAt_const.div continuousAt_id h)).continuousWithinAt)
abbrev RapidSineSpread := p117_l35 -- 117:35-37 Every neighborhood of zero contains both extrema; all other centers have zero oscillation.

end Lebl.BasicAnalysis2.Chapter10
