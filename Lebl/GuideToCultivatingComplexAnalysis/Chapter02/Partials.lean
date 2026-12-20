import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Differentiation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter02
open Complex Filter Set Metric
open scoped Topology ComplexConjugate

variable {f A B : ℂ → ℂ} {U : Set ℂ} {z : ℂ}

private theorem side (v : ℂ) (D : ℂ → ℂ) (a b : ℝ) (x : ℂ) (ε : ℝ)
    (hd : ∀ t ∈ uIcc a b, HasLineDerivAt ℝ f (D (x + t • v)) (x + t • v) v)
    (he : ∀ t ∈ uIcc a b, ‖D (x + t • v) - D z‖ ≤ ε) :
    ‖f (x + b • v) - f (x + a • v) - (b-a) • D z‖ ≤ ε * ‖b-a‖ := by
  let g (t : ℝ) := f (x + t • v) - t • D z
  have H (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt g (D (x+t • v) - D z) t := by
    have h : HasDerivAt (fun s : ℝ => f ((x + t • v) + s • v)) (D (x + t • v)) 0 := hd t ht
    have k := h.scomp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
    have l : HasDerivAt (fun s : ℝ => f (x + s • v)) (D (x + t • v)) t := by
      convert! k using 1
      · funext s; simp only [Function.comp_apply, sub_smul]; congr 1; abel
      · simp
    simpa [g, Pi.sub_def] using l.sub ((hasDerivAt_id' t).smul_const (D z))
  have e := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (H t ht).hasDerivWithinAt) he left_mem_uIcc right_mem_uIcc
  rw [show f (x + b • v) - f (x + a • v) - (b-a) • D z = g b - g a by
    unfold g; rw [sub_smul]; abel]
  exact e

theorem p028_l182 (o : IsOpen U) (hz : z ∈ U)
    (ha : ∀ x ∈ U, HasLineDerivAt ℝ f (A x) x 1)
    (hb : ∀ x ∈ U, HasLineDerivAt ℝ f (B x) x I)
    (ca : ContinuousOn A U) (cb : ContinuousOn B U) :
    DifferentiableAt ℝ f z := by
  let L := reCLM.smulRight (A z) + imCLM.smulRight (B z)
  suffices HasFDerivAt f L z from this.differentiableAt
  rw [p027_l37, Metric.tendsto_nhds]
  intro ε hε
  have h3 := div_pos hε (by norm_num : (0:ℝ) < 3)
  obtain ⟨δ,hδ,H⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (o.mem_nhds hz) (inter_mem
      ((ca.continuousAt (o.mem_nhds hz)).preimage_mem_nhds (ball_mem_nhds _ h3))
      ((cb.continuousAt (o.mem_nhds hz)).preimage_mem_nhds (ball_mem_nhds _ h3))))
  filter_upwards [ball_mem_nhds (0 : ℂ) (half_pos hδ)] with w hw
  rw [mem_ball, dist_zero_right] at hw
  have bound (x y : ℝ) (hx : |x| ≤ ‖w‖) (hy : |y| ≤ ‖w‖) :
      z + x • (1 : ℂ) + y • I ∈ ball z δ := by
    rw [mem_ball, dist_eq_norm, add_assoc, add_sub_cancel_left]
    apply lt_of_le_of_lt (norm_add_le _ _)
    simp only [norm_smul, Real.norm_eq_abs, norm_one, norm_I, mul_one]; linarith
  have small {a t : ℝ} (ha : |a| ≤ ‖w‖) (ht : t ∈ uIcc 0 a) : |t| ≤ ‖w‖ := by
    change min 0 a ≤ t ∧ t ≤ max 0 a at ht
    rw [abs_le] at ha ⊢
    exact ⟨le_trans (le_min (neg_nonpos.mpr (norm_nonneg w)) ha.1) ht.1,
      le_trans ht.2 (max_le (norm_nonneg w) ha.2)⟩
  have h₁ (t : ℝ) (ht : t ∈ uIcc 0 w.re) := H (by
    simpa using bound t 0 (small (abs_re_le_norm w) ht) (by simp) :
      z + t • (1:ℂ) ∈ ball z δ)
  have h₂ (t : ℝ) (ht : t ∈ uIcc 0 w.im) :=
    H (bound _ t (abs_re_le_norm w) (small (abs_im_le_norm w) ht))
  have X := side (f := f) (z := z) 1 A 0 w.re z (ε/3)
    (fun t ht => ha _ (h₁ t ht).1)
    (fun t ht => by simpa [mem_ball,dist_eq_norm] using (mem_ball.mp (h₁ t ht).2.1).le)
  have Y := side (f := f) (z := z) I B 0 w.im (z + w.re • (1:ℂ)) (ε/3)
    (fun t ht => hb _ (h₂ t ht).1)
    (fun t ht => by simpa [dist_eq_norm] using (mem_ball.mp (h₂ t ht).2.2).le)
  have dec : w.re • (1 : ℂ) + w.im • I = w := by simp [real_smul, re_add_im]
  simp only [zero_smul, add_zero, sub_zero, Real.norm_eq_abs, add_assoc, dec] at X Y
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
  by_cases hw0 : w = 0
  · simpa [hw0] using hε
  rw [div_lt_iff₀ (norm_pos_iff.mpr hw0)]
  have e : f (z+w) - f z - L w =
      (f (z+w) - f (z+w.re • (1:ℂ)) - w.im • B z) +
      (f (z+w.re • (1:ℂ)) - f z - w.re • A z) := by
    change f (z+w) - f z - (w.re • A z + w.im • B z) = _
    abel
  rw [e]
  apply lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add Y X))
  linarith [mul_pos hε (norm_pos_iff.mpr hw0),
    mul_le_mul_of_nonneg_left (abs_im_le_norm w) hε.le,
    mul_le_mul_of_nonneg_left (abs_re_le_norm w) hε.le]
abbrev ContinuousPartialsDifferentiable := @p028_l182

theorem corollary_2_1_5 (o : IsOpen U)
    (ha : ∀ x ∈ U, HasLineDerivAt ℝ f (A x) x 1)
    (hb : ∀ x ∈ U, HasLineDerivAt ℝ f (B x) x I)
    (ca : ContinuousOn A U) (cb : ContinuousOn B U) :
    (∀ x ∈ U, CauchyRiemann (A x) (B x)) ↔ Holomorphic f U := by
  have e (x : ℂ) (hx : x ∈ U) : CauchyRiemann (A x) (B x) ↔ DifferentiableAt ℂ f x := by
    have d := p028_l182 o hx ha hb ca cb
    rw [proposition_2_1_4.1, and_iff_right d,
      ← (d.hasFDerivAt.hasLineDerivAt 1).lineDeriv,
      ← (d.hasFDerivAt.hasLineDerivAt I).lineDeriv, (ha x hx).lineDeriv, (hb x hx).lineDeriv]
  exact ⟨fun h x hx => (e x hx).mp (h x hx), fun h x hx => (e x hx).mpr (h x hx)⟩
abbrev ContinuousPartialsCriterion := @corollary_2_1_5

def ray (r θ : ℝ) : ℂ := r * exp (θ * I)

theorem exercise_2_1_8_a (r θ : ℝ) (hr : 0 < r) (hf : DifferentiableAt ℝ f (ray r θ)) :
    let R := deriv (fun s => f (ray s θ)) r
    let T := deriv (fun t => f (ray r t)) θ
    DifferentiableAt ℂ f (ray r θ) ↔ R.re = T.im/r ∧ R.im = -T.re/r := by
  let v := exp (θ * I)
  let D := fderiv ℝ f (ray r θ)
  have a : HasDerivAt (fun s => ray s θ) v r := by
    simpa [ray,v] using (hasDerivAt_id' r).ofReal_comp.mul_const v
  have b : HasDerivAt (ray r) (r • (I * v)) θ := by
    have k := ((hasDerivAt_exp (θ * I)).complexToReal_fderiv.comp_hasDerivAt θ
      ((hasDerivAt_id' θ).ofReal_comp.mul_const I)).const_mul (r:ℂ)
    unfold ray
    simpa [Function.comp_def, v, real_smul, mul_comm] using k
  have da : deriv (fun s => f (ray s θ)) r = D v := (hf.hasFDerivAt.comp_hasDerivAt r a).deriv
  have db : deriv (fun t => f (ray r t)) θ = r • D (I*v) := by
    rw [← map_smul]; exact (hf.hasFDerivAt.comp_hasDerivAt θ b).deriv
  dsimp only
  rw [da, db, Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul,
    eq_div_iff hr.ne', eq_div_iff hr.ne']
  have e : (D v).re * r = r * (D (I*v)).im ∧ (D v).im * r = -(r * (D (I*v)).re) ↔
      CauchyRiemann (D v) (D (I*v)) := by
    simp [CauchyRiemann, p028_l16, mul_comm _ r, ← mul_neg, hr.ne']
  rw [e, p028_l03, differentiableAt_complex_iff_differentiableAt_real, and_iff_right hf]
  obtain ⟨a,b,H⟩ := Chapter01.exercise_1_1_7 D.toLinearMap
  change (∀ w, D w = a*w + b*conj w) at H
  change D I = I * D 1 ↔ _
  have E (w : ℂ) (hw : w ≠ 0) : D (I*w) = I * D w ↔ b = 0 := by
    rw [H,H,map_mul,conj_I]
    constructor
    · intro he
      have : (2:ℂ)*I*b*conj w = 0 := by linear_combination -he
      simpa [I_ne_zero,hw] using this
    · intro hb; rw [hb]; ring
  simpa using (E 1 one_ne_zero).trans (E v (exp_ne_zero _)).symm
abbrev PolarCauchyRiemann := @exercise_2_1_8_a

private theorem fixed {J : Set ℝ} (o : IsOpen J) (c : IsPreconnected J)
    {u : ℝ → ℝ} (h : ∀ x ∈ J, HasDerivAt u 0 x) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) :
    u a = u b :=
  o.is_const_of_deriv_eq_zero c (fun x hx => (h x hx).differentiableAt.differentiableWithinAt)
    (fun _ hx => (h _ hx).deriv) ha hb

-- Work on a polar coordinate rectangle, so no global branch is implied.
theorem exercise_2_1_8_b {R T : Set ℝ} (oR : IsOpen R) (oT : IsOpen T)
    (cR : IsConnected R) (cT : IsConnected T) (pos : ∀ r ∈ R, 0 < r)
    (u : ℝ → ℝ) (v : ℝ → ℝ → ℝ) :
    (∀ r ∈ R, ∀ t ∈ T, HasDerivAt (fun s => v s t) 0 r ∧
      ∃ a : ℝ, HasDerivAt u (a/r) r ∧ HasDerivAt (v r) a t) ↔
    ∃ a b c : ℝ, ∀ r ∈ R, ∀ t ∈ T, u r = a * Real.log r + b ∧ v r t = a*t+c := by
  obtain ⟨p,hp⟩ := cR.nonempty
  obtain ⟨q,hq⟩ := cT.nonempty
  constructor
  · intro h
    obtain ⟨a,du,dv⟩ := (h p hp q hq).2
    have indep (r : ℝ) (hr : r ∈ R) (t : ℝ) (ht : t ∈ T) : v r t = v p t :=
      fixed oR cR.isPreconnected (u := fun s => v s t) (fun s hs => (h s hs t ht).1) hr hp
    have H (r : ℝ) (hr : r ∈ R) : HasDerivAt u (a/r) r := by
      obtain ⟨d,k,l⟩ := (h r hr q hq).2
      have e : v r =ᶠ[𝓝 q] v p := (oT.eventually_mem hq).mono (indep r hr)
      rw [← (l.unique (dv.congr_of_eventuallyEq e))]
      exact k
    have K (t : ℝ) (ht : t ∈ T) : HasDerivAt (v p) a t := by
      obtain ⟨d,k,l⟩ := (h p hp t ht).2
      rw [(div_left_inj' (pos p hp).ne').mp (du.unique k)]
      exact l
    refine ⟨a,u p - a*Real.log p,v p q - a*q, fun r hr t ht => ?_⟩
    have X := fixed oR cR.isPreconnected (u := fun x => u x - a*Real.log x)
      (fun x hx => by
        simpa [div_eq_mul_inv, Pi.sub_def] using (H x hx).sub ((Real.hasDerivAt_log (pos x hx).ne').const_mul a)) hr hp
    have Y := fixed oT cT.isPreconnected (u := fun x => v p x - a*x)
      (fun x hx => by simpa [Pi.sub_def] using (K x hx).sub ((hasDerivAt_id' x).const_mul a)) ht hq
    rw [indep r hr t ht]
    constructor <;> linarith
  · rintro ⟨a,b,c,h⟩ r hr t ht
    refine ⟨(hasDerivAt_const r (a*t+c)).congr_of_eventuallyEq
      ((oR.eventually_mem hr).mono fun s hs => (h s hs t ht).2), a, ?_, ?_⟩
    · rw [div_eq_mul_inv]
      exact (((Real.hasDerivAt_log (pos r hr).ne').const_mul a).add_const b).congr_of_eventuallyEq
        ((oR.eventually_mem hr).mono fun s hs => (h s hs t ht).1)
    · have d : HasDerivAt (fun s => a*s+c) a t := by
        simpa using ((hasDerivAt_id' t).const_mul a).add_const c
      exact d.congr_of_eventuallyEq ((oT.eventually_mem ht).mono fun s hs => (h r hr s hs).2)
abbrev RadialRealPartSolutions := @exercise_2_1_8_b

end Lebl.GuideToCultivatingComplexAnalysis.Chapter02
