import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Plane
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter00 Filter Set Function Complex Metric MeasureTheory
open scoped ComplexConjugate ContDiff Topology Real

def ray (t : ℝ) := circleMap 0 1 t
private lemma unit (t : ℝ) : ‖ray t‖ = 1 := by simp [ray,circleMap]
private lemma nz (t : ℝ) : ray t ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; norm_num)
private lemma rc : Continuous ray := continuous_circleMap _ _

private lemma polar (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = (p.1 : ℂ) * ray p.2 := by
  simp [ray, circleMap, Complex.exp_mul_I]

private lemma endpoint {g : ℂ → ℂ} (c : Continuous g) (r : ℝ) :
    Continuous fun t => g (r * ray t) := c.comp (continuous_const.mul rc)

theorem p131_l57 {f : ℂ → ℂ} {z : ℂ} {U : Set ℂ} (o : IsOpen U)
    (c : ContinuousOn f U) (hz : z ∈ U) :
    Tendsto (fun r : ℝ => (2 * π : ℂ)⁻¹ *
      ∫ t in (-π)..π, f (z + (r:ℂ) * ray t)) (𝓝[>] 0) (𝓝 (f z))
    := by
  -- At a continuous point the oscillation on concentric circles is uniform.
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨δ,hd,hδ⟩ := Metric.continuousAt_iff.mp (c.continuousAt (o.mem_nhds hz))
    (ε/2) (half_pos he)
  obtain ⟨ρ,hρ,b⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds hz)
  filter_upwards [Ioo_mem_nhdsGT hd,Ioo_mem_nhdsGT hρ] with r hr hr'
  have bd (t : ℝ) : ‖f (z + (r:ℂ) * ray t) - f z‖ ≤ ε/2 := by
    rw [← dist_eq_norm_sub]
    exact (hδ (by rw [dist_eq_norm_sub]; simp [norm_mul,unit,abs_of_pos hr.1,hr.2])).le
  have hi : IntervalIntegrable (fun t => f (z + (r:ℂ) * ray t)) volume (-π) π := by
    apply Continuous.intervalIntegrable
    exact continuous_iff_continuousAt.mpr fun t =>
      (c.continuousAt (o.mem_nhds (b (by
        rw [mem_ball,dist_eq_norm_sub]; simp [norm_mul,unit,abs_of_pos hr.1,hr'.2])))).comp
          (continuous_const.add (continuous_const.mul rc)).continuousAt
  · have eq : (2 * π : ℂ)⁻¹ * ((∫ t in (-π)..π, f (z + (r:ℂ) * ray t)) -
        ∫ _ : ℝ in (-π)..π, f z) =
        (2 * π : ℂ)⁻¹ * (∫ t in (-π)..π, f (z + (r:ℂ) * ray t)) - f z := by
      rw [intervalIntegral.integral_const, Complex.real_smul]
      push_cast
      field_simp
      ring
    rw [dist_eq_norm_sub, ← eq, ← intervalIntegral.integral_sub hi intervalIntegrable_const,
      norm_mul, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have b := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -π) (b := π) (fun t _ => bd t)
    rw [sub_neg_eq_add, abs_of_pos (by positivity)] at b
    norm_num
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left b (by positivity))
    field_simp
    linarith
abbrev ShrinkingCircleMean := @p131_l57

private lemma ray_split (f : ℂ → ℂ) (p : ℂ) (t : ℝ) (r : ℝ) (hr : 0 < r) :
    (ray t)⁻¹ * Dbar f p =
      (fderiv ℝ f p (ray t) + (I / r) * fderiv ℝ f p ((r:ℂ) * ray t * I)) / 2 := by
  have e : conj (ray t) = (ray t)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [mul_comm, mul_conj, normSq_eq_norm_sq, unit]
    simp
  rw [p130_l31 f p (ray t), p130_l31 f p ((r:ℂ) * ray t * I)]
  simp only [map_mul, conj_ofReal, conj_I, e]
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp [nz]
  ring_nf
  simp only [I_sq]
  ring

private lemma angular {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioo (-π) π, (ray t)⁻¹ * Dbar f ((r:ℂ) * ray t)) =
      (∫ t in Ioo (-π) π, fderiv ℝ f ((r:ℂ) * ray t) (ray t)) / 2 := by
  have d := hf.continuous_fderiv (by simp)
  have e : (∫ t in Ioo (-π) π, fderiv ℝ f ((r:ℂ) * ray t) ((r:ℂ) * ray t * I)) = 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
      (by linarith [Real.pi_pos] : -π ≤ π)]
    have der (t : ℝ) : HasDerivAt (fun u => f ((r:ℂ) * ray u))
        (fderiv ℝ f ((r:ℂ) * ray t) ((r:ℂ) * ray t * I)) t := by
      simpa only [comp_def,mul_assoc,ray] using
        ((hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_circleMap 0 1 t).const_mul (r:ℂ)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t)
      (((d.comp (continuous_const.mul rc)).clm_apply
        ((continuous_const.mul rc).mul continuous_const)).intervalIntegrable _ _)]
    simp [ray,circleMap,Complex.exp_mul_I]
  simp_rw [ray_split f _ _ r hr]
  have i₁ := ((d.comp (continuous_const.mul rc)).clm_apply rc :
    Continuous fun t => fderiv ℝ f ((r:ℂ) * ray t) (ray t))
  have i₂ : Continuous fun t =>
      I / r * fderiv ℝ f ((r:ℂ) * ray t) ((r:ℂ) * ray t * I) :=
    continuous_const.mul ((d.comp (continuous_const.mul rc)).clm_apply
      ((continuous_const.mul rc).mul continuous_const))
  simp only [comp_def,Pi.mul_apply] at i₁
  rw [integral_div, integral_add (i₁.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (i₂.integrableOn_Icc.mono_set Ioo_subset_Icc_self), integral_const_mul, e]
  simp

private lemma polar_disc (g : ℂ → ℂ) {R : ℝ} (hr : 0 < R) :
    (∫ w in ball (0:ℂ) R, g w / w) =
      ∫ p in Ioo (0:ℝ) R ×ˢ Ioo (-π) π, (ray p.2)⁻¹ * g ((p.1:ℂ) * ray p.2) := by
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm,
    show _root_.polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-π) π from rfl,
    ← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
    ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  by_cases a : 0 < p.1
  · have h : Complex.polarCoord.symm p ∈ ball 0 R ↔ p.1 < R := by
      rw [mem_ball_zero_iff, norm_polarCoord_symm, abs_of_pos a]
    by_cases b : p.1 < R
    · by_cases t : p.2 ∈ Ioo (-π) π
      · rw [indicator_of_mem (show p ∈ Ioi (0:ℝ) ×ˢ Ioo (-π) π from ⟨a,t⟩),
          indicator_of_mem (h.mpr b), indicator_of_mem
            (show p ∈ Ioo (0:ℝ) R ×ˢ Ioo (-π) π from ⟨⟨a,b⟩,t⟩), polar, Complex.real_smul]
        field_simp [nz, show (p.1:ℂ) ≠ 0 by exact_mod_cast a.ne']
      · simp [indicator,t]
    · by_cases t : p.2 ∈ Ioo (-π) π
      · rw [indicator_of_mem (show p ∈ Ioi (0:ℝ) ×ˢ Ioo (-π) π from ⟨a,t⟩),
          indicator_of_notMem (mt h.mp b)]
        simp [indicator,b]
      · simp [indicator,t]
  · simp [indicator,a]

theorem p131_l11_disc {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) {R : ℝ} (hr : 0 < R) :
    f 0 = (2 * π : ℂ)⁻¹ * (∫ t in (-π)..π, f ((R:ℂ) * ray t)) +
      areaTerm (ball 0 R) (Dbar f) 0 := by
  let S := Ioo (0:ℝ) R ×ˢ Ioo (-π) π
  have int {F : ℝ × ℝ → ℂ} (c : Continuous F) : IntegrableOn F S volume :=
    (c.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := 0) (b := R)).prod (isCompact_Icc (a := -π) (b := π)))).mono_set
        (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have d := hf.continuous_fderiv (by simp)
  have b : Continuous (Dbar f) :=
    ((d.clm_apply continuous_const).add (continuous_const.mul
      (d.clm_apply continuous_const))).div_const 2
  have x : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) * ray p.2 :=
    (continuous_ofReal.comp continuous_fst).mul (rc.comp continuous_snd)
  have i := int (((rc.comp continuous_snd).inv₀ (fun p => nz _)).mul (b.comp x))
  have j := int ((d.comp x).clm_apply (rc.comp continuous_snd))
  have h : (∫ w in ball (0:ℂ) R, Dbar f w / w) =
      ((∫ t in (-π)..π, f ((R:ℂ) * ray t)) - (2*π:ℂ)*f 0) / 2 := by
    simp only [comp_def, Pi.mul_def, Pi.inv_def, x] at i j
    rw [polar_disc _ hr, Measure.volume_eq_prod, setIntegral_prod _ i]
    have e : (∫ r in Ioo (0:ℝ) R, ∫ t in Ioo (-π) π,
        (ray t)⁻¹ * Dbar f ((r:ℂ) * ray t)) =
        ∫ r in Ioo (0:ℝ) R, (∫ t in Ioo (-π) π,
          fderiv ℝ f ((r:ℂ) * ray t) (ray t)) / 2 :=
      setIntegral_congr_fun measurableSet_Ioo fun _ hr => angular hf hr.1
    rw [e, integral_div, ← setIntegral_prod _ j, ← setIntegral_prod_swap]
    erw [setIntegral_prod _ (show IntegrableOn
        (fun p : ℝ × ℝ => fderiv ℝ f ((p.2:ℂ) * ray p.1) (ray p.1))
          (Ioo (-π) π ×ˢ Ioo (0:ℝ) R) (volume.prod volume) from
      (show Continuous (fun p : ℝ × ℝ => fderiv ℝ f ((p.2:ℂ) * ray p.1) (ray p.1))
        from ((d.comp x).clm_apply (rc.comp continuous_snd)).comp continuous_swap
      ).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
        |>.mono_set (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))]
    have radial (t : ℝ) : (∫ r in Ioo (0:ℝ) R, fderiv ℝ f ((r:ℂ) * ray t) (ray t)) =
        f ((R:ℂ) * ray t) - f 0 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le]
      have der (r : ℝ) : HasDerivAt (fun s : ℝ => f ((s:ℂ) * ray t))
          (fderiv ℝ f ((r:ℂ) * ray t) (ray t)) r := by
        simpa [comp_def] using ((hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r
          ((ofRealCLM.hasDerivAt (x := r)).mul_const (ray t)))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => der r)
        (((d.comp (continuous_ofReal.mul continuous_const)).clm_apply
          continuous_const).intervalIntegrable _ _)]
      simp
    simp_rw [radial]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
        (by linarith [Real.pi_pos] : -π ≤ π),
      intervalIntegral.integral_sub ((endpoint hf.continuous R).intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_const, Complex.real_smul]
    push_cast
    ring
  simp only [areaTerm,sub_zero,h]
  field_simp
  ring
abbrev CenteredCauchyPompeiu := @p131_l11_disc

theorem p133_l35 {f : ℂ → ℂ} (h : ContDiff ℝ 1 f) (s : HasCompactSupport f) :
    -(π : ℂ)⁻¹ * (∫ w, Dbar f w / w) = f 0 := by
  obtain ⟨R,hr,hR⟩ := (show IsCompact (tsupport f) from s).isBounded.exists_pos_norm_lt
  have e (t : ℝ) : f ((R:ℂ) * ray t) = 0 := by
    by_contra ne
    have bad := hR _ (subset_closure (show (R:ℂ) * ray t ∈ support f from ne))
    simpa [norm_mul,unit,abs_of_pos hr] using bad
  have he : (∫ w in ball (0:ℂ) R, Dbar f w / w) = ∫ w, Dbar f w / w := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_
    have no : w ∉ tsupport f := fun hs => hw (mem_ball_zero_iff.mpr (hR _ hs))
    simp [Dbar,p007_l61,fderiv_of_notMem_tsupport ℝ no]
  simpa [areaTerm,e,he] using (p131_l11_disc h hr).symm
abbrev CompactPlaneReproduction := @p133_l35

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
