import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-! A continuously differentiable function of compact support in the plane is recovered
from its derivative against the kernel `1 / (z - w)`. The proof passes to polar
coordinates about `z`, where the integrand splits into a derivative along the radius and
a derivative along the circles. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11.Green
open Complex Metric Set MeasureTheory Filter Topology
open scoped Real
noncomputable section

/-- Half of `A_x + i A_y`. -/
def slant (A : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ A z 1 + I * fderiv ℝ A z I) / 2

variable {A : ℂ → ℂ}

lemma slant_cont (hA : ContDiff ℝ 1 A) : Continuous (slant A) := by
  have := hA.continuous_fderiv one_ne_zero
  unfold slant
  fun_prop

lemma slant_compact (hc : HasCompactSupport A) : HasCompactSupport (slant A) := by
  refine (hc.fderiv ℝ).mono' fun z hz => subset_closure fun h => hz ?_
  simp [slant,h]

def ray (t : ℝ) : ℂ := Real.cos t + Real.sin t * I

lemma ray_norm (t : ℝ) : ‖ray t‖ = 1 := by
  have := Complex.norm_exp_ofReal_mul_I t
  rwa [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin] at this

lemma ray_ne (t : ℝ) : ray t ≠ 0 := norm_ne_zero_iff.mp (by rw [ray_norm]; exact one_ne_zero)

lemma ray_cont : Continuous ray := by unfold ray; fun_prop

lemma ray_deriv (t : ℝ) : HasDerivAt ray (I * ray t) t := by
  have a := (Real.hasDerivAt_cos t).ofReal_comp
  have b := ((Real.hasDerivAt_sin t).ofReal_comp).mul_const I
  have e : I * ray t = ((-Real.sin t : ℝ) : ℂ) + (Real.cos t : ℂ) * I := by
    rw [ray,Complex.ofReal_neg]
    linear_combination (Real.sin t : ℂ) * Complex.I_mul_I
  rw [e]
  exact a.add b

/-- The derivative splits into the one along a unit vector and the one across it. -/
lemma slant_split (z : ℂ) (t : ℝ) :
    slant A z / ray t = (fderiv ℝ A z (ray t) + I * fderiv ℝ A z (I * ray t)) / 2 := by
  have e : ray t = Real.cos t • (1:ℂ) + Real.sin t • I := by simp [ray]
  have f : I * ray t = (-Real.sin t) • (1:ℂ) + Real.cos t • I := by
    rw [ray,real_smul,real_smul,Complex.ofReal_neg]
    linear_combination (Real.sin t : ℂ) * Complex.I_mul_I
  have n : ray t * (Real.cos t - Real.sin t * I) = 1 := by
    have s : ((Real.cos t : ℝ) : ℂ)^2 + ((Real.sin t : ℝ) : ℂ)^2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq t
    unfold ray
    linear_combination s - ((Real.sin t : ℝ) : ℂ)^2 * Complex.I_mul_I
  have l : fderiv ℝ A z (ray t) = Real.cos t * fderiv ℝ A z 1 + Real.sin t * fderiv ℝ A z I := by
    rw [e,map_add,map_smul,map_smul,real_smul,real_smul]
  have r : fderiv ℝ A z (I * ray t) =
      -Real.sin t * fderiv ℝ A z 1 + Real.cos t * fderiv ℝ A z I := by
    rw [f,map_add,map_smul,map_smul,real_smul,real_smul,Complex.ofReal_neg]
  rw [div_eq_iff (ray_ne t),l,r]
  unfold slant
  set D := fderiv ℝ A z 1
  set E := fderiv ℝ A z I
  have m : ((Real.cos t : ℂ) * D + Real.sin t * E + I * (-Real.sin t * D + Real.cos t * E)) =
      (Real.cos t - Real.sin t * I) * (D + I * E) := by
    linear_combination ((Real.sin t : ℂ) * E) * Complex.I_mul_I
  rw [m]
  linear_combination (-(D + I * E)/2) * n

abbrev strip : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo (-π) π

lemma strip_integrable {H : ℝ × ℝ → ℂ} (hH : Continuous H) {R : ℝ}
    (off : ∀ p, R < p.1 → H p = 0) : IntegrableOn H strip := by
  have k : IntegrableOn H (Icc 0 R ×ˢ Icc (-π) π) :=
    hH.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine k.of_forall_sdiff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
  refine off p (not_le.mp fun h => hp.2 ⟨⟨hp.1.1.le,h⟩,Ioo_subset_Icc_self hp.1.2⟩)

lemma far_zero (hc : HasCompactSupport A) (z : ℂ) :
    ∃ R : ℝ, ∀ r t : ℝ, R < r → A (z + r * ray t) = 0 ∧ fderiv ℝ A (z + r * ray t) = 0 := by
  obtain ⟨M,hM⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine ⟨max 0 (M+‖z‖),fun r t h => ?_⟩
  have r0 := (le_max_left _ _).trans_lt h
  have out : z + r * ray t ∉ tsupport A := fun k => by
    have a := mem_closedBall_zero_iff.mp (hM k)
    have b := norm_sub_le (z + r * ray t) z
    rw [add_sub_cancel_left,norm_mul,ray_norm,mul_one,Complex.norm_real,
      Real.norm_of_nonneg r0.le] at b
    linarith [(le_max_right 0 (M+‖z‖)).trans_lt h]
  exact ⟨image_eq_zero_of_notMem_tsupport out,
    image_eq_zero_of_notMem_tsupport fun k => out (tsupport_fderiv_subset ℝ k)⟩

/-- **Cauchy--Pompeiu**, for functions of compact support. -/
theorem pompeiu (hA : ContDiff ℝ 1 A) (hc : HasCompactSupport A) (z : ℂ) :
    ∫ w, slant A w / (z - w) = π * A z := by
  obtain ⟨R,hR⟩ := far_zero hc z
  let P (p : ℝ × ℝ) : ℂ := z + p.1 * ray p.2
  have hP : Continuous P := by have := ray_cont; fun_prop
  have hD : Continuous fun p => fderiv ℝ A (P p) := (hA.continuous_fderiv one_ne_zero).comp hP
  let F (p : ℝ × ℝ) : ℂ := fderiv ℝ A (P p) (ray p.2)
  let G (p : ℝ × ℝ) : ℂ := fderiv ℝ A (P p) (I * ray p.2)
  have cF : Continuous F := hD.clm_apply (ray_cont.comp continuous_snd)
  have cG : Continuous G := hD.clm_apply (continuous_const.mul (ray_cont.comp continuous_snd))
  have iF := strip_integrable cF (R := R) fun p h => by simp only [F,P,(hR _ _ h).2]; rfl
  have iG := strip_integrable cG (R := R) fun p h => by simp only [G,P,(hR _ _ h).2]; rfl
  have dA (w : ℂ) : HasFDerivAt A (fderiv ℝ A w) w := (hA.differentiable one_ne_zero w).hasFDerivAt
  have sF : ∫ p in strip, F p = -(2 * π * A z) := by
    have inner (t : ℝ) : ∫ r in Ioi (0:ℝ), F (r,t) = -A z := by
      have l (r : ℝ) : HasDerivAt (fun r : ℝ => z + r * ray t) (ray t) r := by
        simpa using (((hasDerivAt_id r).ofReal_comp).mul_const (ray t)).const_add z
      have d (r : ℝ) : HasDerivAt (fun r : ℝ => A (z + r * ray t)) (F (r,t)) r :=
        (dA _).comp_hasDerivAt r (l r)
      have i : IntegrableOn (fun r => F (r,t)) (Ioi 0) := by
        have k : IntegrableOn (fun r => F (r,t)) (Icc 0 R) :=
          (cF.comp (by fun_prop : Continuous fun r : ℝ => (r,t))).continuousOn.integrableOn_compact
            isCompact_Icc
        refine k.of_forall_sdiff_eq_zero measurableSet_Ioi fun r hr => ?_
        have := not_le.mp fun h => hr.2 ⟨le_of_lt hr.1,h⟩
        simp only [F,P,(hR r t this).2]; rfl
      have e := integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0) (fun r _ => d r) i
        (tendsto_const_nhds.congr' ((eventually_gt_atTop R).mono fun r h => (hR r t h).1.symm))
      simpa using e
    rw [strip,Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod_symm]
    · simp_rw [inner]
      rw [setIntegral_const,Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]),real_smul]
      push_cast; ring
    · rw [Measure.prod_restrict]; exact iF
  have sG : ∫ p in strip, G p = 0 := by
    rw [strip,Measure.volume_eq_prod,setIntegral_prod _ iG]
    refine setIntegral_eq_zero_of_forall_eq_zero fun r (hr : 0 < r) => ?_
    have l (t : ℝ) : HasDerivAt (fun t : ℝ => z + r * ray t) (r * (I * ray t)) t :=
      ((ray_deriv t).const_mul (r:ℂ)).const_add z
    have d (t : ℝ) : HasDerivAt (fun t : ℝ => A (z + r * ray t)) (r * G (r,t)) t := by
      have e : (r:ℂ) * G (r,t) = fderiv ℝ A (z + r * ray t) (r * (I * ray t)) := by
        rw [show (r:ℂ) * (I * ray t) = r • (I * ray t) from real_smul.symm,map_smul,real_smul]
      rw [e]
      exact (dA _).comp_hasDerivAt t (l t)
    have c : Continuous fun t => (r:ℂ) * G (r,t) :=
      continuous_const.mul (cG.comp (by fun_prop : Continuous fun t : ℝ => (r,t)))
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -π) (b := π)
      (fun t _ => d t) (c.intervalIntegrable _ _)
    have s : ray π = ray (-π) := by simp [ray]
    rw [s,sub_self,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),integral_Ioc_eq_integral_Ioo] at e
    exact (mul_eq_zero.mp e).resolve_left (Complex.ofReal_ne_zero.mpr hr.ne')
  calc ∫ w, slant A w / (z - w)
      = ∫ w, slant A (z + w) / (z - (z + w)) :=
        (integral_add_left_eq_self (fun w => slant A w / (z - w)) z).symm
    _ = ∫ p in Complex.polarCoord.target, p.1 • (slant A (z + Complex.polarCoord.symm p) /
          (z - (z + Complex.polarCoord.symm p))) :=
        (Complex.integral_comp_polarCoord_symm fun w => slant A (z + w) / (z - (z + w))).symm
    _ = ∫ p in strip, (-(1/2) * F p + -(I/2) * G p) := by
        refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
        have r0 : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hp.1)
        change p.1 • (slant A (z + Complex.polarCoord.symm p) /
          (z - (z + Complex.polarCoord.symm p))) = _
        rw [Complex.polarCoord_symm_apply]
        change p.1 • (slant A (P p) / (z - (z + p.1 * ray p.2))) = _
        have k := slant_split (A := A) (P p) p.2
        have n := ray_ne p.2
        rw [real_smul,show z - (z + p.1 * ray p.2) = -(p.1 * ray p.2) by ring]
        calc _ = -(slant A (P p) / ray p.2) := by field_simp
          _ = _ := by rw [k]; simp only [F,G]; ring
    _ = π * A z := by
        rw [integral_add (iF.const_mul _) (iG.const_mul _),integral_const_mul,integral_const_mul,
          sF,sG]
        ring

end
end Kinsey.TopologyOfSurfaces.Chapter11.Green
