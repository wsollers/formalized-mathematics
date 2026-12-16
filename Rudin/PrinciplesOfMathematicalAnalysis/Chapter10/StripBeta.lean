import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.PolarChange
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Beta

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Real MeasureTheory
local notation "S" => Set.prod (Ioi (0:ℝ)) (Ioo (0:ℝ) 1)
local notation "Q" => Set.prod (Ioi (0:ℝ)) (Ioi (0:ℝ))

def exercise_10_11_map (p : ℝ × ℝ) := (p.1 - p.1*p.2,p.1*p.2)
noncomputable abbrev StripCoordinates := @exercise_10_11_map
local notation "T" => exercise_10_11_map

theorem exercise_10_11_bij : BijOn T (S) (Q) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨s,t⟩ ⟨(a : 0 < s),(b : 0 < t),(c : t < 1)⟩
    exact ⟨sub_pos.mpr (mul_lt_of_lt_one_right a c),mul_pos a b⟩
  · rintro ⟨s,t⟩ ⟨(a : 0 < s),_⟩ ⟨u,v⟩ _ e
    simp [exercise_10_11_map] at e
    have h : s = u := by linarith [e.1,e.2]
    subst u
    exact Prod.ext rfl (mul_left_cancel₀ a.ne' e.2)
  rintro ⟨u,v⟩ ⟨(a : 0 < u),(b : 0 < v)⟩
  have c := add_pos a b
  refine ⟨(u+v,v/(u+v)),⟨c,div_pos b c,(div_lt_one c).mpr (by linarith)⟩,?_⟩
  simp [exercise_10_11_map,mul_div_cancel₀ _ c.ne']
noncomputable abbrev StripQuadrantBijection := @exercise_10_11_bij

theorem exercise_10_11_det (p : ℝ × ℝ) :
    HasFDerivAt T (fderiv ℝ T p) p ∧ (fderiv ℝ T p).det = p.1 := by
  let L := (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![1-p.2,-p.1;p.2,p.1]).toContinuousLinearMap
  have d : HasFDerivAt T L p := by
    unfold L
    rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).mul hasFDerivAt_snd
    convert! (hasFDerivAt_fst.sub h).prodMk h using 2 <;>
      first | rfl | (ext <;> simp [sub_smul,neg_smul] <;> ring)
  rw [d.fderiv]
  refine ⟨d,?_⟩
  simp only [L,LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin,Matrix.det_fin_two_of]
  ring
noncomputable abbrev StripJacobian := @exercise_10_11_det

theorem exercise_10_11_change (f : ℝ × ℝ → ℝ) :
    (∫ p in (Q), f p) = ∫ p in (S), p.1 * f (T p) := by
  rw [← exercise_10_11_bij.image_eq]
  have m : MeasurableSet (S) := measurableSet_Ioi.prod measurableSet_Ioo
  rw [
    integral_image_eq_integral_abs_det_fderiv_smul volume m
      (f' := fderiv ℝ T) (fun p _ => (exercise_10_11_det p).1.hasFDerivWithinAt)
      exercise_10_11_bij.injOn]
  apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
  intro p hp
  dsimp only
  rw [(exercise_10_11_det p).2,abs_of_pos (show 0 < p.1 from hp.1),smul_eq_mul]
noncomputable abbrev ImproperStripSubstitution := @exercise_10_11_change

theorem exercise_10_11 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Chapter08.helper_beta x y = Gamma x * Gamma y / Gamma (x+y) := by
  let g := fun a t : ℝ => exp (-t) * t ^ (a-1)
  let b := fun t : ℝ => t ^ (x-1) * (1-t) ^ (y-1)
  have h : Gamma x * Gamma y = Gamma (x+y) * Chapter08.helper_beta x y := by
    rw [Gamma_eq_integral hx,Gamma_eq_integral hy,Gamma_eq_integral (add_pos hx hy),
      Chapter08.helper_beta,intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo,mul_comm (∫ t in Ioi (0:ℝ), exp (-t) * t ^ (x-1))]
    rw [← integral_prod_mul,← integral_prod_mul,Measure.prod_restrict,Measure.prod_restrict]
    change (∫ p in (Q), g y p.1 * g x p.2) = ∫ p in (S), g (x+y) p.1 * b p.2
    rw [exercise_10_11_change]
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    rintro ⟨s,t⟩ ⟨(a : 0 < s),(c : 0 < t),(d : t < 1)⟩
    dsimp [g,b,exercise_10_11_map]
    rw [show s-s*t = s*(1-t) by ring,Real.mul_rpow a.le (sub_nonneg.mpr d.le),
      Real.mul_rpow a.le c.le,show x+y-1 = 1 + (y-1) + (x-1) by ring,
      Real.rpow_add a,Real.rpow_add a,Real.rpow_one,
      show -s = -(s*(1-t)) + -(s*t) by ring,exp_add]
    ring
  exact (eq_div_iff (Gamma_pos_of_pos (add_pos hx hy)).ne').mpr ((mul_comm _ _).trans h.symm)
noncomputable abbrev BetaByStripIntegration := @exercise_10_11

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
