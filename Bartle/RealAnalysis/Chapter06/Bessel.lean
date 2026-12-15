import Bartle.RealAnalysis.Chapter06.Inequalities
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Real.Pi.Bounds

namespace Bartle.RealAnalysis.Chapter06
noncomputable section
open Real MeasureTheory Filter Set Topology

abbrev phaseJ (n : ℤ) (x t : ℝ) := n*t-x*sin t
abbrev kernelJ (n : ℤ) (x t : ℝ) := cos (phaseJ n x t)
abbrev kernelD (n : ℤ) (x t : ℝ) := sin (phaseJ n x t)*sin t
abbrev kernelC (n : ℤ) (x t : ℝ) := kernelJ n x t*cos t
abbrev J (n : ℤ) (x : ℝ) := (∫ t in (0:ℝ)..π, kernelJ n x t)/π
abbrev JD (n : ℤ) (x : ℝ) := (∫ t in (0:ℝ)..π, kernelD n x t)/π

theorem besselSlope (n : ℤ) (x : ℝ) : HasDerivAt (J n) (JD n x) x := by
  have A (y : ℝ) : Continuous (kernelJ n y) := by unfold kernelJ phaseJ; fun_prop
  have B : Continuous (kernelD n x) := by unfold kernelD phaseJ; fun_prop
  apply HasDerivAt.div_const
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := kernelJ n) (F' := kernelD n) (x₀ := x) (bound := fun _ => 1)
    (μ := volume) (a := 0) (b := π) (s := univ) univ_mem
    (Eventually.of_forall fun y => (A y).aestronglyMeasurable)
    ((A _).intervalIntegrable _ _) B.aestronglyMeasurable ?_
    intervalIntegrable_const ?_).2
  · refine Eventually.of_forall fun t _ y _ => ?_
    rw [Real.norm_eq_abs,kernelD,abs_mul]
    exact mul_le_one₀ (abs_sin_le_one _) (abs_nonneg _) (abs_sin_le_one _)
  refine Eventually.of_forall fun t _ y _ => ?_
  convert (((hasDerivAt_id' y).mul_const (sin t)).const_sub ((n:ℝ)*t)).cos using 1
  all_goals first | rfl | (unfold kernelD phaseJ; ring)

theorem besselIdentities (n : ℤ) (x : ℝ) (p : 0 < x) :
    J (n-1) x = n/x*J n x+JD n x ∧ J (n+1) x = n/x*J n x-JD n x := by
  have A : Continuous (kernelJ n x) := by unfold kernelJ phaseJ; fun_prop
  have B : Continuous (kernelC n x) := by unfold kernelC; exact A.mul continuous_cos
  have C : Continuous (kernelD n x) := by unfold kernelD phaseJ; fun_prop
  have W : (∫ t in (0:ℝ)..π, (n:ℝ)*kernelJ n x t-x*kernelC n x t) = 0 := by
    have d (t : ℝ) : HasDerivAt (fun u => sin (phaseJ n x u))
        (n*kernelJ n x t-x*kernelC n x t) t := by
      convert (((hasDerivAt_id' t).const_mul (n:ℝ)).sub ((Real.hasDerivAt_sin t).const_mul x)).sin
        using 1
      all_goals first | rfl | (unfold kernelC kernelJ phaseJ; simp only [Pi.sub_apply]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
      (((continuous_const.fun_mul A).sub (continuous_const.fun_mul B)).intervalIntegrable _ _)]
    simp [phaseJ,sin_int_mul_pi]
  rw [intervalIntegral.integral_sub ((continuous_const.fun_mul A).intervalIntegrable _ _)
    ((continuous_const.fun_mul B).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at W
  have L : kernelJ (n-1) x = fun t => kernelC n x t+kernelD n x t := by
    funext t
    have q : phaseJ (n-1) x t = phaseJ n x t-t := by unfold phaseJ; push_cast; ring
    rw [kernelJ,q,cos_sub]
  have R : kernelJ (n+1) x = fun t => kernelC n x t-kernelD n x t := by
    funext t
    have q : phaseJ (n+1) x t = phaseJ n x t+t := by unfold phaseJ; push_cast; ring
    rw [kernelJ,q,cos_add]
  have T := pi_pos
  unfold J JD
  rw [L,R,intervalIntegral.integral_add (B.intervalIntegrable _ _) (C.intervalIntegrable _ _),
    intervalIntegral.integral_sub (B.intervalIntegrable _ _) (C.intervalIntegrable _ _)]
  constructor <;> field_simp <;> linarith

theorem p184_l22_corrected (n : ℤ) (x : ℝ) (p : 0 < x) :
    HasDerivAt (fun t => t^n*J n t) (x^n*J (n-1) x) x ∧
    HasDerivAt (fun t => t^(-n)*J n t) (-(x^(-n))*J (n+1) x) x := by
  obtain ⟨l,r⟩ := besselIdentities n x p
  constructor
  · convert (hasDerivAt_zpow n x (.inl p.ne')).mul (besselSlope n x) using 1 <;> try rfl
    rw [l,zpow_sub₀ p.ne',zpow_one]; field_simp <;> ring
  convert (hasDerivAt_zpow (-n) x (.inl p.ne')).mul (besselSlope n x) using 1 <;> try rfl
  rw [r,zpow_sub₀ p.ne',zpow_one,Int.cast_neg]; field_simp; ring

theorem p184_l22_failure : ¬ HasDerivAt (fun t => t^(0:ℤ)*J 1 t) (-(1^(-1:ℤ))*J 2 1) 1 := by
  have h : 0 < ∫ t in (0:ℝ)..π, sin (sin t)*sin t := by
    apply intervalIntegral.integral_pos pi_pos (by fun_prop)
    · intro t ht
      have q := sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2
      exact mul_nonneg (sin_nonneg_of_nonneg_of_le_pi q ((sin_le_one _).trans (by linarith [pi_gt_three]))) q
    refine ⟨π/2,⟨by linarith [pi_pos],by linarith [pi_pos]⟩,?_⟩
    rw [sin_pi_div_two,mul_one]
    exact sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [pi_gt_three])
  have q : 0 < J 1 1 := by
    have e := (besselIdentities 0 1 zero_lt_one).2
    change 0 < J (0+1) 1
    rw [e]
    simpa [JD,kernelD,phaseJ,intervalIntegral.integral_neg,neg_div] using div_pos h pi_pos
  exact fun H => p184_l22_counterexample _ q.ne' _ ⟨H,(p184_l22_corrected 1 1 zero_lt_one).2⟩

theorem p184_l24 (n : ℕ) {a b : ℝ} (p : 0 < a) (l : a < b) :
    (J n a = 0 → J n b = 0 → ∃ c ∈ Ioo a b, J (n+1) c = 0) ∧
    (J (n+1) a = 0 → J (n+1) b = 0 → ∃ c ∈ Ioo a b, J n c = 0) := by
  simpa using p184_l19 (fun k => J k) n (-(n:ℤ)) p l
    (fun t h => by simpa using (p184_l22_corrected n t h).2)
    (fun t h => by simpa only [show ((n+1:ℕ):ℤ)-1 = n by omega,zpow_natCast] using (p184_l22_corrected ((n+1:ℕ):ℤ) t h).1)

abbrev BesselWeightDerivatives := @p184_l22_corrected
abbrev BesselFirstOrderFailure := @p184_l22_failure
abbrev BesselInterlacing := @p184_l24

end
end Bartle.RealAnalysis.Chapter06
