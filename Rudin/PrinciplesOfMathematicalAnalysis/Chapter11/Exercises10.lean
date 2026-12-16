import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Complete
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section
open MeasureTheory
open scoped ComplexConjugate ENNReal NNReal
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℂ}

theorem exercise_11_10 [IsFiniteMeasure μ] (h : MemLp f 2 μ) : Integrable f μ :=
  h.integrable (by norm_num)
noncomputable abbrev FiniteMeasureInclusion := @exercise_11_10

theorem exercise_11_10_line :
    let u := fun x : ℝ => (1+|x|)⁻¹
    MemLp u 2 volume ∧ ¬ Integrable u := by
  intro u
  have c : Continuous u := (continuous_const.add continuous_abs).inv₀ fun x => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg x))
  constructor
  · rw [memLp_two_iff_integrable_sq c.aestronglyMeasurable]
    have h : Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-(2:ℝ))) :=
      integrable_one_add_norm (by simp)
    have e (x : ℝ) : (1 + ‖x‖) ^ (-(2:ℝ)) = u x ^ 2 := by
      rw [Real.rpow_neg (by positivity),Real.rpow_two,Real.norm_eq_abs]
      simp [u]
    simp_rw [e] at h
    exact h
  · intro h
    apply lt_irrefl (-1:ℝ)
    apply (integrableOn_Ioi_rpow_iff zero_lt_one).mp
    rw [show (fun x : ℝ => x ^ (-1:ℝ)) = fun x => x⁻¹ by funext x; exact Real.rpow_neg_one x]
    apply ((h.const_mul 2).integrableOn).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change 1 < x at hx
    have p : 0 < x := zero_lt_one.trans hx
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p)]
    unfold u
    rw [abs_of_pos p]
    field_simp
    linarith
noncomputable abbrev ReciprocalTail := @exercise_11_10_line

theorem exercise_11_11 (μ : Measure X) :
    (∀ u v : Lp ℂ 1 μ, dist u v = ∫ x, ‖u x - v x‖ ∂μ) ∧
    CompleteSpace (Lp ℂ 1 μ) :=
  ⟨fun u v => by rw [L1.dist_eq_integral_dist];simp only [dist_eq_norm],inferInstance⟩
noncomputable abbrev MeanComplete := @exercise_11_11

theorem exercise_11_12 (u : ℝ → ℝ → ℝ)
    (b : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |u x y| ≤ 1)
    (s : ∀ x ∈ Icc (0:ℝ) 1, ContinuousOn (u x) (Icc 0 1))
    (t : ∀ y ∈ Icc (0:ℝ) 1, ContinuousOn (fun x => u x y) (Icc 0 1)) :
    ContinuousOn (fun x => ∫ y in (0:ℝ)..1, u x y) (Icc 0 1) := by
  intro x hx
  apply intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => 1)
  · filter_upwards [self_mem_nhdsWithin] with w hw
    rw [uIoc_of_le zero_le_one]
    exact ((s w hw).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [self_mem_nhdsWithin] with w hw
    rw [uIoc_of_le zero_le_one]
    exact Eventually.of_forall fun y hy => by simpa using b w hw y (Ioc_subset_Icc_self hy)
  · exact intervalIntegrable_const
  · rw [uIoc_of_le zero_le_one]
    exact Eventually.of_forall fun y hy => t y (Ioc_subset_Icc_self hy) x hx
noncomputable abbrev SeparateContinuity := @exercise_11_12

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
