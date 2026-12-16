import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Domination
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.MovingPeak

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section

open MeasureTheory Set
open scoped ENNReal Function
variable {X : Type*}
open scoped NNReal
variable [MeasurableSpace X] {μ : Measure X} {f g : X → EReal}

def exercise_11_6_function (n : ℕ) :=
  (Icc (-(n:ℝ)) n).indicator (fun _ => (n:ℝ)⁻¹)
noncomputable abbrev SpreadingFunction := @exercise_11_6_function

theorem exercise_11_6 :
    TendstoUniformly exercise_11_6_function 0 atTop ∧
    (∀ n : ℕ, 0 < n → (∫ x, exercise_11_6_function n x) = 2) ∧
    ¬ ∃ g : ℝ → ℝ, Integrable g ∧ ∀ n, ∀ᵐ x, ‖exercise_11_6_function n x‖ ≤ g x := by
  have t : TendstoUniformly exercise_11_6_function 0 atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε p
    filter_upwards [tendsto_inv_atTop_nhds_zero_nat.eventually (gt_mem_nhds p)] with n h x
    rw [Pi.zero_apply,dist_zero_left,Real.norm_eq_abs]
    unfold exercise_11_6_function
    by_cases k : x ∈ Icc (-(n:ℝ)) n
    · rwa [indicator_of_mem k,abs_of_nonneg (by positivity)]
    · simp [k,p]
  have i (n : ℕ) (h : 0 < n) : (∫ x, exercise_11_6_function n x) = 2 := by
    unfold exercise_11_6_function
    rw [integral_indicator_const _ measurableSet_Icc,Real.volume_real_Icc_of_le (by linarith),
      smul_eq_mul]
    field_simp
    ring
  refine ⟨t,i,?_⟩
  rintro ⟨g,h,k⟩
  have u := tendsto_integral_of_dominated_convergence g
    (fun n => (show Measurable (exercise_11_6_function n) from
      measurable_const.indicator measurableSet_Icc).aestronglyMeasurable)
    h k (Eventually.of_forall t.tendsto_at)
  have e := tendsto_nhds_unique u (tendsto_const_nhds.congr'
    ((eventually_gt_atTop 0).mono fun n hn => (i n hn).symm))
  norm_num at e
noncomputable abbrev SpreadingMass := @exercise_11_6

theorem exercise_11_6_finite [IsFiniteMeasure μ] {v : ℕ → X → ℝ} {u : X → ℝ}
    (m : ∀ n, Measurable (v n)) (h : ∀ n, ∃ c, ∀ x, ‖v n x‖ < c)
    (t : TendstoUniformly v u atTop) :
    (∃ g : X → ℝ, Integrable g μ ∧ ∀ n x, ‖v n x‖ ≤ g x) ∧
      Tendsto (fun n => ∫ x, v n x ∂μ) atTop (𝓝 (∫ x, u x ∂μ)) := by
  obtain ⟨c,b⟩ := Chapter07.uniform_boundedness h t
  exact ⟨⟨_,integrable_const c,fun n x => (b n x).le⟩,
    tendsto_integral_of_dominated_convergence _ (fun n => (m n).aestronglyMeasurable)
      (integrable_const c) (fun n => Eventually.of_forall fun x => (b n x).le)
      (Eventually.of_forall t.tendsto_at)⟩
noncomputable abbrev UniformFiniteMeasure := @exercise_11_6_finite

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
