import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Degree

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section

open Complex Real
variable {f : ℂ → ℂ}

theorem exercise_8_28 (hf : ContinuousOn f {z | ‖z‖ ≤ 1})
    (h : ∀ z, ‖z‖ ≤ 1 → ‖f z‖ = 1) : ∃ z, ‖z‖ = 1 ∧ f z = -z := by
  by_contra! H
  let R := fun z : ℂ => z / (max 1 ‖z‖ : ℝ)
  have p (z : ℂ) : 0 < max 1 ‖z‖ := by positivity
  have C : Continuous R := continuous_id.div (by fun_prop)
    (fun z => ofReal_ne_zero.mpr (p z).ne')
  have M (z : ℂ) : ‖R z‖ ≤ 1 := by
    unfold R
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (p z).le,
      div_le_iff₀ (p z), one_mul]
    exact le_max_right _ _
  have F := hf.comp_continuous C M
  have N : ∀ z, (f ∘ R) z ≠ 0 := fun z => norm_pos_iff.mp (by
    rw [Function.comp_apply, h _ (M z)]; exact one_pos)
  have Z := exercise_8_27_constant F N 1
  have U (t : ℝ) : ‖helper_orbit 1 t‖ = 1 := by simp [helper_orbit_norm]
  have E (t : ℝ) : R (helper_orbit 1 t) = helper_orbit 1 t := by simp [R, U]
  have W : helper_index 0 (2 * π) (helper_orbit 1) = 1 := by
    change helper_index 0 (2 * π) (fun t => (↑(1:ℝ) : ℂ) * cexp (t * I)) = 1
    simpa using exercise_8_23_winding 1
  have A := helper_index_ratio (f := helper_orbit 1)
    (g := fun t => (f ∘ R) (helper_orbit 1 t)) two_pi_pos.le
    (by unfold helper_orbit; fun_prop) (helper_orbit_end 1)
    (fun t _ => norm_pos_iff.mp (by rw [U]; exact one_pos))
    (F.comp (by unfold helper_orbit; fun_prop : Continuous (helper_orbit 1))).continuousOn
    (by rw [helper_orbit_end]) (by
      intro t _
      rw [Function.comp_apply, E]
      generalize eq : helper_orbit 1 t = z
      have hz : ‖z‖ = 1 := eq ▸ U t
      have nz : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; exact one_pos)
      have S : {f z / z} ⊆ Metric.sphere (0:ℂ) 1 := by
        simp [Metric.mem_sphere, norm_div, h z hz.le, hz]
      apply (Complex.subset_slitPlane_iff_of_subset_sphere S).mpr _ (mem_singleton _)
      simp only [mem_singleton_iff, ofReal_one]
      intro e
      exact H z hz (by simpa using (div_eq_iff nz).mp e.symm))
  rw [Z, W] at A
  exact zero_ne_one A
noncomputable abbrev DiskAntipode := @exercise_8_28

theorem exercise_8_29 (hf : ContinuousOn f {z | ‖z‖ ≤ 1})
    (h : ∀ z, ‖z‖ ≤ 1 → ‖f z‖ ≤ 1) : ∃ z, ‖z‖ ≤ 1 ∧ f z = z := by
  by_contra! H
  let v := fun z => z - f z
  have C : ContinuousOn v {z | ‖z‖ ≤ 1} := continuousOn_id.sub hf
  have p (z : ℂ) (hz : ‖z‖ ≤ 1) : 0 < ‖v z‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (H z hz).symm)
  let g := fun z => v z / (‖v z‖ : ℂ)
  have G : ContinuousOn g {z | ‖z‖ ≤ 1} := C.div (Complex.continuous_ofReal.comp_continuousOn C.norm)
    (fun z hz => ofReal_ne_zero.mpr (p z hz).ne')
  obtain ⟨z, hz, e⟩ := exercise_8_28 G (fun z hz => by
    simp [g, norm_div, div_self (p z hz).ne'])
  have E := (div_eq_iff (ofReal_ne_zero.mpr (p z hz.le).ne')).mp e
  have q : f z = z * ((1 + ‖v z‖ : ℝ) : ℂ) := by
    push_cast
    change z - f z = -z * _ at E
    linear_combination -E
  have m := h z hz.le
  rw [q, norm_mul, hz, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at m
  linarith [p z hz.le]
noncomputable abbrev BrouwerDisk := @exercise_8_29

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
