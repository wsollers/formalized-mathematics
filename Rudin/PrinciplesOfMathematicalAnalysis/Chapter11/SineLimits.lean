import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Moments
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Exercises01

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section
open MeasureTheory Chapter08 Real
open scoped ComplexConjugate InnerProductSpace
local notation "M" => volume.restrict (Icc (-π) π)
local notation "H" => Lp ℂ 2 M
local notation "N" => definition_11_34_norm
variable {f g : ℝ → ℂ}
variable {A : Set ℝ} {n : ℕ → ℤ}

theorem exercise_11_16 (h : Function.Injective n) :
    volume {x ∈ Ioo (-π) π | ∃ y : ℝ, Tendsto (fun k => sin (n k*x)) atTop (𝓝 y)} = 0 := by
  let v := fun k (x : ℝ) => sin (n k * x)
  let B := {x ∈ Ioo (-π) π | ∃ y : ℝ, Tendsto (fun k => v k x) atTop (𝓝 y)}
  have m (k) : Measurable (v k) := by unfold v; fun_prop
  have b : MeasurableSet B := measurableSet_Ioo.inter (exercise_11_3 m)
  have a : B ⊆ Icc (-π) π := fun _ t => Ioo_subset_Icc_self t.1
  have z := lt_of_le_of_lt (measure_mono (μ := volume) a) measure_Icc_lt_top
  haveI : IsFiniteMeasure (volume.restrict B) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  let u := fun x => limUnder atTop (fun k => v k x)
  have l : ∀ᵐ x ∂volume.restrict B, Tendsto (fun k => v k x) atTop (𝓝 (u x)) := by
    filter_upwards [ae_restrict_mem b] with x hx
    exact tendsto_nhds_limUnder hx.2
  have i : IntegrableOn u B := by
    apply (integrable_const (1:ℝ)).mono'
      (aemeasurable_of_tendsto_metrizable_ae' (fun k => (m k).aemeasurable) l).aestronglyMeasurable
    filter_upwards [l] with x t
    exact le_of_tendsto t.norm (Eventually.of_forall fun k => by
      rw [Real.norm_eq_abs];exact abs_sin_le_one _)
  have e : u =ᵐ[volume.restrict B] 0 := by
    apply Integrable.ae_eq_zero_of_forall_setIntegral_eq_zero i
    intro S mS _
    have t := tendsto_integral_of_dominated_convergence (μ := (volume.restrict B).restrict S)
      (fun _ => (1:ℝ)) (fun k => (m k).aestronglyMeasurable) (integrable_const _)
      (fun k => Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact abs_sin_le_one _)
      (ae_restrict_of_ae l)
    rw [Measure.restrict_restrict mS] at t ⊢
    exact tendsto_nhds_unique t (exercise_11_16_first h (mS.inter b)
      (inter_subset_right.trans a)).1
  have q := tendsto_integral_of_dominated_convergence (μ := volume.restrict B)
    (f := fun _ => (0:ℝ)) (fun _ => (1:ℝ))
    (fun k => ((m k).pow_const 2).aestronglyMeasurable) (integrable_const _)
    (fun k => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact sin_sq_le_one _) (by
        filter_upwards [l,e] with x t p
        simpa [p] using t.pow 2)
  have r := tendsto_nhds_unique (exercise_11_16_second h b a) (q.const_mul 2)
  change volume B = 0
  simpa [measureReal_def,ENNReal.toReal_eq_zero_iff,z.ne] using r
noncomputable abbrev SineConvergenceNull := @exercise_11_16

theorem helper_few_sines (m : MeasurableSet A) (a : A ⊆ Ioo (-π) π) (p : volume A ≠ 0)
    {δ : ℝ} (d : 0 < δ) : {j : ℤ | ∀ x ∈ A, δ ≤ sin (j*x)}.Finite := by
  by_contra h
  let s := Set.Infinite.natEmbedding _ h
  let v := fun k => (s k).val
  have j : Function.Injective v := fun _ _ e => s.injective (Subtype.ext e)
  have b := a.trans Ioo_subset_Icc_self
  have z := lt_of_le_of_lt (measure_mono (μ := volume) b) measure_Icc_lt_top
  haveI : IsFiniteMeasure (volume.restrict A) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have l : volume.real A * δ ≤ 0 := by
    apply ge_of_tendsto (exercise_11_16_first j m b).1
    apply Eventually.of_forall
    intro k
    have i : IntegrableOn (fun x : ℝ => sin (v k*x)) A :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set b
    rw [← smul_eq_mul,← setIntegral_const]
    exact integral_mono_ae (integrable_const _) i
      ((ae_restrict_mem m).mono fun x hx => (s k).property x hx)
  exact (mul_pos (ENNReal.toReal_pos p z.ne) d).not_ge l
noncomputable abbrev FewSinesMeasurable := @helper_few_sines

theorem exercise_11_17 (a : A ⊆ Ioo (-π) π) (p : volume A ≠ 0)
    {δ : ℝ} (d : 0 < δ) : {j : ℤ | ∀ x ∈ A, δ ≤ sin (j*x)}.Finite := by
  let S := {j : ℤ | ∀ x ∈ A, δ ≤ sin (j*x)}
  let B := Ioo (-π) π ∩ ⋂ j : S, {x : ℝ | δ ≤ sin (j.val*x)}
  have m : MeasurableSet B := measurableSet_Ioo.inter (MeasurableSet.iInter fun j =>
    (isClosed_le continuous_const (by fun_prop)).measurableSet)
  have l : A ⊆ B := fun x hx => ⟨a hx,mem_iInter.mpr fun j => j.property x hx⟩
  apply (helper_few_sines m inter_subset_left (fun h => p (measure_mono_null l h)) d).subset
  exact fun j hj x hx => mem_iInter.mp hx.2 ⟨j,hj⟩
noncomputable abbrev FewPositiveSines := @exercise_11_17

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
