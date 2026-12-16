import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Basic

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W} {x : V} {A B : V →L[ℝ] W}

theorem preliminaries_9_10 (g : ℝ → ℝ) (t a : ℝ) :
    HasDerivAt g a t ↔ Tendsto (fun h => (g (t+h) - g t) / h) (𝓝[≠] 0) (𝓝 a) := by
  simp only [hasDerivAt_iff_tendsto_slope_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
noncomputable abbrev ScalarDifferenceQuotient := @preliminaries_9_10

theorem preliminaries_9_10_linear (y : W) :
    ∃! L : ℝ →L[ℝ] W, L 1 = y := by
  refine ⟨(1 : ℝ →L[ℝ] ℝ).smulRight y, by simp, fun L h => ?_⟩
  ext t
  simpa [h] using L.map_smul t (1:ℝ)
noncomputable abbrev LineMaps := @preliminaries_9_10_linear

theorem preliminaries_9_10_vector (g : ℝ → W) (t : ℝ) (y : W) :
    Tendsto (fun h => h⁻¹ • (g (t+h) - g t)) (𝓝[≠] 0) (𝓝 y) ↔
    Tendsto (fun h => ‖g (t+h) - g t - h • y‖ / |h|) (𝓝[≠] 0) (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply tendsto_congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  change h ≠ 0 at hh
  rw [← inv_smul_smul₀ hh y, ← smul_sub, norm_smul, norm_inv, Real.norm_eq_abs, div_eq_inv_mul, inv_smul_smul₀ hh]
noncomputable abbrev VectorDifferenceQuotient := @preliminaries_9_10_vector

theorem definition_9_11 :
    HasFDerivAt f A x ↔
    Tendsto (fun h => ‖f (x+h) - f x - A h‖ / ‖h‖) (𝓝[≠] 0) (𝓝 0) := by
  rw [hasFDerivAt_iff_tendsto, ← map_add_left_nhds_zero x, tendsto_map'_iff]
  simp only [Function.comp_def, add_sub_cancel_left, div_eq_inv_mul]
  let g := fun h => ‖h‖⁻¹ * ‖f (x+h) - f x - A h‖
  have z : g 0 = 0 := by simp [g]
  simpa only [ContinuousAt, z] using (continuousAt_iff_punctured_nhds : ContinuousAt g 0 ↔ Tendsto g (𝓝[≠] 0) (𝓝 (g 0)))
noncomputable abbrev TotalDerivative := @definition_9_11

theorem definition_9_11_open {s : Set V} (hs : IsOpen s) (hx : x ∈ s) (f : V → W) :
    (∀ᶠ h in 𝓝 (0:V), x+h ∈ s) ∧
    (DifferentiableOn ℝ f s ↔ ∀ y ∈ s, DifferentiableAt ℝ f y) := by
  have C : Tendsto (fun h : V => x+h) (𝓝 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (tendsto_id : Tendsto id (𝓝 (0:V)) (𝓝 0))
  exact ⟨C.eventually (hs.mem_nhds hx),
    fun d y hy => (d y hy).differentiableAt (hs.mem_nhds hy),
    fun d y hy => (d y hy).differentiableWithinAt⟩
noncomputable abbrev OpenDifferentiability := @definition_9_11_open

theorem theorem_9_12 (a : Tendsto (fun h => ‖f (x+h) - f x - A h‖ / ‖h‖) (𝓝[≠] 0) (𝓝 0))
    (b : Tendsto (fun h => ‖f (x+h) - f x - B h‖ / ‖h‖) (𝓝[≠] 0) (𝓝 0)) : A = B :=
  (definition_9_11.mpr a).unique (definition_9_11.mpr b)
noncomputable abbrev UniqueTotalDerivative := @theorem_9_12

theorem remark_9_13 : HasFDerivAt f A x ↔ ∃ r : V → W,
    (∀ h, f (x+h) - f x = A h + r h) ∧
    Tendsto (fun h => ‖r h‖ / ‖h‖) (𝓝[≠] 0) (𝓝 0) := by
  rw [definition_9_11]
  constructor
  · exact fun H => ⟨fun h => f (x+h) - f x - A h, fun h => by rw [add_sub_cancel], H⟩
  · rintro ⟨r, e, H⟩
    simp only [e, add_sub_cancel_left]
    exact H
noncomputable abbrev DerivativeRemainder := @remark_9_13

theorem remark_9_13_continuity (h : HasFDerivAt f A x) :
    fderiv ℝ f x = A ∧ ContinuousAt f x := ⟨h.fderiv, h.continuousAt⟩
noncomputable abbrev DifferentialContinuity := @remark_9_13_continuity

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
