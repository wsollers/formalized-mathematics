import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Domination
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section
open MeasureTheory
open scoped ComplexConjugate ENNReal NNReal
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℂ}

theorem complex_measurable :
    Measurable f ↔ (Measurable fun x => (f x).re) ∧ Measurable fun x => (f x).im := by
  refine ⟨fun h => ⟨Complex.continuous_re.measurable.comp h,
    Complex.continuous_im.measurable.comp h⟩,fun ⟨r,s⟩ => ?_⟩
  have e : f = fun x => ((f x).re:ℂ) + (f x).im * Complex.I := by
    funext x;exact (Complex.re_add_im _).symm
  rw [e]
  exact (Complex.continuous_ofReal.measurable.comp r).add
    ((Complex.continuous_ofReal.measurable.comp s).mul measurable_const)
noncomputable abbrev ComplexMeasurable := @complex_measurable

theorem complex_measurable_operations (h : Measurable f) (k : Measurable g) :
    Measurable (f + g) ∧ Measurable (f * g) ∧ (Measurable fun x => ‖f x‖) :=
  ⟨h.add k,h.mul k,h.norm⟩
noncomputable abbrev ComplexMeasurableOperations := @complex_measurable_operations

theorem complex_integral (m : Measurable f) :
    (Integrable (fun x => ‖f x‖) μ ↔ Integrable f μ) ∧
    (Integrable f μ ↔ Integrable (fun x => (f x).re) μ ∧ Integrable (fun x => (f x).im) μ) ∧
    (Integrable f μ → (∫ x, f x ∂μ) = ↑(∫ x, (f x).re ∂μ) + ↑(∫ x, (f x).im ∂μ) * Complex.I) := by
  refine ⟨integrable_norm_iff m.aestronglyMeasurable,⟨fun h => ⟨h.re,h.im⟩,?_⟩,fun h => ?_⟩
  · rintro ⟨r,s⟩
    apply (r.abs.add s.abs).mono' m.aestronglyMeasurable
    exact Eventually.of_forall fun x => Complex.norm_le_abs_re_add_abs_im _
  · change _ = ↑(∫ x, RCLike.re (f x) ∂μ) + ↑(∫ x, RCLike.im (f x) ∂μ) * Complex.I
    rw [integral_re h,integral_im h]
    exact (Complex.re_add_im _).symm
noncomputable abbrev ComplexLebesgueIntegral := @complex_integral

theorem complex_extensions (i : Integrable f μ) (j : Integrable g μ) (c : ℂ) :
    Integrable (fun x => c * f x) μ ∧
    (∫ x, c * f x ∂μ) = c * (∫ x, f x ∂μ) ∧ Integrable (f+g) μ ∧
    (∫ x, f x + g x ∂μ) = (∫ x, f x ∂μ) + (∫ x, g x ∂μ) ∧
    (∀ S, IntegrableOn f S μ) ∧ (∀ S, μ S = 0 → (∫ x in S, f x ∂μ) = 0) ∧
    ∀ S : ℕ → Set X, (∀ n, MeasurableSet (S n)) → Pairwise (fun i j => Disjoint (S i) (S j)) →
      HasSum (fun n => ∫ x in S n, f x ∂μ) (∫ x in ⋃ n, S n, f x ∂μ) :=
  ⟨i.const_mul c,integral_const_mul c f,i.add j,integral_add i j,fun _ => i.integrableOn,
    fun _ z => by simp [Measure.restrict_eq_zero.mpr z],
    fun _ m d => hasSum_integral_iUnion m d i.integrableOn⟩
noncomputable abbrev ComplexIntegralLaws := @complex_extensions

theorem complex_modulus (i : Integrable f μ) :
    (∃ c : ℂ, ‖c‖ = 1 ∧ (∫ x, c * f x ∂μ) = (↑‖∫ x, f x ∂μ‖ : ℂ) ∧
      (∫ x, (c * f x).re ∂μ) = ‖∫ x, f x ∂μ‖) ∧
    ‖∫ x, f x ∂μ‖ ≤ ∫ x, ‖f x‖ ∂μ := by
  let z := ∫ x, f x ∂μ
  have aux : ∃ c : ℂ, ‖c‖ = 1 ∧ c * z = ↑‖z‖ := by
    by_cases h : z = 0
    · exact ⟨1,by simp,by simp [h]⟩
    · exact ⟨↑‖z‖ / z,by simp [norm_div,h],div_mul_cancel₀ _ h⟩
  obtain ⟨c,h,t⟩ := aux
  have e : (∫ x, c * f x ∂μ) = (↑‖z‖ : ℂ) := (integral_const_mul c f).trans t
  refine ⟨⟨c,h,e,?_⟩,norm_integral_le_integral_norm _⟩
  change (∫ x, RCLike.re (c * f x) ∂μ) = _
  rw [integral_re (i.const_mul c),e]
  exact Complex.ofReal_re _
noncomputable abbrev IntegralModulus := @complex_modulus

theorem complex_extensions_bound [IsFiniteMeasure μ] (m : Measurable f)
    {M : ℝ} (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ M) : Integrable f μ :=
  (integrable_const M).mono' m.aestronglyMeasurable h
noncomputable abbrev ComplexBoundedIntegral := @complex_extensions_bound

theorem complex_extensions_dominated {v : ℕ → X → ℂ} {b : X → ℝ} (i : Integrable b μ)
    (m : ∀ n, Measurable (v n)) (h : ∀ n, ∀ᵐ x ∂μ, ‖v n x‖ ≤ b x)
    (l : ∀ᵐ x ∂μ, Tendsto (fun n => v n x) atTop (𝓝 (f x))) :
    (∀ n, Integrable (v n) μ) ∧
    Tendsto (fun n => ∫ x, v n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
  ⟨fun n => i.mono' (m n).aestronglyMeasurable (h n),
    tendsto_integral_of_dominated_convergence b (fun n => (m n).aestronglyMeasurable) i h l⟩
noncomputable abbrev ComplexDominatedConvergence := @complex_extensions_dominated

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
