import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.TrigPolynomials
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Orthonormal

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {v : ι → E}

def definition_8_10 (v : ι → E) := ∀ i j, i ≠ j → inner ℂ (v i) (v j) = 0
noncomputable abbrev OrthogonalSystem := @definition_8_10

theorem definition_8_10_normal : Orthonormal ℂ v ↔
    OrthogonalSystem v ∧ ∀ i, ‖v i‖ = 1 := by
  constructor
  · intro h
    exact ⟨fun i j e => h.2 e,h.1⟩
  rintro ⟨h,p⟩
  exact ⟨p,fun i j e => h i j e⟩
noncomputable abbrev OrthonormalSystem := @definition_8_10_normal

def definition_8_10_coeff (v : ι → E) (f : E) (i : ι) := inner ℂ (v i) f
noncomputable abbrev RelativeCoefficient := @definition_8_10_coeff

theorem definition_8_10_integral {a b : ℝ}
    (v f : Lp ℂ 2 (volume.restrict (Icc a b))) :
    inner ℂ v f = ∫ x in Icc a b, f x * conj (v x) := by
  rw [MeasureTheory.L2.inner_def]
  simp only [RCLike.inner_apply]
noncomputable abbrev IntervalCoefficient := @definition_8_10_integral

def definition_8_10_sum (v : ι → E) (f : E) (s : Finset ι) :=
  ∑ i ∈ s, RelativeCoefficient v f i • v i
noncomputable abbrev OrthogonalPartialSum := @definition_8_10_sum

theorem theorem_8_11_identity (H : Orthonormal ℂ v) (f : E) (s : Finset ι) (a : ι → ℂ) :
    ‖f - ∑ i ∈ s, a i • v i‖^2 = ‖f - OrthogonalPartialSum v f s‖^2 +
      ‖OrthogonalPartialSum v f s - ∑ i ∈ s, a i • v i‖^2 := by
  let p := OrthogonalPartialSum v f s
  have Z (b : ι → ℂ) : inner ℂ (∑ i ∈ s, b i • v i) (f-p) = 0 := by
    rw [sum_inner]
    refine Finset.sum_eq_zero fun i hi => ?_
    unfold p OrthogonalPartialSum definition_8_10_sum
    rw [inner_smul_left,inner_sub_right,H.inner_right_sum (RelativeCoefficient v f) hi]
    simp [RelativeCoefficient,definition_8_10_coeff]
  have Q : inner ℂ (p - ∑ i ∈ s, a i • v i) (f-p) = 0 := by
    rw [inner_sub_left,Z a,sub_zero]; exact Z _
  have A := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ Q
  simp only [← sq] at A
  rw [add_comm (p - _),sub_add_sub_cancel,add_comm (‖p - _‖^2)] at A
  exact A
noncomputable abbrev OrthogonalErrorIdentity := @theorem_8_11_identity

theorem theorem_8_11 (H : Orthonormal ℂ v) (f : E) (s : Finset ι) (a : ι → ℂ) :
    ‖f - OrthogonalPartialSum v f s‖^2 ≤ ‖f - ∑ i ∈ s, a i • v i‖^2 ∧
    (‖f - OrthogonalPartialSum v f s‖^2 = ‖f - ∑ i ∈ s, a i • v i‖^2 ↔
      ∀ i ∈ s, a i = RelativeCoefficient v f i) := by
  rw [theorem_8_11_identity H]
  refine ⟨le_add_of_nonneg_right (sq_nonneg _),?_⟩
  rw [eq_comm,add_eq_left,sq_eq_zero_iff,norm_eq_zero,sub_eq_zero]
  constructor
  · intro h i hi
    rw [← H.inner_right_sum a hi,← h]
    exact H.inner_right_sum _ hi
  exact fun h => Finset.sum_congr rfl (fun i hi => by rw [h i hi])
noncomputable abbrev BestMeanSquareApproximation := @theorem_8_11

theorem theorem_8_11_finite (H : Orthonormal ℂ v) (f : E) (s : Finset ι) :
    ‖OrthogonalPartialSum v f s‖^2 = ∑ i ∈ s, ‖RelativeCoefficient v f i‖^2 ∧
    ∑ i ∈ s, ‖RelativeCoefficient v f i‖^2 ≤ ‖f‖^2 := by
  refine ⟨?_,H.sum_inner_products_le f⟩
  have Q := H.inner_sum (RelativeCoefficient v f) (RelativeCoefficient v f) s
  simpa [inner_self_eq_norm_sq_to_K,Complex.conj_mul',Complex.normSq_eq_norm_sq,sq,
    OrthogonalPartialSum,definition_8_10_sum] using congrArg Complex.re Q
noncomputable abbrev FiniteBesselInequality := @theorem_8_11_finite

theorem theorem_8_12 {u : ℕ → E} (H : Orthonormal ℂ u) (f : E) :
    Summable (fun i => ‖RelativeCoefficient u f i‖^2) ∧
    (∑' i, ‖RelativeCoefficient u f i‖^2) ≤ ‖f‖^2 ∧
    Tendsto (RelativeCoefficient u f) atTop (𝓝 0) := by
  refine ⟨H.inner_products_summable f,H.tsum_inner_products_le f,?_⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [RelativeCoefficient,definition_8_10_coeff] using
    (H.inner_products_summable f).tendsto_atTop_zero.sqrt
noncomputable abbrev BesselInequality := @theorem_8_12
end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
