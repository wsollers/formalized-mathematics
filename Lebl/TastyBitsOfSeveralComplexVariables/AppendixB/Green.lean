import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Pompeiu

/-!
# Green's theorem in complex coordinates

The oriented boundary is the cycle described on p. 205. Following Lebl
on p. 206, apply the one-coefficient formula to the first coefficient and
to the conjugate of the second. The cutoff argument in Chapter 0 uses
only the continuous trace and a bound on the interior barred derivative.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
open Chapter00 Chapter04 Set Complex MeasureTheory
open scoped ComplexConjugate

variable {U : Set ℂ} {Γ : Cycle} {f g : ℂ → ℂ}

namespace Green

/-- The exterior derivative of f dz + g d z̄ evaluated on (1,i). -/
def density (f g : ℂ → ℂ) (z : ℂ) :=
  fderiv ℝ f z 1 * I - fderiv ℝ f z I * 1 +
    fderiv ℝ g z 1 * conj I - fderiv ℝ g z I * conj 1

lemma density_eq (f g : ℂ → ℂ) (z : ℂ) :
    density f g z = (-2*I) * (Dz g z - Dbar f z) := by
  simpa only [density,one_re,I_im,I_re,one_im,ofReal_one,ofReal_zero,
    one_mul,zero_mul,sub_zero,mul_one] using theorem_B_2_density f g z 1 I

lemma splitBoundary (boundary : PositiveBoundary U Γ)
    (first : ContinuousOn f (closure U)) (second : ContinuousOn g (closure U)) :
    ∑ j, IntegrateComplexForm (Γ.path j) f g =
      (Contour.ofCycle Γ).J f + conj ((Contour.ofCycle Γ).J (fun z => conj (g z))) := by
  have along (j) : Trace (Γ.path j) ⊆ closure U := by
    intro z hz
    apply frontier_subset_closure
    rw [← boundary.trace]
    exact mem_iUnion.mpr ⟨j,hz⟩
  simp only [fun j => p206_l42 (Γ.path j) f g (first.mono (along j)) (second.mono (along j)),
    Finset.sum_add_distrib,Contour.ofCycle,map_sum]

-- Keep integrability with the identity so that we can add the densities.
lemma oneCoefficient (opened : IsOpen U) (bounded : Bornology.IsBounded U)
    (boundary : PositiveBoundary U Γ)
    (continuous : ContinuousOn f (closure U)) (regular : ContDiffOn ℝ 1 f U)
    {B : ℝ} (partials : ∀ w ∈ U, ‖fderiv ℝ f w 1‖ ≤ B ∧ ‖fderiv ℝ f w I‖ ≤ B) :
    IntegrableOn (fun w => 2*I * Dbar f w) U ∧
      (Contour.ofCycle Γ).J f = ∫ w in U, 2*I * Dbar f w := by
  have bound := Pompeiu.barBound partials
  have finite : IntegrableOn (Dbar f) U := by
    refine IntegrableOn.of_bound bounded.measure_lt_top
      ((Pompeiu.continuousBar opened regular).aestronglyMeasurable opened.measurableSet) B ?_
    filter_upwards [ae_restrict_mem opened.measurableSet] with w hw
    exact bound w hw
  refine ⟨finite.const_mul _,?_⟩
  rw [integral_const_mul]
  exact Pompeiu.boundaryGreen opened bounded boundary continuous regular bound finite

lemma conjugateCoefficient (opened : IsOpen U) (bounded : Bornology.IsBounded U)
    (boundary : PositiveBoundary U Γ)
    (continuous : ContinuousOn g (closure U)) (regular : ContDiffOn ℝ 1 g U)
    {B : ℝ} (partials : ∀ w ∈ U, ‖fderiv ℝ g w 1‖ ≤ B ∧ ‖fderiv ℝ g w I‖ ≤ B) :
    IntegrableOn (fun w => -2*I * Dz g w) U ∧
      conj ((Contour.ofCycle Γ).J (fun w => conj (g w))) = ∫ w in U, -2*I * Dz g w := by
  let h := fun w => conj (g w)
  have cont : ContinuousOn h (closure U) := continuous_conj.comp_continuousOn continuous
  have smooth : ContDiffOn ℝ 1 h U :=
    conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn regular
  have diff (w) (hw : w ∈ U) : DifferentiableAt ℝ g w :=
    (regular.differentiableOn one_ne_zero).differentiableAt (opened.mem_nhds hw)
  have estimate (w) (hw : w ∈ U) :
      ‖fderiv ℝ h w 1‖ ≤ B ∧ ‖fderiv ℝ h w I‖ ≤ B := by
    have derivative : fderiv ℝ h w =
        conjCLE.toContinuousLinearMap.comp (fderiv ℝ g w) :=
      (conjCLE.toContinuousLinearMap.hasFDerivAt.comp w (diff w hw).hasFDerivAt).fderiv
    simpa [derivative] using partials w hw
  obtain ⟨finite,identity⟩ := oneCoefficient opened bounded boundary cont smooth estimate
  have same : EqOn (fun w => conj (2*I * Dbar h w)) (fun w => -2*I * Dz g w) U :=
    fun w hw => p206_l42_area (diff w hw)
  have conjugated : IntegrableOn (fun w => conj (2*I * Dbar h w)) U :=
    conjCLE.toContinuousLinearMap.integrable_comp finite
  refine ⟨conjugated.congr_fun same opened.measurableSet,?_⟩
  change conj ((Contour.ofCycle Γ).J h) = _
  rw [identity,← integral_conj]
  exact setIntegral_congr_fun opened.measurableSet same

end Green

theorem theorem_B_2 (opened : IsOpen U) (bounded : Bornology.IsBounded U)
    (boundary : PositiveBoundary U Γ)
    (first : ContinuousOn f (closure U)) (second : ContinuousOn g (closure U))
    (smoothFirst : ContDiffOn ℝ 1 f U) (smoothSecond : ContDiffOn ℝ 1 g U)
    {M N : ℝ} (firstBound : ∀ z ∈ U, ‖fderiv ℝ f z 1‖ ≤ M ∧ ‖fderiv ℝ f z I‖ ≤ M)
    (secondBound : ∀ z ∈ U, ‖fderiv ℝ g z 1‖ ≤ N ∧ ‖fderiv ℝ g z I‖ ≤ N) :
    (∑ j, IntegrateComplexForm (Γ.path j) f g) = (∫ z in U, Green.density f g z) ∧
      (∫ z in U, Green.density f g z) = (-2*I) * ∫ z in U, Dz g z - Dbar f z := by
  obtain ⟨finiteFirst,unbarred⟩ :=
    Green.oneCoefficient opened bounded boundary first smoothFirst firstBound
  obtain ⟨finiteSecond,barred⟩ :=
    Green.conjugateCoefficient opened bounded boundary second smoothSecond secondBound
  constructor
  · rw [Green.splitBoundary boundary first second,unbarred,barred,
      ← integral_add finiteFirst finiteSecond]
    apply setIntegral_congr_fun opened.measurableSet
    intro z _
    rw [Green.density_eq]
    ring
  simp only [Green.density_eq,integral_const_mul]

abbrev PlaneGreenFormula := @theorem_B_2

-- Holomorphy makes the barred derivative zero in U. This supplies
-- the bound used by the cutoff argument even if f' grows at the boundary.
theorem theorem_B_3 (opened : IsOpen U) (bounded : Bornology.IsBounded U)
    (boundary : PositiveBoundary U Γ) (holomorphic : DiffContOnCl ℂ f U) :
    (Contour.ofCycle Γ).J f = 0 := by
  have regular : ContDiffOn ℝ 1 f U :=
    (holomorphic.differentiableOn.contDiffOn (n := 1) opened).restrict_scalars ℝ
  have vanishing : EqOn (Dbar f) 0 U := fun w hw =>
    bar_zero (holomorphic.differentiableOn.differentiableAt (opened.mem_nhds hw))
  have bound (w) (hw : w ∈ U) : ‖Dbar f w‖ ≤ 0 := by simp [vanishing hw]
  have finite : IntegrableOn (Dbar f) U :=
    (integrableOn_zero (s := U)).congr_fun vanishing.symm opened.measurableSet
  rw [Pompeiu.boundaryGreen opened bounded boundary holomorphic.continuousOn regular bound finite,
    setIntegral_congr_fun opened.measurableSet vanishing]
  simp

abbrev CauchyOnPositiveBoundary := @theorem_B_3

-- Apply Cauchy's theorem to the divided difference as in p. 206.
-- The index of the whole cycle, including any inner boundaries, is one.
theorem theorem_B_1 (opened : IsOpen U) (bounded : Bornology.IsBounded U)
    (boundary : PositiveBoundary U Γ) (holomorphic : DiffContOnCl ℂ f U)
    {z : ℂ} (inside : z ∈ U) :
    f z = period⁻¹ * (Contour.ofCycle Γ).J (fun w => f w / (w-z)) := by
  have unitIndex (w) (hw : w ∈ U) : (Contour.ofCycle Γ).index w = 1 :=
    (Contour.index_cycle Γ w).trans (boundary.inside w hw)
  have vanishes (g : ℂ → ℂ) (regular : DiffContOnCl ℂ g U) : (Contour.ofCycle Γ).J g = 0 :=
    theorem_B_3 opened bounded boundary regular
  exact (p206_l43 (Contour.ofCycle Γ) opened boundary.trace.subset unitIndex).mp
    vanishes f holomorphic z inside

abbrev CauchyFormulaOnPositiveBoundary := @theorem_B_1

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
