import Bruckner.ElementaryRealAnalysis.Chapter12.VectorChain
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-! §12.8.4. The signed Jacobian and the unsigned volume magnification
are different. Even with positive determinant, a derivative at a single
point does not control the volume of nearby images. For strict derivatives
the ratio limit holds for arbitrary shrinking sets of positive finite volume. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Set Metric Filter MeasureTheory Asymptotics
open scoped Matrix Topology ENNReal NNReal

variable {n : ℕ}

theorem p806_l69 {f : Rn n → Rn n} {x : Rn n} (hf : DifferentiableAt ℝ f x) :
    (fderiv ℝ f x).det = (Jacobian f x).det := by
  rw [p801_l19 hf, LinearMap.det_toContinuousLinearMap]
  exact LinearMap.det_toLpLin 2 _

abbrev JacobianDeterminantIsTheSignedDeterminantOfTheDerivative := @p806_l69

abbrev p806_l72 (a b : ℝ) : Rn 2 →L[ℝ] Rn 2 :=
  (Matrix.toEuclideanLin !![a, 0; 0, b]).toContinuousLinearMap

abbrev DiagonalPlanarStretch := p806_l72

theorem p806_l74 (a b : ℝ) (z : Rn 2) :
    DiagonalPlanarStretch a b z = !₂[a * z 0, b * z 1] := by
  ext i
  change (∑ j : Fin 2, (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℝ) i j * z j) =
    (![a * z 0, b * z 1] : Fin 2 → ℝ) i
  fin_cases i <;> simp [Fin.sum_univ_two]

abbrev StretchActsSeparatelyOnBothCoordinates := p806_l74

theorem p807_l04 (a b : ℝ) (x : Rn 2) :
    HasFDerivAt (DiagonalPlanarStretch a b) (DiagonalPlanarStretch a b) x ∧
    Jacobian (DiagonalPlanarStretch a b) x = !![a, 0; 0, b] := by
  refine ⟨(DiagonalPlanarStretch a b).hasFDerivAt, ?_⟩
  ext i j
  rw [jacobian_apply_axis (DiagonalPlanarStretch a b).differentiableAt,
    (DiagonalPlanarStretch a b).fderiv, p806_l74]
  fin_cases i <;> fin_cases j <;>
    simp [Axis, p713_l04, EuclideanSpace.single_apply, PiLp.toLp_apply]

abbrev ALinearStretchHasConstantDiagonalJacobian := p807_l04

theorem p807_l22 :
    DiagonalPlanarStretch 2 3 '' {z : Rn 2 | z 0 ∈ Icc 0 1 ∧ z 1 ∈ Icc 0 1} =
      {z : Rn 2 | z 0 ∈ Icc 0 2 ∧ z 1 ∈ Icc 0 3} := by
  ext z
  constructor
  · rintro ⟨w, ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩, rfl⟩
    rw [p806_l74]
    change (0 ≤ 2 * w 0 ∧ 2 * w 0 ≤ 2) ∧ (0 ≤ 3 * w 1 ∧ 3 * w 1 ≤ 3)
    constructor <;> constructor <;> linarith
  · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
    refine ⟨!₂[z 0 / 2, z 1 / 3], ?_, ?_⟩
    · change (0 ≤ z 0 / 2 ∧ z 0 / 2 ≤ 1) ∧ (0 ≤ z 1 / 3 ∧ z 1 / 3 ≤ 1)
      constructor <;> constructor <;> linarith
    · rw [p806_l74]
      ext i
      fin_cases i
      · change 2 * (z 0 / 2) = z 0
        ring
      · change 3 * (z 1 / 3) = z 1
        ring

abbrev TheUnitSquareMapsOntoTheTwoByThreeRectangle := p807_l22

theorem p807_l28 (a b : ℝ) (x : Rn 2) :
    (Jacobian (DiagonalPlanarStretch a b) x).det = a * b := by
  rw [(p807_l04 a b x).2, Matrix.det_fin_two_of]
  ring

abbrev SignedDeterminantOfTheDiagonalStretch := p807_l28

theorem p807_l24_corrected (a b : ℝ) (S : Set (Rn 2)) :
    volume (DiagonalPlanarStretch a b '' S) = ENNReal.ofReal |a * b| * volume S ∧
    (volume S ≠ 0 → volume S ≠ ∞ →
      (volume (DiagonalPlanarStretch a b '' S) / volume S).toReal = |a * b|) := by
  have hd : (DiagonalPlanarStretch a b).det = a * b := by
    simpa only [(DiagonalPlanarStretch a b).fderiv] using
      (p806_l69 (x := 0) (DiagonalPlanarStretch a b).differentiableAt).trans (p807_l28 a b 0)
  have he : volume (DiagonalPlanarStretch a b '' S) = ENNReal.ofReal |a * b| * volume S := by
    rw [Measure.addHaar_image_continuousLinearMap]
    change ENNReal.ofReal |(DiagonalPlanarStretch a b).det| * volume S = _
    rw [hd]
  refine ⟨he, fun h₀ hfin => ?_⟩
  rw [he, ENNReal.mul_div_cancel_right h₀ hfin, ENNReal.toReal_ofReal (abs_nonneg _)]

abbrev UnsignedAreaFactorAndItsPositiveFiniteRatio := p807_l24_corrected

theorem p807_l27 {a b : ℝ} (hab : 0 ≤ a * b) {S : Set (Rn 2)}
    (h₀ : volume S ≠ 0) (hfin : volume S ≠ ∞) :
    (volume (DiagonalPlanarStretch a b '' S) / volume S).toReal = a * b :=
  ((p807_l24_corrected a b S).2 h₀ hfin).trans (abs_of_nonneg hab)

abbrev NonnegativeDeterminantGivesThePrintedAreaRatio := @p807_l27

theorem p807_l24_counterexample :
    let S := ball (0 : Rn 2) 1
    0 < volume S ∧ volume S ≠ ∞ ∧
    (volume (DiagonalPlanarStretch (-1) 1 '' S) / volume S).toReal = 1 ∧
    (Jacobian (DiagonalPlanarStretch (-1) 1) 0).det = -1 := by
  have hp := Metric.measure_ball_pos volume (0 : Rn 2) zero_lt_one
  refine ⟨hp, measure_ball_ne_top, ?_, ?_⟩
  · simpa using (p807_l24_corrected (-1) 1 (ball (0 : Rn 2) 1)).2 hp.ne' measure_ball_ne_top
  · rw [p807_l28, mul_one]

abbrev ReflectionPreservesAreaAndReversesOrientation := p807_l24_counterexample

/-- Round each nonzero point to a countable dense set with quadratic
accuracy. All images are null, although the derivative at zero is identity. -/
theorem p807_l44_counterexample :
    ∃ f : Rn 2 → Rn 2, HasFDerivAt f (ContinuousLinearMap.id ℝ (Rn 2)) 0 ∧
      Jacobian f 0 = !![1, 0; 0, 1] ∧ (∀ S : Set (Rn 2), volume (f '' S) = 0) ∧
      ¬ Tendsto (fun r : ℝ => volume (f '' ball 0 r) / volume (ball (0 : Rn 2) r))
        (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨S, hS, hden⟩ := TopologicalSpace.exists_countable_dense (Rn 2)
  have hchoice : ∀ x : Rn 2, ∃ y ∈ insert (0 : Rn 2) S, ‖y - x‖ ≤ ‖x‖ * ‖x‖ := by
    intro x
    by_cases hx : x = 0
    · exact ⟨0, by simp, by simp [hx]⟩
    have hp := norm_pos_iff.mpr hx
    obtain ⟨y, hy, hys⟩ := Metric.dense_iff.mp hden x _ (mul_pos hp hp)
    exact ⟨y, mem_insert_of_mem _ hys, by simpa only [dist_eq_norm] using (mem_ball.mp hy).le⟩
  choose f hmem herr using hchoice
  have hzero : f 0 = 0 := norm_le_zero_iff.mp (by simpa using herr 0)
  have hf : HasFDerivAt f (ContinuousLinearMap.id ℝ (Rn 2)) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
    intro ε hε
    filter_upwards [ball_mem_nhds (0 : Rn 2) hε] with x hx
    have hx' : ‖x‖ < ε := by simpa only [dist_zero_right] using mem_ball.mp hx
    simpa only [zero_add, hzero, sub_zero, ContinuousLinearMap.id_apply] using
      (herr x).trans (mul_le_mul_of_nonneg_right hx'.le (norm_nonneg x))
  have hnull (J : Set (Rn 2)) : volume (f '' J) = 0 := by
    refine measure_mono_null ?_ ((hS.insert 0).measure_zero volume)
    rintro _ ⟨z, _, rfl⟩
    exact hmem z
  refine ⟨f, hf, ?_, hnull, ?_⟩
  · ext i j
    rw [jacobian_apply_axis hf.differentiableAt, hf.fderiv, ContinuousLinearMap.id_apply]
    fin_cases i <;> fin_cases j <;> simp [Axis, p713_l04, EuclideanSpace.single_apply]
  · intro ht
    have hz : Tendsto (fun r : ℝ => volume (f '' ball 0 r) / volume (ball (0 : Rn 2) r))
        (𝓝[>] 0) (𝓝 0) := by
      simp only [hnull, ENNReal.zero_div]
      exact tendsto_const_nhds
    exact zero_ne_one (tendsto_nhds_unique hz ht)

abbrev IdentityDerivativeCanHaveOnlyNullImages := p807_l44_counterexample

section LocalVolume

variable {ι : Type*} {l : Filter ι} {J : ι → Set (Rn n)}
  {f g : Rn n → Rn n} {x : Rn n} {A B : Rn n →L[ℝ] Rn n}

theorem p807_l61_corrected (hf : HasStrictFDerivAt f A x)
    (hJ : ∀ U ∈ 𝓝 x, ∀ᶠ i in l, J i ⊆ U)
    (hvol : ∀ᶠ i in l, volume (J i) ≠ 0 ∧ volume (J i) ≠ ∞) :
    Tendsto (fun i => volume (f '' J i) / volume (J i)) l
      (𝓝 (ENNReal.ofReal |(Jacobian f x).det|)) := by
  have hd : (Jacobian f x).det = A.det := by
    rw [← p806_l69 hf.differentiableAt, hf.hasFDerivAt.fderiv]
  rw [hd]
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨m, ham, hm⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ha
    obtain ⟨δ, hb, hδ⟩ :=
      ((mul_le_addHaar_image_of_lt_det volume A hm).and self_mem_nhdsWithin).exists
    obtain ⟨U, hU, hu⟩ := hf.approximates_deriv_on_nhds (c := δ) (Or.inr hδ)
    filter_upwards [hJ U hU, hvol] with i hi hv
    exact ham.trans_le ((ENNReal.le_div_iff_mul_le (Or.inl hv.1) (Or.inl hv.2)).mpr
      (hb (J i) f (hu.mono_set hi)))
  · intro a ha
    obtain ⟨m, hm, hma⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ha
    obtain ⟨δ, hb, hδ⟩ :=
      ((addHaar_image_le_mul_of_det_lt volume A hm).and self_mem_nhdsWithin).exists
    obtain ⟨U, hU, hu⟩ := hf.approximates_deriv_on_nhds (c := δ) (Or.inr hδ)
    filter_upwards [hJ U hU, hvol] with i hi hv
    exact lt_of_le_of_lt ((ENNReal.div_le_iff hv.1 hv.2).mpr (hb (J i) f (hu.mono_set hi))) hma

abbrev StrictDerivativeGivesTheLocalVolumeRatio := @p807_l61_corrected

theorem p807_l44_corrected {f : Rn 2 → Rn 2} {x : Rn 2} {a b : ℝ}
    {J : ι → Set (Rn 2)} (hf : HasStrictFDerivAt f (DiagonalPlanarStretch a b) x)
    (hJ : ∀ U ∈ 𝓝 x, ∀ᶠ i in l, J i ⊆ U)
    (hvol : ∀ᶠ i in l, volume (J i) ≠ 0 ∧ volume (J i) ≠ ∞) :
    Tendsto (fun i => volume (f '' J i) / volume (J i)) l (𝓝 (ENNReal.ofReal |a * b|)) := by
  have h := p807_l61_corrected hf hJ hvol
  have he : (Jacobian f x).det = a * b := by
    rw [← p806_l69 hf.differentiableAt, hf.hasFDerivAt.fderiv,
      ← p807_l28 a b x, ← p806_l69 (DiagonalPlanarStretch a b).differentiableAt,
      (DiagonalPlanarStretch a b).fderiv]
  rwa [he] at h

abbrev LocalAreaRatioForAStrictDiagonalDerivative := @p807_l44_corrected

theorem p807_l64 (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) :
    (Jacobian (g ∘ f) x).det = (Jacobian g (f x)).det * (Jacobian f x).det ∧
    |(Jacobian (g ∘ f) x).det| = |(Jacobian g (f x)).det| * |(Jacobian f x).det| := by
  rw [p806_l66 hf hg, Matrix.det_mul, abs_mul]
  exact ⟨rfl, rfl⟩

abbrev SignedAndUnsignedJacobianFactorsMultiply := @p807_l64

theorem p807_l64_corrected (hf : HasStrictFDerivAt f A x) (hg : HasStrictFDerivAt g B (f x))
    (hJ : ∀ U ∈ 𝓝 x, ∀ᶠ i in l, J i ⊆ U)
    (hvol : ∀ᶠ i in l, volume (J i) ≠ 0 ∧ volume (J i) ≠ ∞) :
    Tendsto (fun i => volume ((g ∘ f) '' J i) / volume (J i)) l
      (𝓝 (ENNReal.ofReal (|(Jacobian g (f x)).det| * |(Jacobian f x).det|))) := by
  rw [← (p807_l64 hf.differentiableAt hg.differentiableAt).2]
  exact p807_l61_corrected (f := g ∘ f) (hg.comp x hf) hJ hvol

abbrev LocalVolumeFactorOfAStrictComposition := @p807_l64_corrected

end LocalVolume
end Bruckner.ElementaryRealAnalysis.Chapter12
