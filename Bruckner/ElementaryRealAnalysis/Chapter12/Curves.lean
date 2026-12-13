import Bruckner.ElementaryRealAnalysis.Chapter11.ContinuityCounterexamples
import Bruckner.ElementaryRealAnalysis.Chapter11.NormsAlternatives
import Bruckner.ElementaryRealAnalysis.Chapter12.Partials
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! §12.7, (94)–(97). The parameter varies in the original interval, including
at its endpoints. The target carries its Euclidean norm; the displayed errors
use the sum norm. The signed denominator in (95) and (96) is intentional. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter Set
open scoped Topology

variable {m : ℕ} {f : ℝ → Rn m} {T : ℝ →L[ℝ] Rn m} {S : Set ℝ}
  {x y : ℝ → ℝ} {a b t u v : ℝ}

abbrev p790_l36 (x y : ℝ → ℝ) (t : ℝ) : Rn 2 := !₂[x t, y t]

abbrev PlanarParametrization := p790_l36

theorem p791_l05 (hx : HasDerivWithinAt x u (Icc a b) t)
    (hy : HasDerivWithinAt y v (Icc a b) t) (hu : u ≠ 0) :
    (∀ᶠ r in 𝓝[Icc a b \ {t}] t, x r ≠ x t) ∧
    Tendsto (fun r => (y r - y t) / (x r - x t)) (𝓝[Icc a b \ {t}] t) (𝓝 (v / u)) := by
  refine ⟨hx.eventually_ne hu, ?_⟩
  have h := (hasDerivWithinAt_iff_tendsto_slope.mp hy).div
    (hasDerivWithinAt_iff_tendsto_slope.mp hx) hu
  refine h.congr' (eventually_nhdsWithin_of_forall ?_)
  intro r hr
  rw [Pi.div_apply, slope_def_field, slope_def_field]
  exact div_div_div_cancel_right₀ (sub_ne_zero.mpr (show r ≠ t from hr.2)) _ _

abbrev ParametricSecantLimitForNonzeroHorizontalVelocity := @p791_l05

theorem p791_l21 (A : ℝ →ₗ[ℝ] Rn m) (t h : ℝ) : A (t + h) - A t = A h := by
  rw [map_add, add_sub_cancel_left]

abbrev IncrementOfALinearCurve := @p791_l21

theorem p791_l37 (hx : ContinuousOn x (Icc a b)) (hy : ContinuousOn y (Icc a b)) :
    ContinuousOn (PlanarParametrization x y) (Icc a b) := by
  intro t ht
  apply ((PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).comp_continuousWithinAt_iff
    (PlanarParametrization x y) (Icc a b) t).mpr
  apply continuousWithinAt_pi.mpr
  intro i
  fin_cases i
  · exact hx t ht
  · exact hy t ht

abbrev ContinuousCoordinatesTraceAContinuousPlaneCurve := @p791_l37

theorem p791_l40 :
    HasFDerivWithinAt f T S t ↔
      Tendsto (fun r => oneNorm (f r - f t - T (r - t)) / |r - t|) (𝓝[S \ {t}] t) (𝓝 0) := by
  rw [← (toOneCoordinates m).comp_hasFDerivWithinAt_iff,
    ← hasFDerivWithinAt_sdiff_singleton_self, hasFDerivWithinAt_iff_tendsto]
  simp only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    p673_l21, map_sub, Real.norm_eq_abs, div_eq_inv_mul]

abbrev CurveDifferentialByRelativeOneNormError := @p791_l40

theorem p791_l23 :
    HasFDerivAt f T t ↔
      Tendsto (fun h => oneNorm (f (t + h) - f t - T h) / h) (𝓝[≠] 0) (𝓝 0) := by
  have shift : 𝓝[≠] t = Filter.map (fun h => t + h) (𝓝[≠] 0) := by simp
  rw [← hasFDerivWithinAt_univ, p791_l40, ← compl_eq_univ_sdiff, shift, tendsto_map'_iff]
  symm
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [Function.comp_def, add_sub_cancel_left, Real.norm_eq_abs, abs_div, p673_l21,
    abs_norm]

abbrev SignedCurveRemainderCriterion := @p791_l23

-- Without an intercept the informal comparison preceding (95) can fail
-- even when the first-order approximation has identically zero error.
theorem p791_l18_counterexample :
    ∃ g : ℝ → Rn 2, HasFDerivAt g (0 : ℝ →L[ℝ] Rn 2) 0 ∧
      ∀ A : ℝ →L[ℝ] Rn 2,
        ¬ Tendsto (fun h => oneNorm (g h - A h) / |h|) (𝓝[≠] 0) (𝓝 0) := by
  let w : Rn 2 := !₂[1, 0]
  refine ⟨fun _ => w, hasFDerivAt_const w 0, fun A hA => ?_⟩
  have hh : Tendsto (fun h : ℝ => |h|) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [abs_zero] using
      (continuous_abs.continuousWithinAt (s := {(0 : ℝ)}ᶜ) (x := 0)).tendsto
  have h₀ : Tendsto (fun h => oneNorm (w - A h)) (𝓝[≠] 0) (𝓝 0) := by
    have h := hA.mul hh
    rw [zero_mul] at h
    refine h.congr' (eventually_nhdsWithin_of_forall ?_)
    intro r hr
    exact div_mul_cancel₀ _ (abs_pos.mpr (show r ≠ 0 from hr)).ne'
  have hc : Continuous (fun h => ‖toOneCoordinates 2 (w - A h)‖) :=
    ((toOneCoordinates 2).continuous.comp (continuous_const.sub A.continuous)).norm
  have h₁ : Tendsto (fun h => oneNorm (w - A h)) (𝓝[≠] 0) (𝓝 (oneNorm w)) := by
    simpa only [p673_l21, map_zero, sub_zero] using
      (hc.continuousWithinAt (s := {(0 : ℝ)}ᶜ) (x := 0)).tendsto
  have he := tendsto_nhds_unique h₁ h₀
  norm_num [w, oneNorm, Fin.sum_univ_two] at he

abbrev ConstantNonzeroCurveNeedsAnIntercept := p791_l18_counterexample

theorem p791_l18_corrected :
    HasFDerivAt f T t ↔
      Tendsto (fun r => oneNorm (f r - (f t + T (r - t))) / |r - t|) (𝓝[≠] t) (𝓝 0) := by
  rw [← hasFDerivWithinAt_univ, p791_l40, ← compl_eq_univ_sdiff]
  simp only [sub_add_eq_sub_sub]

abbrev AffineApproximationThroughTheBasePoint := @p791_l18_corrected

abbrev p792_l05 (u v : ℝ) : ℝ →L[ℝ] Rn 2 :=
  ContinuousLinearMap.toSpanSingleton ℝ !₂[u, v]

abbrev PlanarVelocityMap := p792_l05

theorem p792_l06 (x y : ℝ → ℝ) (t h u v : ℝ) :
    PlanarParametrization x y (t + h) - PlanarParametrization x y t - PlanarVelocityMap u v h =
      !₂[x (t + h) - x t - u * h, y (t + h) - y t - v * h] := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change x (t + h) - x t - h * u = x (t + h) - x t - u * h
    rw [mul_comm h]
  · change y (t + h) - y t - h * v = y (t + h) - y t - v * h
    rw [mul_comm h]

abbrev PlanarErrorInBothCoordinates := p792_l06

theorem p792_l10 (x y : ℝ → ℝ) (t h u v : ℝ) :
    oneNorm (PlanarParametrization x y (t + h) - PlanarParametrization x y t -
      PlanarVelocityMap u v h) =
      |x (t + h) - x t - u * h| + |y (t + h) - y t - v * h| := by
  rw [p792_l06, oneNorm, Fin.sum_univ_two] <;> rfl

abbrev PlanarErrorMeasuredByTheSumOfAbsoluteErrors := p792_l10

theorem p792_l12 (u v α h k : ℝ) :
    PlanarVelocityMap u v (α * h) = α • PlanarVelocityMap u v h ∧
    PlanarVelocityMap u v (h + k) = PlanarVelocityMap u v h + PlanarVelocityMap u v k :=
  ⟨map_smul (PlanarVelocityMap u v) α h, map_add (PlanarVelocityMap u v) h k⟩

abbrev PlanarVelocityIsLinearInTheStep := p792_l12

private theorem curveCoordinatesWithin :
    HasFDerivWithinAt f T S t ↔
      ∀ i, HasDerivWithinAt (fun r => f r i) (T 1 i) S t := by
  rw [hasFDerivWithinAt_euclidean]
  apply forall_congr'
  intro i
  rw [hasFDerivWithinAt_iff_hasDerivWithinAt] <;> rfl

theorem p792_l17 (hx : HasDerivWithinAt x u (Icc a b) t)
    (hy : HasDerivWithinAt y v (Icc a b) t) :
    Tendsto (fun r => (x r - x t - u * (r - t)) / (r - t)) (𝓝[Icc a b \ {t}] t) (𝓝 0) ∧
    Tendsto (fun r => (y r - y t - v * (r - t)) / (r - t)) (𝓝[Icc a b \ {t}] t) (𝓝 0) ∧
    HasDerivWithinAt (PlanarParametrization x y) !₂[u, v] (Icc a b) t ∧
    Tendsto (fun r => oneNorm (PlanarParametrization x y r - PlanarParametrization x y t -
      PlanarVelocityMap u v (r - t)) / |r - t|) (𝓝[Icc a b \ {t}] t) (𝓝 0) := by
  have h : HasFDerivWithinAt (PlanarParametrization x y) (PlanarVelocityMap u v) (Icc a b) t := by
    apply curveCoordinatesWithin.mpr
    intro i
    rw [PlanarVelocityMap, p792_l05, ContinuousLinearMap.toSpanSingleton_apply_one]
    fin_cases i
    · exact hx
    · exact hy
  refine ⟨?_, ?_, h, p791_l40.mp h⟩
  · simpa only [smul_eq_mul, mul_comm] using
      (hx.mono (s := Icc a b \ {t}) (fun _ hr => hr.1)).isLittleO.tendsto_div_nhds_zero
  · simpa only [smul_eq_mul, mul_comm] using
      (hy.mono (s := Icc a b \ {t}) (fun _ hr => hr.1)).isLittleO.tendsto_div_nhds_zero

abbrev PlanarComponentAndVectorRemaindersOnTheInterval := @p792_l17

theorem p793_l04 (f : ℝ → Rn m) (t : ℝ) : (WithLp.toLp 2 (fun i => f t i) : Rn m) = f t := by
  apply PiLp.ext
  intro i
  rfl

abbrev CurveReassembledFromItsCoordinates := @p793_l04

abbrev p793_l16 (f : ℝ → Rn m) (t : ℝ) : ℝ →L[ℝ] Rn m :=
  ContinuousLinearMap.toSpanSingleton ℝ (WithLp.toLp 2 fun i => deriv (fun r => f r i) t)

abbrev CoordinateVelocityMap := @p793_l16

theorem p793_l19 (f : ℝ → Rn m) (t h : ℝ) (i : Fin m) :
    CoordinateVelocityMap f t h i = deriv (fun r => f r i) t * h := by
  change h * deriv (fun r => f r i) t = _
  rw [mul_comm]

abbrev VelocityMapActsByScalingEachCoordinateDerivative := @p793_l19

theorem p793_l26 :
    HasFDerivAt f T t ↔ ∀ i, HasDerivAt (fun r => f r i) (T 1 i) t := by
  rw [← hasFDerivWithinAt_univ, curveCoordinatesWithin]
  simp only [hasDerivWithinAt_univ]

abbrev CurveDifferentialIffEachCoordinateHasItsCoefficient := @p793_l26

theorem p793_l08 (hx : ∀ i, DifferentiableAt ℝ (fun r => f r i) t) :
    HasDerivAt f (WithLp.toLp 2 fun i => deriv (fun r => f r i) t) t ∧
    Tendsto (fun h => oneNorm (f (t + h) - f t - CoordinateVelocityMap f t h) / h)
      (𝓝[≠] 0) (𝓝 0) := by
  have hf : HasFDerivAt f (CoordinateVelocityMap f t) t := by
    apply p793_l26.mpr
    intro i
    rw [CoordinateVelocityMap, p793_l16, ContinuousLinearMap.toSpanSingleton_apply_one]
    exact (hx i).hasDerivAt
  exact ⟨hf, p791_l23.mp hf⟩

abbrev CoordinateDerivativesGiveTheSignedLinearApproximation := @p793_l08

abbrev p793_l20 (f : ℝ → Rn m) (t : ℝ) : ℝ →L[ℝ] Rn m := fderiv ℝ f t

abbrev CurveDifferential := @p793_l20

theorem p793_l21 (hx : ∀ i, DifferentiableAt ℝ (fun r => f r i) t) :
    DifferentiableAt ℝ f t ∧ CurveDifferential f t = CoordinateVelocityMap f t :=
  ⟨(p793_l08 hx).1.differentiableAt, (p793_l08 hx).1.hasFDerivAt.fderiv⟩

abbrev CurveDifferentialIsTheCoordinateVelocityMap := @p793_l21

theorem p793_l28 (A : ℝ →ₗ[ℝ] Rn m) (h : ℝ) : A h = h • A 1 := by
  rw [← map_smul, smul_eq_mul, mul_one]

abbrev LinearCurveDeterminedByTheValueAtOne := @p793_l28

theorem p793_l30 (A : ℝ →ₗ[ℝ] Rn m) (f : ℝ → Rn m) (t h : ℝ) (hh : h ≠ 0) (i : Fin m) :
    (h⁻¹ • (f (t + h) - f t - A h)) i = (f (t + h) i - f t i) / h - A 1 i := by
  rw [p793_l28 A h]
  change h⁻¹ * (f (t + h) i - f t i - h * A 1 i) = _
  rw [mul_sub, inv_mul_cancel_left₀ hh, div_eq_inv_mul]

abbrev DividedVectorErrorInOneCoordinate := @p793_l30

theorem p793_l36 (A : ℝ →ₗ[ℝ] Rn m) :
    Tendsto (fun h => oneNorm (f (t + h) - f t - A h) / h) (𝓝[≠] 0) (𝓝 0) ↔
      ∀ i, Tendsto (fun h => (f (t + h) i - f t i) / h) (𝓝[≠] 0) (𝓝 (A 1 i)) := by
  refine (p791_l23 (f := f) (t := t) (T := A.toContinuousLinearMap)).symm.trans ?_
  rw [p793_l26]
  simp only [hasDerivAt_iff_tendsto_slope_zero, smul_eq_mul, div_eq_inv_mul] <;> rfl

abbrev LinearApproximationIffAllCoordinateQuotientsConverge := @p793_l36

theorem p793_l27 (A : ℝ →ₗ[ℝ] Rn m)
    (hA : Tendsto (fun h => oneNorm (f (t + h) - f t - A h) / h) (𝓝[≠] 0) (𝓝 0)) :
    (∀ i, HasDerivAt (fun r => f r i) (A 1 i) t) ∧
      A.toContinuousLinearMap = CoordinateVelocityMap f t := by
  have hf : HasFDerivAt f A.toContinuousLinearMap t := p791_l23.mpr hA
  have hc := p793_l26.mp hf
  exact ⟨hc, hf.fderiv.symm.trans (p793_l21 (f := f) (t := t) fun i =>
    (hc i).differentiableAt).2⟩

abbrev EveryApproximatingLinearMapHasThePrescribedCoefficients := @p793_l27

theorem exercise_12_7_1 (f : ℝ → Rn m) (t α h k : ℝ) :
    CoordinateVelocityMap f t (α * h) = α • CoordinateVelocityMap f t h ∧
    CoordinateVelocityMap f t (h + k) = CoordinateVelocityMap f t h + CoordinateVelocityMap f t k :=
  ⟨map_smul (CoordinateVelocityMap f t) α h, map_add (CoordinateVelocityMap f t) h k⟩

abbrev CoordinateVelocityIsHomogeneousAndAdditive := @exercise_12_7_1

theorem p794_l08 :
    DifferentiableAt ℝ f t ↔ ∀ i, DifferentiableAt ℝ (fun r => f r i) t :=
  differentiableAt_euclidean

abbrev CurveDifferentiabilityIffCoordinateDifferentiability := @p794_l08

theorem p794_l10 {g : Rn m → ℝ} {z : Rn m} (hg : DifferentiableAt ℝ g z) (i : Fin m) :
    HasPartialAt g i z (fderiv ℝ g z (Axis i)) :=
  hg.hasFDerivAt.hasLineDerivAt _

abbrev ScalarTotalDifferentiabilityGivesAllAxisDerivatives := @p794_l10

theorem p794_l15 :
    ∃ g : Rn 2 → ℝ, (∀ i, HasPartialAt g i 0 0) ∧ ¬ DifferentiableAt ℝ g 0 := by
  refine ⟨DiagonalRatio, ?_, fun h => example_11_42.2.2.1 h.continuousAt⟩
  intro i
  have he : (fun r : ℝ => DiagonalRatio (0 + r • Axis i)) = fun _ => (0 : ℝ) := by
    funext r
    fin_cases i <;> simp [DiagonalRatio, example_11_42_map, Axis, p713_l04,
      EuclideanSpace.single_apply]
  change HasDerivAt (fun r : ℝ => DiagonalRatio (0 + r • Axis i)) 0 0
  rw [he]
  exact hasDerivAt_const _ _

abbrev BothAxisDerivativesCanExistWithoutTotalDifferentiability := p794_l15

theorem p794_l16 :
    ContinuousAt f t ↔ ∀ i, ContinuousAt (fun r => f r i) t :=
  ((PiLp.homeomorph 2 (fun _ : Fin m => ℝ)).comp_continuousAt_iff f t).symm.trans continuousAt_pi

abbrev CurveContinuityIffCoordinateContinuity := @p794_l16

theorem p794_l17 :
    ∃ g : Rn 2 → ℝ, SeparatelyContinuousOnPlane g ∧ ¬ ContinuousAt g 0 :=
  ⟨DiagonalRatio, example_11_42.2.1, example_11_42.2.2.1⟩

abbrev ContinuousAlongBothAxesButNotAtTheOrigin := p794_l17

end Bruckner.ElementaryRealAnalysis.Chapter12
