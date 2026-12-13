import Bruckner.ElementaryRealAnalysis.Chapter12.LinearApproximation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.LinearAlgebra.Matrix.RowCol

/-! §12.8.1 and equations (99)–(100). A scalar occupies a singleton row
or column, and the differential is evaluation of the linear derivative.
Figure 12.8 is called 12.8.1 in the surrounding prose. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Set

variable {n m : ℕ}

theorem p795_l24 (g : Rn n → ℝ) (γ : ℝ → Rn m) (x : Rn n) (t : Rn 1)
    (L : Rn n →L[ℝ] ℝ) (V : ℝ →L[ℝ] Rn m) :
    let e : ℝ ≃L[ℝ] Rn 1 := (OrthonormalBasis.singleton (Fin 1) ℝ).repr.toContinuousLinearEquiv
    (HasFDerivAt (e ∘ g) (e.toContinuousLinearMap.comp L) x ↔ HasFDerivAt g L x) ∧
    (HasFDerivAt (γ ∘ e.symm) (V.comp e.symm.toContinuousLinearMap) t ↔
      HasFDerivAt γ V (e.symm t)) := by
  intro e
  exact ⟨e.comp_hasFDerivAt_iff, e.symm.comp_right_hasFDerivAt_iff⟩

abbrev RealInputsAndOutputsAsOneDimensionalSpaces := @p795_l24

variable {g : Rn n → ℝ} {x : Rn n} {γ : ℝ → Rn m} {t : ℝ}

theorem p796_l04 (hg : CoordinateDifferentiableAt g x) (h : Rn n) :
    fderiv ℝ g x h = ∑ i, Partial g i x * h i :=
  p736_l13 (definition_12_16_iff.mp hg) h

abbrev ScalarDifferentialAsWeightedCoordinateIncrements := @p796_l04

abbrev p796_l31 (g : Rn n → ℝ) (x : Rn n) : Matrix (Fin 1) (Fin n) ℝ :=
  Matrix.replicateRow (Fin 1) (fun i => Partial g i x)

abbrev ScalarDerivativeRow := @p796_l31

theorem p796_l39 (hg : DifferentiableAt ℝ g x) (dx : Rn n) :
    fderiv ℝ g x dx =
      (ScalarDerivativeRow g x * Matrix.replicateCol (Fin 1) (fun i => dx i)) 0 0 := by
  rw [p796_l04 (definition_12_16_iff.mpr hg) dx, Matrix.mul_apply] <;> rfl

abbrev PartialDerivativeRowTimesIncrementColumn := @p796_l39

theorem p797_l04 (hγ : DifferentiableAt ℝ γ t) (i : Fin m) :
    deriv γ t i = deriv (fun s => γ s i) t := by
  let P : Rn m →L[ℝ] ℝ := EuclideanSpace.proj i
  exact (P.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt).deriv.symm

abbrev VelocityCoordinatesAreComponentDerivatives := @p797_l04

theorem p797_l07 (hγ : DifferentiableAt ℝ γ t) (h : ℝ) :
    fderiv ℝ γ t h =
      h • (WithLp.toLp 2 (fun i => deriv (fun s => γ s i) t) : Rn m) := by
  rw [fderiv_eq_smul_deriv]
  refine congrArg (fun v : Rn m => h • v) ?_
  ext i
  exact p797_l04 hγ i

abbrev CurveDifferentialAsScaledVelocity := @p797_l07

abbrev p797_l38 (γ : ℝ → Rn m) (t : ℝ) : Matrix (Fin m) (Fin 1) ℝ :=
  Matrix.replicateCol (Fin 1) (fun i => deriv (fun s => γ s i) t)

abbrev CurveDerivativeColumn := @p797_l38

abbrev p799_l04_scalar (a : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ => a

abbrev ScalarAsSingletonMatrix := p799_l04_scalar

theorem p797_l60 (hγ : DifferentiableAt ℝ γ t) (dt : ℝ) (i : Fin m) :
    fderiv ℝ γ t dt i = (CurveDerivativeColumn γ t * ScalarAsSingletonMatrix dt) i 0 := by
  rw [fderiv_eq_smul_deriv, p667_l09, p797_l04 hγ, mul_comm, Matrix.mul_apply,
    Fin.sum_univ_one] <;> rfl

abbrev ComponentDerivativeColumnTimesScalarIncrement := @p797_l60

theorem p799_l04 (a b : ℝ) :
    ScalarAsSingletonMatrix a * ScalarAsSingletonMatrix b = ScalarAsSingletonMatrix (a * b) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_one] <;> rfl

abbrev ScalarProductsAreSingletonMatrixProducts := p799_l04

theorem p798_l97 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E → F} {D : Set E} {z : E} {A : E →L[ℝ] F}
    (hD : IsOpen D) (hz : z ∈ D) (hA : HasFDerivWithinAt f A D z) :
    fderiv ℝ f z = A ∧ ∀ h, fderiv ℝ f z h = A h := by
  have ha := (hA.hasFDerivAt (hD.mem_nhds hz)).fderiv
  exact ⟨ha, fun h => DFunLike.congr_fun ha h⟩

abbrev DifferentialEvaluatesTheOpenDomainDerivative := @p798_l97

/- The derivative cell in row two ends in another first partial. The
adjacent differential cell and the text on p. 774 end in the nth partial. -/
theorem figure_12_8_counterexample :
    let u : Rn 2 → ℝ := fun z => z 1
    DifferentiableAt ℝ u 0 ∧ ScalarDerivativeRow u 0 0 1 ≠ Partial u 0 0 ∧
      fderiv ℝ u 0 (Axis 1) ≠
        Partial u 0 0 * Axis (1 : Fin 2) 0 + Partial u 0 0 * Axis (1 : Fin 2) 1 := by
  intro u
  let P : Rn 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hp : HasFDerivAt u P 0 := P.hasFDerivAt
  have ha : Partial u 0 0 = 0 := by
    rw [← note_278_coefficients hp]
    change Axis (0 : Fin 2) 1 = 0
    simp [Axis, p713_l04, PiLp.single_apply]
  have hb : P (Axis 1) = 1 := by
    change Axis (1 : Fin 2) 1 = 1
    simp [Axis, p713_l04, PiLp.single_apply]
  refine ⟨hp.differentiableAt, ?_, ?_⟩
  · change Partial u 1 0 ≠ Partial u 0 0
    rw [ha, ← note_278_coefficients hp, hb]
    exact one_ne_zero
  · simpa only [hp.fderiv, hb, ha, zero_mul, add_zero] using (one_ne_zero : (1 : ℝ) ≠ 0)

abbrev SecondProjectionRefutesRepeatedFirstPartial := figure_12_8_counterexample

theorem figure_12_8_corrected {u : ℝ → ℝ} {a : ℝ}
    (hu : DifferentiableAt ℝ u a) (hg : DifferentiableAt ℝ g x) (hγ : DifferentiableAt ℝ γ t)
    (b : ℝ) (h : Rn n) (dt : ℝ) :
    fderiv ℝ u a b =
      (ScalarAsSingletonMatrix (deriv u a) * ScalarAsSingletonMatrix b) 0 0 ∧
    fderiv ℝ g x h =
      (ScalarDerivativeRow g x * Matrix.replicateCol (Fin 1) (fun i => h i)) 0 0 ∧
    ∀ i, fderiv ℝ γ t dt i = (CurveDerivativeColumn γ t * ScalarAsSingletonMatrix dt) i 0 := by
  refine ⟨?_, p796_l39 hg h, p797_l60 hγ dt⟩
  rw [p799_l04, hu.hasDerivAt.hasFDerivAt.fderiv]
  change b * deriv u a = deriv u a * b
  exact mul_comm _ _

abbrev ThreeMatrixFormsOfTheDifferential := @figure_12_8_corrected

theorem p799_l23 (A : Matrix (Fin m) (Fin n) ℝ) (x : Rn n) (y : Rn m) :
    y = Matrix.toLpLin 2 2 A x ↔ ∀ i, y i = ∑ j, A i j * x j := by
  constructor
  · rintro rfl i
    rfl
  · intro h
    ext i
    exact h i

abbrev LinearSystemsAreMatrixTransformations := @p799_l23

theorem p799_l27 (f : Rn n → Rn m) (x : Rn n) (y : Rn m) :
    y = f x ↔ ∀ i : Fin m, y i = (fun z => f z i) x := by
  constructor
  · rintro rfl i
    rfl
  · intro h
    ext i
    exact h i

abbrev VectorEquationIffComponentEquations := @p799_l27

theorem p799_l43 (T : Rn n →L[ℝ] Rn m) :
    ∃ A : Matrix (Fin m) (Fin n) ℝ, ∀ h : Rn n, ∀ i, T h i = ∑ j, A i j * h j := by
  obtain ⟨A, hA⟩ :=
    (Matrix.toLpLin (m := Fin m) (n := Fin n) (R := ℝ) 2 2).surjective T.toLinearMap
  refine ⟨A, fun h => (p799_l23 A h (T h)).mp ?_⟩
  rw [hA] <;> rfl

abbrev LinearApproximationHasACoefficientMatrix := @p799_l43

end Bruckner.ElementaryRealAnalysis.Chapter12
