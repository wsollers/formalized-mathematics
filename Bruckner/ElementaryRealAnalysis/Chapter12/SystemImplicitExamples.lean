import Bruckner.ElementaryRealAnalysis.Chapter12.SystemImplicitPair
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Examples 12.46–47. The polar equations are onto; the printed
single-argument arctangent, however, loses the quadrant. In the affine
system the coefficient functions need no regularity to solve at each
point or to differentiate with respect to the unknowns. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Real Set

abbrev p781_l21 (p : Rn 2) : Rn 2 :=
  !₂[p 0 * cos (p 1), p 0 * sin (p 1)]

abbrev RectangularFromPolar := p781_l21

theorem example_12_46 (x y : ℝ) :
    √(x ^ 2 + y ^ 2) * cos (Complex.arg ⟨x, y⟩) = x ∧
    √(x ^ 2 + y ^ 2) * sin (Complex.arg ⟨x, y⟩) = y := by
  have h : √(x ^ 2 + y ^ 2) = ‖(⟨x, y⟩ : ℂ)‖ :=
    (Complex.norm_eq_sqrt_sq_add_sq (⟨x, y⟩ : ℂ)).symm
  rw [h]
  exact ⟨Complex.norm_mul_cos_arg _, Complex.norm_mul_sin_arg _⟩

abbrev PolarSectionWithQuadrantCorrectAngle := example_12_46

theorem p781_l26 : Function.Surjective RectangularFromPolar := by
  intro p
  refine ⟨!₂[√(p 0 ^ 2 + p 1 ^ 2), Complex.arg ⟨p 0, p 1⟩], ?_⟩
  ext i
  fin_cases i
  · exact (example_12_46 (p 0) (p 1)).1
  · exact (example_12_46 (p 0) (p 1)).2

abbrev PolarMappingIsOntoThePlane := p781_l26

theorem p781_l30 {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc (-π) π) :
    √((r * cos θ) ^ 2 + (r * sin θ) ^ 2) = r ∧
    Complex.arg ⟨r * cos θ, r * sin θ⟩ = θ := by
  constructor
  · rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hr.le]
  · have he : (⟨r * cos θ, r * sin θ⟩ : ℂ) =
        (r : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) := by
      apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    rw [he]
    exact Complex.arg_mul_cos_add_sin_mul_I hr hθ

abbrev PositiveRadiusAndPrincipalAngleAreRecovered := @p781_l30

theorem p781_l30_obstruction :
    ¬ ∃ G : Rn 2 → Rn 2, Function.LeftInverse G RectangularFromPolar := by
  rintro ⟨G, hG⟩
  have he : RectangularFromPolar !₂[1, 0] = RectangularFromPolar !₂[1, 2 * π] := by
    simp [RectangularFromPolar, p781_l21]
  have hz : (0 : ℝ) = 2 * π :=
    congrArg (fun p : Rn 2 => p 1) (hG.injective he)
  exact Real.two_pi_pos.ne hz

abbrev PolarCoordinatesHaveNoGlobalLeftInverse := p781_l30_obstruction

theorem p781_l31_counterexample :
    ∃ x y : ℝ, (x, y) ≠ (0, 0) ∧ x ≠ 0 ∧
      √(x ^ 2 + y ^ 2) * cos (arctan (y / x)) ≠ x := by
  exact ⟨-1, 0, by norm_num⟩

abbrev ArctangentAloneFailsOnTheNegativeAxis := p781_l31_counterexample

theorem p781_l31_corrected {x : ℝ} (hx : 0 < x) (y : ℝ) :
    √(x ^ 2 + y ^ 2) * cos (arctan (y / x)) = x ∧
    √(x ^ 2 + y ^ 2) * sin (arctan (y / x)) = y := by
  let z : ℂ := ⟨x, y⟩
  have ht : tan z.arg = y / x := Complex.tan_arg z
  have ha : arctan (y / x) = z.arg := by
    rw [← ht]
    exact Real.arctan_tan (Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hx))
      (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hx))
  rw [ha]
  exact example_12_46 x y

abbrev ArctangentPolarFormulaOnTheRightHalfPlane := @p781_l31_corrected

variable {n : ℕ}

abbrev p782_l06 (A B C : Rn n → ℝ) (p : Rn n × Rn 2) : ℝ :=
  A p.1 * p.2 0 + B p.1 * p.2 1 + C p.1

abbrev AffineSystemRow := @p782_l06

theorem example_12_47 (A B C D E K : Rn 2 → ℝ) (x y : Rn 2)
    (h : A x * E x - D x * B x ≠ 0) :
    AffineSystemRow A B C (x, y) = 0 ∧ AffineSystemRow D E K (x, y) = 0 ↔
    y 0 = (B x * K x - E x * C x) / (A x * E x - D x * B x) ∧
    y 1 = (D x * C x - A x * K x) / (A x * E x - D x * B x) := by
  simp only [AffineSystemRow, p782_l06]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor <;> rw [eq_div_iff h]
    · linear_combination E x * h₁ - B x * h₂
    · linear_combination A x * h₂ - D x * h₁
  · rintro ⟨hu, hv⟩
    rw [hu, hv]
    generalize he : A x * E x - D x * B x = den at h ⊢
    constructor <;> field_simp [h] <;> rw [← he] <;> ring

abbrev SolveBothAffineEquationsByCramersRule := example_12_47

theorem p782_l44 (A B C : Rn n → ℝ) (p : Rn n × Rn 2) :
    HasLineDerivAt ℝ (AffineSystemRow A B C) (A p.1) p sysU ∧
    HasLineDerivAt ℝ (AffineSystemRow A B C) (B p.1) p sysV := by
  have hd (a : ℝ) := (hasDerivAt_id' (0 : ℝ)).const_add a
  constructor
  · change HasDerivAt (fun t : ℝ => AffineSystemRow A B C (p + t • sysU)) (A p.1) 0
    simpa [AffineSystemRow, p782_l06, sysU, p667_l05, p667_l09, Axis, p713_l04,
      EuclideanSpace.single_apply] using
      ((((hd (p.2 0)).const_mul (A p.1)).add_const (B p.1 * p.2 1)).add_const (C p.1))
  · change HasDerivAt (fun t : ℝ => AffineSystemRow A B C (p + t • sysV)) (B p.1) 0
    simpa [AffineSystemRow, p782_l06, sysV, p667_l05, p667_l09, Axis, p713_l04,
      EuclideanSpace.single_apply] using
      ((((hd (p.2 1)).const_mul (B p.1)).const_add (A p.1 * p.2 0)).add_const (C p.1))

abbrev UnknownPartialsOfAnAffineRowAreItsCoefficients := @p782_l44

theorem p782_l53 (A B C D E K : Rn n → ℝ) (p : Rn n × Rn 2) :
    sysJ (AffineSystemRow A B C) (AffineSystemRow D E K) p =
      A p.1 * E p.1 - D p.1 * B p.1 := by
  rw [sysJ, SystemMinor, p783_l05, TwoRowJacobian, p782_l77, Matrix.det_fin_two_of,
    (p782_l44 A B C p).1.lineDeriv, (p782_l44 A B C p).2.lineDeriv,
    (p782_l44 D E K p).1.lineDeriv, (p782_l44 D E K p).2.lineDeriv, mul_comm (B p.1)]

abbrev AffineJacobianIsTheCoefficientDeterminant := @p782_l53

end Bruckner.ElementaryRealAnalysis.Chapter12
