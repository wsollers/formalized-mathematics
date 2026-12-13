import Bruckner.ElementaryRealAnalysis.Chapter11.Coordinates
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! §11.5, PDF 683–689. A restricted formula has a subtype domain, even when
the corresponding Mathlib operation is total. Multi-indices have one natural
exponent per variable; their finite support as terms is supplied by the polynomial. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11

open Set
open scoped RealInnerProductSpace

variable {n m k : ℕ}

abbrev p683_l44 (E : Set ℝ) := E → ℝ

abbrev RealFunctionOfOneRealVariable := p683_l44

abbrev p684_l06 (E : Set (Rn n)) := E → ℝ

abbrev RealFunctionOfSeveralVariables := @p684_l06

theorem p684_l08 (p : Rn 2) (q : Rn 3) :
    !₂[p 0, p 1] = p ∧ !₂[q 0, q 1, q 2] = q := by
  constructor <;> apply PiLp.ext <;> intro i <;> fin_cases i <;> rfl

abbrev UsualPlaneAndSpaceCoordinates := p684_l08

abbrev p686_l15 (n : ℕ) := MvPolynomial (Fin n) ℝ

abbrev RealPolynomialInSeveralVariables := p686_l15

theorem exercise_11_5_1 (P : MvPolynomial (Fin n) ℝ) (x : Rn n) :
    MvPolynomial.eval (fun i => x i) P =
      ∑ d ∈ P.support, P.coeff d * ∏ i : Fin n, x i ^ d i :=
  MvPolynomial.eval_eq' (fun i => x i) P

abbrev PolynomialInSeveralVariablesByMultiIndex := @exercise_11_5_1

theorem p684_l16 (P : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    MvPolynomial.eval ![x, y] P =
      ∑ d ∈ P.support, P.coeff d * x ^ d 0 * y ^ d 1 := by
  rw [MvPolynomial.eval_eq']
  apply Finset.sum_congr rfl
  intro d _
  rw [Fin.prod_univ_two, ← mul_assoc] <;> rfl

abbrev BivariatePolynomialExpansion := p684_l16

def p684_l13 (p : Rn 2) : ℝ := p 0 ^ 2 + p 0 * p 1 + p 1 ^ 2 + 5

abbrev PlaneQuadraticWithConstantFive := p684_l13

open MvPolynomial in
theorem example_11_20 :
    ∃ P : MvPolynomial (Fin 2) ℝ, ∀ p : Rn 2,
      p684_l13 p = MvPolynomial.eval (fun i => p i) P := by
  refine ⟨X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2 + C 5, ?_⟩
  intro p
  simp [p684_l13]

abbrev PlaneQuadraticIsAPolynomial := example_11_20

theorem figure_11_2 :
    range (fun p : Rn 2 => (!₂[p 0, p 1, p684_l13 p] : Rn 3)) =
      {q | 4 * (q 2 - 5) = 3 * (q 0 + q 1) ^ 2 + (q 0 - q 1) ^ 2} ∧
    IsLeast (range p684_l13) 5 := by
  constructor
  · ext q
    constructor
    · rintro ⟨p, rfl⟩
      change 4 * (p684_l13 p - 5) = 3 * (p 0 + p 1) ^ 2 + (p 0 - p 1) ^ 2
      unfold p684_l13
      ring
    · intro h
      change 4 * (q 2 - 5) = 3 * (q 0 + q 1) ^ 2 + (q 0 - q 1) ^ 2 at h
      have hz : p684_l13 !₂[q 0, q 1] = q 2 := by
        change q 0 ^ 2 + q 0 * q 1 + q 1 ^ 2 + 5 = q 2
        nlinarith
      refine ⟨!₂[q 0, q 1], ?_⟩
      change (!₂[q 0, q 1, p684_l13 !₂[q 0, q 1]] : Rn 3) = q
      rw [hz]
      exact (p684_l08 0 q).2
  · refine ⟨⟨0, by simp [p684_l13]⟩, ?_⟩
    rintro _ ⟨p, rfl⟩
    unfold p684_l13
    nlinarith [sq_nonneg (p 0 + p 1), sq_nonneg (p 0 - p 1)]

abbrev EllipticParaboloidGraphAndMinimum := figure_11_2

def p684_l28 (p : {x : Rn 3 // x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 1}) : ℝ :=
  Real.sqrt (1 - p.val 0 ^ 2 - p.val 1 ^ 2 - p.val 2 ^ 2)

abbrev UnitBallSquareRootFunction := p684_l28

theorem example_11_21 :
    {x : Rn 3 | 0 ≤ 1 - x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2} =
      {x | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 1} ∧
    {x : Rn 3 | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 1} = Metric.closedBall 0 1 ∧
    ∀ p : {x : Rn 3 // x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 1},
      0 ≤ p684_l28 p ∧ p684_l28 p ^ 2 + ‖p.val‖ ^ 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [mem_setOf_eq]
    constructor <;> intro h <;> linarith
  · rw [EuclideanSpace.closedBall_zero_eq 1 zero_le_one]
    simp only [Fin.sum_univ_three, one_pow]
  · intro p
    have hp : p.val 0 ^ 2 + p.val 1 ^ 2 + p.val 2 ^ 2 ≤ 1 := p.property
    have hr : 0 ≤ 1 - p.val 0 ^ 2 - p.val 1 ^ 2 - p.val 2 ^ 2 := by linarith
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    rw [p684_l28, Real.sq_sqrt hr, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    ring

abbrev SquareRootDomainIsTheClosedUnitBall := example_11_21

def p684_l40 (p : {x : Rn 2 // 0 < x 0 * x 1}) : ℝ :=
  Real.log (p.val 0 * p.val 1)

abbrev LogarithmOfTheCoordinateProduct := p684_l40

theorem example_11_22 :
    {p : Rn 2 | ∃ t : ℝ, Real.exp t = p 0 * p 1} =
      {p | 0 < p 0 * p 1} ∧
    {p : Rn 2 | 0 < p 0 * p 1} =
      {p | 0 < p 0 ∧ 0 < p 1} ∪ {p | p 0 < 0 ∧ p 1 < 0} ∧
    IsOpen {p : Rn 2 | 0 < p 0 ∧ 0 < p 1} ∧
    IsOpen {p : Rn 2 | p 0 < 0 ∧ p 1 < 0} ∧
    ∀ p : {x : Rn 2 // 0 < x 0 * x 1}, Real.exp (p684_l40 p) = p.val 0 * p.val 1 := by
  have hc (i : Fin 2) : Continuous (fun p : Rn 2 => p i) := PiLp.continuous_apply 2 _ i
  refine ⟨?_, ?_, ?_, ?_, fun p => Real.exp_log p.property⟩
  · ext p
    simp only [mem_setOf_eq]
    constructor
    · rintro ⟨t, ht⟩
      rw [← ht]
      exact Real.exp_pos t
    · exact fun h => ⟨_, Real.exp_log h⟩
  · ext p
    exact mul_pos_iff
  · exact (isOpen_lt continuous_const (hc 0)).inter (isOpen_lt continuous_const (hc 1))
  · exact (isOpen_lt (hc 0) continuous_const).inter (isOpen_lt (hc 1) continuous_const)

abbrev LogarithmDomainIsTwoOpenQuadrants := example_11_22

/- Half the product of two sides and the sine of the included angle.
This definition extends to flat triples without choosing a nonzero base. -/
private def areaFromSides (u v : Rn 2) : ℝ :=
  Real.sin (InnerProductGeometry.angle u v) * (‖u‖ * ‖v‖) / 2

def p685_l08 (T : Affine.Triangle ℝ (Rn 2)) : ℝ :=
  areaFromSides (T.points 1 - T.points 0) (T.points 2 - T.points 0)

abbrev PlanarTriangleArea := p685_l08

def p685_l10 (p : Rn 6) : ℝ :=
  areaFromSides !₂[p 2 - p 0, p 3 - p 1] !₂[p 4 - p 0, p 5 - p 1]

abbrev AreaFromSixCoordinates := p685_l10

theorem example_11_23 (T : Affine.Triangle ℝ (Rn 2)) :
    p685_l10 !₂[T.points 0 0, T.points 0 1, T.points 1 0, T.points 1 1,
      T.points 2 0, T.points 2 1] = p685_l08 T := by
  have h (p q : Rn 2) : (!₂[p 0 - q 0, p 1 - q 1] : Rn 2) = p - q :=
    (p684_l08 (p - q) 0).1
  exact congrArg₂ areaFromSides (h (T.points 1) (T.points 0)) (h (T.points 2) (T.points 0))

abbrev TriangleAreaFactorsThroughVertexCoordinates := example_11_23

theorem exercise_11_5_2 (a b c d e f : ℝ) :
    p685_l10 !₂[a, b, c, d, e, f] = |(c - a) * (f - b) - (d - b) * (e - a)| / 2 := by
  have h (u v : Rn 2) :
      ⟪u, u⟫_ℝ * ⟪v, v⟫_ℝ - ⟪u, v⟫_ℝ * ⟪u, v⟫_ℝ =
        (u 0 * v 1 - u 1 * v 0) ^ 2 := by
    simp only [p668_l05, Fin.sum_univ_two]
    ring
  rw [p685_l10, areaFromSides, InnerProductGeometry.sin_angle_mul_norm_mul_norm, h,
    Real.sqrt_sq_eq_abs] <;> rfl

abbrev TriangleAreaByAbsoluteDeterminant := exercise_11_5_2

theorem p685_l18 {V : Type*} [AddCommGroup V] [Module ℝ V] (f : Rn n → V) :
    (∀ (α β : ℝ) (x y : Rn n), f (α • x + β • y) = α • f x + β • f y) ↔
      ∃ L : Rn n →ₗ[ℝ] V, ∀ x, f x = L x := by
  constructor
  · intro h
    let L : Rn n →ₗ[ℝ] V :=
      { toFun := f
        map_add' := fun x y => by simpa using h 1 1 x y
        map_smul' := fun α x => by simpa using h α 0 x x }
    exact ⟨L, fun _ => rfl⟩
  · rintro ⟨L, h⟩ α β x y
    rw [h, h x, h y, map_add, map_smul, map_smul]

abbrev LinearMapsPreserveTwoTermCombinations := @p685_l18

theorem example_11_24 (a : Rn n) :
    (∀ x : Rn n, ⟪a, x⟫_ℝ = ∑ i, a i * x i) ∧
    (∀ (α β : ℝ) (x y : Rn n),
      ⟪a, α • x + β • y⟫_ℝ = α * ⟪a, x⟫_ℝ + β * ⟪a, y⟫_ℝ) := by
  refine ⟨p668_l05 a, ?_⟩
  intro α β x y
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]

abbrev DotProductFunctionIsLinear := @example_11_24

theorem p686_l05 (L : Rn n →ₗ[ℝ] ℝ) : ∃! a : Rn n, ∀ x, L x = ⟪a, x⟫_ℝ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let a : Rn n := WithLp.toLp 2 (fun i => L (b i))
  refine ⟨a, ?_, ?_⟩
  · intro x
    calc
      L x = L (∑ i, b.repr x i • b i) := congrArg L (b.sum_repr x).symm
      _ = ∑ i, a i * x i := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, smul_eq_mul, mul_comm] <;> rfl
      _ = ⟪a, x⟫_ℝ := (p668_l05 a x).symm
  · intro v hv
    apply PiLp.ext
    intro i
    change v i = L (EuclideanSpace.basisFun (Fin n) ℝ i)
    rw [hv, EuclideanSpace.inner_basisFun_real]

abbrev UniqueRepresentingVectorOfALinearFunctional := @p686_l05

theorem exercise_11_5_3 (f : Rn n → ℝ) :
    (∀ (α β : ℝ) (x y : Rn n), f (α • x + β • y) = α * f x + β * f y) ↔
      ∃! a : Rn n, ∀ x, f x = ⟪a, x⟫_ℝ := by
  constructor
  · intro h
    obtain ⟨L, hL⟩ := (p685_l18 f).mp h
    rw [show f = (fun x => L x) from funext hL]
    exact p686_l05 L
  · rintro ⟨a, ha, _⟩ α β x y
    rw [ha, ha x, ha y]
    exact (example_11_24 a).2 α β x y

abbrev ScalarLinearityIffUniqueDotProduct := @exercise_11_5_3

theorem example_11_25 (x : Rn n) : ‖x‖ = Real.sqrt (∑ i, x i ^ 2) := by
  rw [← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg x)]

abbrev NormFunctionInCoordinates := @example_11_25

abbrev p686_l21 (E : Set (Rn n)) (m : ℕ) := E → Rn m

abbrev EuclideanVectorValuedMapping := @p686_l21

abbrev p686_l31 {E : Set (Rn n)} (f : E → Rn m) (j : Fin m) (x : E) : ℝ := f x j

abbrev MappingCoordinateFunction := @p686_l31

theorem p687_l04 {E : Set (Rn n)} (f : E → Rn m) :
    ∃! g : Fin m → E → ℝ, ∀ x, f x = WithLp.toLp 2 (fun j => g j x) := by
  refine ⟨p686_l31 f, fun x => PiLp.ext (fun i => rfl), ?_⟩
  intro g hg
  funext j x
  exact congrArg (fun y : Rn m => y j) (hg x).symm

abbrev MappingReconstructedFromItsCoordinates := @p687_l04

def p687_l11 (p : Rn 2) : Rn 2 := !₂[p 0 * Real.cos (p 1), p 0 * Real.sin (p 1)]

abbrev PolarToRectangularCoordinates := p687_l11

theorem example_11_26 (r θ : ℝ) :
    p687_l11 !₂[r, θ] 0 = r * Real.cos θ ∧ p687_l11 !₂[r, θ] 1 = r * Real.sin θ ∧
    ‖p687_l11 !₂[r, θ]‖ = |r| ∧ (0 ≤ r → ‖p687_l11 !₂[r, θ]‖ = r) := by
  have h : ‖p687_l11 !₂[r, θ]‖ = |r| := by
    rw [example_11_25, Fin.sum_univ_two]
    change Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) = |r|
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq_eq_abs]
  exact ⟨rfl, rfl, h, fun hr => h.trans (abs_of_nonneg hr)⟩

abbrev PolarComponentsAndNonnegativeRadius := example_11_26

theorem example_11_27 (A : Matrix (Fin m) (Fin n) ℝ) (x : Rn n) (i : Fin m) :
    A.toEuclideanLin x i = ∑ j, A i j * x j := rfl

abbrev MatrixTransformationByRows := @example_11_27

theorem p688_l32 (A B : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin k) (Fin m) ℝ)
    (α β : ℝ) :
    (α • A + β • B).toEuclideanLin = α • A.toEuclideanLin + β • B.toEuclideanLin ∧
    (C * A).toEuclideanLin = C.toEuclideanLin.comp A.toEuclideanLin ∧
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin = LinearMap.id := by
  refine ⟨?_, Matrix.toLpLin_mul_same 2 C A, Matrix.toLpLin_one 2⟩
  rw [map_add, map_smul, map_smul]

abbrev MatrixAndLinearMapArithmetic := @p688_l32

theorem exercise_11_5_4 (A : Matrix (Fin m) (Fin n) ℝ) (f : Rn n → Rn m)
    (hf : ∀ x i, f x i = ∑ j, A i j * x j) (α β : ℝ) (x y : Rn n) :
    f (α • x + β • y) = α • f x + β • f y := by
  have h (z : Rn n) : f z = A.toEuclideanLin z :=
    PiLp.ext fun i => (hf z i).trans (example_11_27 A z i).symm
  rw [h, h x, h y, map_add, map_smul, map_smul]

abbrev MatrixRowFormulasImplyLinearity := @exercise_11_5_4

end Bruckner.ElementaryRealAnalysis.Chapter11
