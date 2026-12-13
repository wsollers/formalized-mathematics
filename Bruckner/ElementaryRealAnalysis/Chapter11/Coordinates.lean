import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Tactic.NormNum

/-! §11.1. The coordinate with book index `i + 1` is indexed by `i : Fin n`.
The real Hilbert space, not the function space with its maximum norm,
supplies the algebra and metric. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11

open scoped RealInnerProductSpace

abbrev p666_l15 (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev Rn := p666_l15

variable {n : ℕ}

abbrev p666_l17 (n : ℕ) : Rn n ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ

abbrev CartesianCoordinateEquivalence := p666_l17

theorem p667_l05 (x y : Rn n) (i : Fin n) : (x + y) i = x i + y i := rfl

abbrev AdditionIsCoordinatewise := @p667_l05

theorem p667_l09 (a : ℝ) (x : Rn n) (i : Fin n) : (a • x) i = a * x i := rfl

abbrev ScalarMultiplicationIsCoordinatewise := @p667_l09

theorem theorem_11_1 (x y z : Rn n) (a b : ℝ) :
    x + y = y + x ∧ (x + y) + z = x + (y + z) ∧ x + 0 = x ∧
    (∀ i : Fin n, (0 : Rn n) i = 0) ∧
    a • (x + y) = a • x + a • y ∧ (a + b) • x = a • x + b • x ∧
    a • b • x = (a * b) • x ∧ (0 : ℝ) • x = 0 ∧ (1 : ℝ) • x = x :=
  ⟨add_comm _ _, add_assoc _ _ _, add_zero _, fun _ => rfl, smul_add _ _ _,
    add_smul _ _ _, (mul_smul _ _ _).symm, zero_smul _ _, one_smul _ _⟩

abbrev RealTupleVectorSpaceLaws := @theorem_11_1

theorem p667_l34 (x y : Rn n) :
    x - y = x + (-1 : ℝ) • y ∧ x - x = 0 ∧ (-1 : ℝ) • x = -x := by
  simp [sub_eq_add_neg]

abbrev VectorSubtractionAndNegation := @p667_l34

theorem p667_l36 (x : Rn n) {a : ℝ} (ha : a ≠ 0) :
    (∀ i : Fin n, ((1 / a) • x) i = x i / a) ∧ a • (1 / a) • x = x := by
  constructor
  · intro i
    rw [p667_l09, one_div, mul_comm, div_eq_mul_inv]
  · rw [← mul_smul, one_div, mul_inv_cancel₀ ha, one_smul]

abbrev DivideVectorByANonzeroScalar := @p667_l36

theorem p668_l05 (x y : Rn n) : ⟪x, y⟫_ℝ = ∑ i : Fin n, x i * y i := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

abbrev DotProductByCoordinates := @p668_l05

theorem theorem_11_2 (x y z : Rn n) (a : ℝ) :
    ⟪x, y⟫_ℝ = ⟪y, x⟫_ℝ ∧ ⟪x, y + z⟫_ℝ = ⟪x, y⟫_ℝ + ⟪x, z⟫_ℝ ∧
    ⟪a • x, y⟫_ℝ = a * ⟪x, y⟫_ℝ :=
  ⟨real_inner_comm _ _, inner_add_right _ _ _, real_inner_smul_left _ _ _⟩

abbrev SymmetryAndLinearityOfTheDotProduct := @theorem_11_2

abbrev p668_l19 (x y : Rn n) : Prop := x ≠ 0 ∧ y ≠ 0 ∧ ⟪x, y⟫_ℝ = 0

abbrev OrthogonalNonzeroVectors := @p668_l19

theorem p668_l18 (x : Rn n) :
    ⟪(0 : Rn n), x⟫_ℝ = 0 ∧ OrthogonalNonzeroVectors (!₂[1, 1] : Rn 2) !₂[1, -1] := by
  refine ⟨inner_zero_left _, ?_, ?_, ?_⟩
  · intro h
    have he := congrArg (fun v : Rn 2 => v 0) h
    exact one_ne_zero (α := ℝ) he
  · intro h
    have he := congrArg (fun v : Rn 2 => v 0) h
    exact one_ne_zero (α := ℝ) he
  · rw [p668_l05, Fin.sum_univ_two]
    change (1 : ℝ) * 1 + 1 * -1 = 0
    norm_num

abbrev VanishingDotProductDoesNotForceAZeroFactor := @p668_l18

theorem p668_l20 {x y : Rn n} (hx : x ≠ 0) (hy : y ≠ 0) :
    OrthogonalNonzeroVectors x y ↔ InnerProductGeometry.angle x y = Real.pi / 2 := by
  rw [OrthogonalNonzeroVectors, p668_l19, and_iff_right hx, and_iff_right hy]
  exact InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two x y

abbrev OrthogonalityIsPerpendicularityForNonzeroVectors := @p668_l20

abbrev exercise_11_1_1 := @theorem_11_1

abbrev VerifyVectorSpaceIdentities := @exercise_11_1_1

abbrev exercise_11_1_2 := @theorem_11_2

abbrev VerifyDotProductIdentities := @exercise_11_1_2

theorem exercise_11_1_3 (x : Rn n) : ⟪x, x⟫_ℝ = 0 ↔ x = 0 := inner_self_eq_zero

abbrev VanishingSelfProductCharacterizesZero := @exercise_11_1_3

end Bruckner.ElementaryRealAnalysis.Chapter11
