import Zorich.MathematicalAnalysis2.Chapter10.Norms
import Mathlib.Analysis.RCLike.Basic

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open scoped ComplexConjugate

variable {K : Type} [RCLike K] {X : Type*} [AddCommGroup X] [Module K X]

-- PDF 62:7–19. Zorich takes the first variable to be linear.
structure definition_10_1_5 (B : X → X → K) : Prop where
  hermitian : ∀ x y, B x y = conj (B y x)
  homogeneous : ∀ (c : K) x y, B (c • x) y = c * B x y
  additive : ∀ x y z, B (x+y) z = B x z + B y z

variable {B : X → X → K}

-- PDF 62:20–31. Exchange the arguments and conjugate.
theorem p062_l20 (form : definition_10_1_5 B) (c : K) (x y : X) :
    B x (c • y) = conj c * B x y := by
  rw [form.hermitian x, form.homogeneous, map_mul, ← form.hermitian x]

theorem p062_l25 (form : definition_10_1_5 B) (x y z : X) :
    B x (y+z) = B x y + B x z := by
  rw [form.hermitian x, form.additive, map_add, ← form.hermitian x, ← form.hermitian x]

theorem p062_l31 (form : definition_10_1_5 B) (x : X) :
    (RCLike.re (B x x) : K) = B x x :=
  RCLike.conj_eq_iff_re.mp (form.hermitian x x).symm

-- PDF 62:32–35. The diagonal is real so its real part records its sign.
def p062_l32 (B : X → X → K) := ∀ x, 0 ≤ RCLike.re (B x x)
def p062_l34 (B : X → X → K) := ∀ x, B x x = 0 ↔ x = 0

theorem p062_l36 (V : Type*) [AddCommGroup V] [Module ℝ V] (A : V → V → ℝ) :
    (∀ x y, A x y = conj (A y x)) ↔ ∀ x y, A x y = A y x := by simp

-- PDF 62:45–46. Keep the form explicit, as for norms in §10.1.2.
structure definition_10_1_6 (B : X → X → K) : Prop extends definition_10_1_5 B where
  nonnegative : p062_l32 B
  nondegenerate : p062_l34 B

-- PDF 62:47–58. For real scalars conjugation drops out altogether.
def formula_10_13 {n : ℕ} (x y : Fin n → ℝ) := ∑ i, x i * y i

def formula_10_14 {n : ℕ} (x y : Fin n → K) := ∑ i, x i * conj (y i)

private theorem coordinateSquares {n : ℕ} (x : Fin n → K) :
    formula_10_14 x x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : K) := by
  simp only [formula_10_14, RCLike.mul_conj, RCLike.ofReal_sum, RCLike.ofReal_pow]

theorem example_10_1_10 (K : Type) [RCLike K] (n : ℕ) :
    definition_10_1_6 (formula_10_14 (K := K) (n := n)) := by
  refine ⟨⟨fun x y => ?_, fun c x y => ?_, fun x y z => ?_⟩, fun x => ?_, fun x => ?_⟩
  · simp only [formula_10_14, map_sum, map_mul, starRingEnd_self_apply, mul_comm]
  · simp only [formula_10_14, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  · simp only [formula_10_14, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  · rw [coordinateSquares, RCLike.ofReal_re]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [coordinateSquares, RCLike.ofReal_eq_zero]
  constructor
  · intro zero
    have each := (Finset.sum_eq_zero_iff_of_nonneg
      (fun (i : Fin n) (_ : i ∈ Finset.univ) => sq_nonneg ‖x i‖)).mp zero
    funext i
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (each i (Finset.mem_univ _)))
  rintro rfl
  simp

theorem realCoordinates (n : ℕ) : definition_10_1_6 (formula_10_13 (n := n)) := by
  have same : formula_10_13 (n := n) = formula_10_14 (K := ℝ) (n := n) := by
    funext x y
    simp [formula_10_13, formula_10_14]
  rw [same]
  exact example_10_1_10 ℝ n

theorem p062_l42 : definition_10_1_6 (formula_10_13 (n := 3)) := realCoordinates 3

abbrev HermitianFormAxioms := @definition_10_1_5
abbrev ConjugateHomogeneity := @p062_l20
abbrev SecondArgumentAdditivity := @p062_l25
abbrev RealHermitianDiagonal := @p062_l31
abbrev NonnegativeForm := @p062_l32
abbrev NondegenerateForm := @p062_l34
abbrev SymmetryOverRealScalars := @p062_l36
abbrev ThreeDimensionalDotProduct := @p062_l42
abbrev InnerProductAxioms := @definition_10_1_6
abbrev RealCoordinateProduct := @formula_10_13
abbrev HermitianCoordinateProduct := @formula_10_14
abbrev CoordinateInnerProduct := @example_10_1_10

end
end Zorich.MathematicalAnalysis2.Chapter10
