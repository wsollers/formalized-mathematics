import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Segre
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Levi

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 Chapter02 Complex
open scoped ComplexConjugate

def indefiniteQuadric (p : Space 3) : ℝ :=
  normSq (p 0) - normSq (p 1) - (p 2).im

private def realCoordinate (i : Fin 3) : Space 3 →L[ℝ] ℝ :=
  reCLM.comp (ContinuousLinearMap.proj i)

private def imagCoordinate (i : Fin 3) : Space 3 →L[ℝ] ℝ :=
  imCLM.comp (ContinuousLinearMap.proj i)

private theorem squareDerivative (L : Space 3 →L[ℝ] ℝ) (p : Space 3) :
    HasFDerivAt (fun x => L x * L x) ((2 * L p) • L) p := by
  simpa [two_mul, add_smul] using! L.hasFDerivAt.mul L.hasFDerivAt

private theorem quadricDerivative (p : Space 3) :
    fderiv ℝ indefiniteQuadric p =
      (2 * realCoordinate 0 p) • realCoordinate 0 + (2 * imagCoordinate 0 p) • imagCoordinate 0 -
      ((2 * realCoordinate 1 p) • realCoordinate 1 + (2 * imagCoordinate 1 p) • imagCoordinate 1) -
      imagCoordinate 2 := by
  exact ((((squareDerivative (realCoordinate 0) p).add (squareDerivative (imagCoordinate 0) p)).sub
    ((squareDerivative (realCoordinate 1) p).add (squareDerivative (imagCoordinate 1) p))).sub
      (imagCoordinate 2).hasFDerivAt).fderiv


private theorem quadricHessian (p v w : Space 3) :
    p058_l58 indefiniteQuadric p v w =
      2 * (v 0).re * (w 0).re + 2 * (v 0).im * (w 0).im -
      (2 * (v 1).re * (w 1).re + 2 * (v 1).im * (w 1).im) := by
  have term (L : Space 3 →L[ℝ] ℝ) :=
    (L.hasFDerivAt (x := p)).const_mul (2 : ℝ) |>.smul_const L
  have h := (((term (realCoordinate 0)).add (term (imagCoordinate 0))).sub
    ((term (realCoordinate 1)).add (term (imagCoordinate 1)))).sub_const (imagCoordinate 2)
  unfold p058_l58
  rw [funext quadricDerivative]
  exact congrArg (fun F : Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ => F v w) h.fderiv

theorem quadricLevi (p v w : Space 3) :
    p066_l90 indefiniteQuadric p v w = conj (v 0) * w 0 - conj (v 1) * w 1 := by
  unfold p066_l90 p067_l08
  dsimp [p063_l03]
  rw [quadricHessian, quadricHessian, quadricHessian, quadricHessian]
  apply Complex.ext <;> simp <;> ring


theorem quadricTangent (p v : Space 3) :
    v ∈ p064_l110 indefiniteQuadric p ↔
      v 2 = 2 * I * (conj (p 0) * v 0 - conj (p 1) * v 1) := by
  change fderiv ℝ indefiniteQuadric p v = 0 ∧ fderiv ℝ indefiniteQuadric p (I • v) = 0 ↔ _
  rw [quadricDerivative, Complex.ext_iff]
  simp [realCoordinate, imagCoordinate]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

/-- Lift the two free coordinates to the complex tangent space. -/
def quadricLift (p : Space 3) (a b : ℂ) : p064_l110 indefiniteQuadric p :=
  ⟨![a,b,2 * I * (conj (p 0) * a - conj (p 1) * b)], (quadricTangent p _).mpr rfl⟩


/-- Example 6.8.2. In the two free coordinates the Levi form has
one positive square and one negative square. -/
theorem example_6_8_2_levi (p : Space 3) :
    (∃ u : p064_l110 indefiniteQuadric p, 0 < p066_l71 indefiniteQuadric p u) ∧
    (∃ u : p064_l110 indefiniteQuadric p, p066_l71 indefiniteQuadric p u < 0) ∧
    ∀ v ∈ p064_l110 indefiniteQuadric p,
      (∀ w ∈ p064_l110 indefiniteQuadric p, p066_l90 indefiniteQuadric p w v = 0) → v = 0 := by
  refine ⟨⟨quadricLift p 1 0, ?_⟩, ⟨quadricLift p 0 1, ?_⟩, ?_⟩
  · simp [p066_l71, quadricLevi, quadricLift]
  · simp [p066_l71, quadricLevi, quadricLift]
  intro v tangent radical
  have first : v 0 = 0 := by
    simpa [quadricLevi, quadricLift] using radical _ (quadricLift p 1 0).property
  have second : v 1 = 0 := by
    simpa [quadricLevi, quadricLift] using radical _ (quadricLift p 0 1).property
  have last := (quadricTangent p v).mp tangent
  rw [first, second] at last
  simp only [mul_zero, sub_self] at last
  funext i
  fin_cases i
  · exact first
  · exact second
  · exact last
abbrev IndefiniteNondegenerateLevi := example_6_8_2_levi


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
