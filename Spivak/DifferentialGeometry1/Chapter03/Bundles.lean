import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Data.Real.Basic

noncomputable section
namespace Spivak.DifferentialGeometry1.Chapter03
open Function
variable {B X F : Type*} [TopologicalSpace B] [TopologicalSpace X]

/-- Projection fiber over a point. -/
abbrev p086_l21 (π : X → B) (p : B) := ↥(π ⁻¹' {p})
abbrev Fiber := @p086_l21

/-- Product fibers are naturally copies of the model space. -/
def p087_l02 (F : Type*) (p : B) : Fiber (@Prod.fst B F) p ≃ F where
  toFun e := e.val.2
  invFun v := ⟨(p, v), rfl⟩
  left_inv e := Subtype.ext (Prod.ext (show p = e.val.1 from Eq.symm e.property) rfl)
  right_inv _ := rfl
abbrev ProductFiber := @p087_l02

/-- Continuous right inverse of the projection. -/
def p097_l08 (π : X → B) (s : B → X) := Continuous s ∧ LeftInverse π s
abbrev ContinuousSection := @p097_l08

/-- A section determines distinct points above distinct base points. -/
theorem p097_l08_inj {π : X → B} {s : B → X} (h : ContinuousSection π s) : Injective s := h.2.injective
abbrev SectionInjective := @p097_l08_inj

/-- Test for equally oriented bases, given their change matrix. -/
def p099_l30 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop := 0 < A.det
abbrev PositiveChange := @p099_l30

/-- Composition of positive changes is positive. -/
theorem p099_l32 {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (ha : PositiveChange A) (hb : PositiveChange B) :
    PositiveChange (A * B) := by
  change 0 < (A * B).det
  rw [Matrix.det_mul]
  exact mul_pos ha hb
abbrev PositiveChangeTransitive := @p099_l32

end Spivak.DifferentialGeometry1.Chapter03
