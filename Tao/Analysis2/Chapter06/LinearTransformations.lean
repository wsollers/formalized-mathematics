import Tao.Analysis2.Chapter06.RowVectors
import Tao.Analysis2.Chapter04.TrigonometricPeriod

/-! Definition 6.1.6 and Examples 6.1.7–9, PDF 128.
Linearity consists of the two stated identities. The rotation
description follows from adding a quarter turn to the polar angle. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Chapter04

variable {n m p : ℕ} [NeZero n] [NeZero m] [NeZero p]

def definition_6_1_6 (T : RowVector n → RowVector m) :=
  (∀ x y, T (x+y) = T x + T y) ∧ (∀ x (c : ℝ), T (c • x) = c • T x)

abbrev LinearTransformation := @definition_6_1_6

variable {T : RowVector n → RowVector m} {S : RowVector p → RowVector n}

def asLinearMap (h : LinearTransformation T) : RowVector n →ₗ[ℝ] RowVector m where
  toFun := T
  map_add' := h.1
  map_smul' c x := h.2 x c

theorem example_6_1_7 : LinearTransformation (fun x : RowVector 3 => (5:ℝ) • x) :=
  ⟨fun x y => smul_add _ x y,fun x c => smul_comm (5:ℝ) c x⟩

abbrev DilationLinear := example_6_1_7

def quarterTurn (x : RowVector 2) : RowVector 2 := !₂[-x 1,x 0]

def polarRow (r θ : ℝ) : RowVector 2 := !₂[r * Real.cos θ,r * Real.sin θ]

theorem quarterTurnAngle (r θ : ℝ) :
    quarterTurn (polarRow r θ) = polarRow r (θ + firstSineZero/2) := by
  ext i
  fin_cases i <;> simp [quarterTurn,polarRow,(theorem_4_7_2_d θ _).1,
    exercise_4_7_3_hint.1,exercise_4_7_3_hint.2.1,exercise_4_7_3_hint.2.2]

theorem example_6_1_8 : LinearTransformation quarterTurn ∧
    quarterTurn !₂[1,0] = !₂[0,1] ∧ quarterTurn !₂[0,1] = !₂[-1,0] ∧
    ∀ r θ, quarterTurn (polarRow r θ) = polarRow r (θ + firstSineZero/2) := by
  refine ⟨⟨fun x y => ?_,fun x c => ?_⟩,?_,?_,quarterTurnAngle⟩ <;>
    ext i <;> fin_cases i <;> simp [quarterTurn,add_comm]

abbrev CounterclockwiseQuarterTurn := example_6_1_8

def planeProjection (x : RowVector 3) : RowVector 2 := !₂[x 0,x 1]
def planeInclusion (x : RowVector 2) : RowVector 3 := !₂[x 0,x 1,0]

theorem example_6_1_9 (n : ℕ) [NeZero n] : LinearTransformation planeProjection ∧
    LinearTransformation planeInclusion ∧ LinearTransformation (id : RowVector n → RowVector n) := by
  refine ⟨⟨fun x y => ?_,fun x c => ?_⟩,⟨fun x y => ?_,fun x c => ?_⟩,
    ⟨fun _ _ => rfl,fun _ _ => rfl⟩⟩ <;>
    ext i <;> fin_cases i <;> simp [planeProjection,planeInclusion]

abbrev ProjectionInclusionIdentity := example_6_1_9

theorem exercise_6_1_2 (hT : LinearTransformation T) (hS : LinearTransformation S) :
    LinearTransformation (T ∘ S) := by
  constructor
  · intro x y
    rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,hS.1,hT.1]
  · intro x c
    rw [Function.comp_apply,Function.comp_apply,hS.2,hT.2]

abbrev CompositionLinear := @exercise_6_1_2

end

end Tao.Analysis2.Chapter06
