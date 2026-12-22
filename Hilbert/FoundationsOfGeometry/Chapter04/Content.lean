import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Hilbert.FoundationsOfGeometry.Chapter04

def p043_l20 {Polygon Triangle : Type*} (decomposes : Polygon → List Triangle → Prop)
    (congruent : Triangle → Triangle → Prop) (P Q : Polygon) : Prop :=
  ∃ first second, decomposes P first ∧ decomposes Q second ∧ List.Forall₂ congruent first second
abbrev Equidecomposable := @p043_l20

-- Work with dissection classes; do not assume cancellativity.
variable {Piece : Type*} [AddCommMonoid Piece]

def p043_l23 (P Q : Piece) : Prop := ∃ extra, P + extra = Q + extra
abbrev EqualContent := @p043_l23

theorem p043_l26 (P Q R S : Piece) (whole : P + R = Q + S) (removed : R = S) :
    p043_l23 P Q := ⟨R, by rwa [← removed] at whole⟩
abbrev SubtractEquidecomposablePieces := @p043_l26

theorem theorem_24_content {P Q R : Piece} (left : p043_l23 P R) (right : p043_l23 Q R) :
    p043_l23 P Q := by
  obtain ⟨A, first⟩ := left
  obtain ⟨B, second⟩ := right
  refine ⟨A + B, ?_⟩
  calc
    P + (A + B) = (P + A) + B := (add_assoc _ _ _).symm
    _ = (R + A) + B := by rw [first]
    _ = (R + B) + A := add_right_comm _ _ _
    _ = (Q + B) + A := by rw [second]
    _ = Q + (A + B) := by rw [add_assoc, add_comm B A]
abbrev CombineContentWitnesses := @theorem_24_content

noncomputable def p046_l35 (base height : ℝ) : ℝ := base * height / 2
noncomputable abbrev TriangleMeasure := p046_l35

theorem p047_l07 {a b ha hb : ℝ} (proportion : a * ha = b * hb) :
    p046_l35 a ha = p046_l35 b hb := by unfold p046_l35; rw [proportion]
abbrev ChangeBase := @p047_l07

theorem theorem_26_measure (base height : ℝ) : p046_l35 base height = base * (height / 2) := by
  unfold p046_l35
  ring
abbrev HalfAltitudeParallelogramMeasure := theorem_26_measure

theorem theorem_29_fan (bases : List ℝ) (height : ℝ) :
    p046_l35 bases.sum height = (bases.map fun base => p046_l35 base height).sum := by
  induction bases with
  | nil => simp [p046_l35]
  | cons base rest inductionHypothesis =>
    rw [List.sum_cons, List.map_cons, List.sum_cons, ← inductionHypothesis]
    unfold p046_l35
    ring
abbrev CommonAltitudeSubdivision := theorem_29_fan

noncomputable def p048_l39 (triangles : List (ℝ × ℝ)) : ℝ :=
  (triangles.map fun dimensions => p046_l35 dimensions.1 dimensions.2).sum
noncomputable abbrev TriangulationMeasure := p048_l39

theorem theorem_30_forward (measure : Piece →+ ℝ) {P Q : Piece} (equal : p043_l23 P Q) :
    measure P = measure Q := by
  obtain ⟨extra, same⟩ := equal
  have measured := congrArg measure same
  rw [map_add, map_add] at measured
  exact add_right_cancel measured
abbrev ContentPreservesAdditiveMeasure := @theorem_30_forward

theorem theorem_28_measure {base first second : ℝ} (positive : 0 < base)
    (same : p046_l35 base first = p046_l35 base second) : first = second := by
  unfold p046_l35 at same
  apply mul_left_cancel₀ positive.ne'
  linarith
abbrev RecoverAltitude := @theorem_28_measure

theorem theorem_31_measure {whole remaining removed : ℝ} (sum : whole = remaining + removed)
    (positive : 0 < removed) : remaining < whole := by linarith
abbrev RemovingPositiveTriangleDecreasesMeasure := @theorem_31_measure

end Hilbert.FoundationsOfGeometry.Chapter04
