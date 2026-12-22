import Mathlib.LinearAlgebra.Orientation
import Mathlib.Data.Real.Basic

noncomputable section
namespace Lee.IntroductionToSmoothManifolds.Chapter15

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}

def p396_l38 (e f : Module.Basis (Fin n) ℝ V) : Prop := 0 < f.det e
abbrev ConsistentOrientation := @p396_l38

abbrev p397_l06 (e : Module.Basis (Fin n) ℝ V) := e.orientation
abbrev BasisOrientation := @p397_l06

theorem p397_l09 (e f : Module.Basis (Fin n) ℝ V) : p396_l38 e f ↔ e.orientation = f.orientation :=
  (f.orientation_eq_iff_det_pos e).symm.trans eq_comm
abbrev ConsistencyIffEqualOrientation := @p397_l09

theorem exercise_15_1 [NeZero n] (e : Module.Basis (Fin n) ℝ V) :
    Equivalence (p396_l38 (n := n) (V := V)) ∧
    ∃ f : Module.Basis (Fin n) ℝ V, ¬p396_l38 e f ∧ ∀ g, p396_l38 g e ∨ p396_l38 g f := by
  constructor
  · exact ⟨fun x => (p397_l09 x x).mpr rfl,
      fun {x y} h => (p397_l09 y x).mpr ((p397_l09 x y).mp h).symm,
      fun {x y z} h k => (p397_l09 x z).mpr (((p397_l09 x y).mp h).trans ((p397_l09 y z).mp k))⟩
  · refine ⟨e.adjustToOrientation (-e.orientation), ?_, ?_⟩
    · rw [p397_l09, e.orientation_adjustToOrientation]
      exact Module.Ray.ne_neg_self _
    · intro g
      rw [p397_l09, p397_l09, e.orientation_adjustToOrientation]
      exact e.orientation_eq_or_eq_neg g.orientation
abbrev TwoOrientationClasses := @exercise_15_1

end Lee.IntroductionToSmoothManifolds.Chapter15
