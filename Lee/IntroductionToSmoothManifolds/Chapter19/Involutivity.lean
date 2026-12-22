import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Data.Real.Basic

noncomputable section
namespace Lee.IntroductionToSmoothManifolds.Chapter19

variable {ι : Type*} {L : ι → Type*} [∀ U, LieRing (L U)] [∀ U, LieAlgebra ℝ (L U)]

def p510_l11 (D : ∀ U, Submodule ℝ (L U)) : Prop :=
  ∀ U, ∀ X Y : L U, X ∈ D U → Y ∈ D U → ⁅X, Y⁆ ∈ D U
abbrev InvolutiveSections := @p510_l11

def p510_l19 (D : ∀ U, Submodule ℝ (L U)) (h : p510_l11 D) (whole : ι) : LieSubalgebra ℝ (L whole) where
  toSubmodule := D whole
  lie_mem' := fun hx hy => h whole _ _ hx hy
abbrev SectionsFormLieSubalgebra := @p510_l19

theorem p511_l19 {V : Type*} [AddCommGroup V] [Module ℝ V] (D : Submodule ℝ V)
    {X Y bracket : V} (hx : X ∈ D) (hy : Y ∈ D) (hb : bracket ∈ D) (a b c d : ℝ) :
    (a * b) • bracket + (a * c) • Y - (b * d) • X ∈ D :=
  D.sub_mem (D.add_mem (D.smul_mem _ hb) (D.smul_mem _ hy)) (D.smul_mem _ hx)
abbrev FrameBracketSummand := @p511_l19

end Lee.IntroductionToSmoothManifolds.Chapter19
