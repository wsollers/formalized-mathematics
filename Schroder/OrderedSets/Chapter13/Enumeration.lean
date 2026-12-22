import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Logic.Function.Iterate
import Schroder.OrderedSets.Chapter01.Basics
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.Instances.Real.Lemmas

namespace Schroder.OrderedSets.Chapter13

open Filter
open scoped Topology
variable {P : Type*} [PartialOrder P]

-- Use cover paths for components in the finite enumeration setting.
def definition_13_3 (g : P → ℕ) : Prop :=
  Monotone g ∧ (∀ x y, x ⋖ y → g y = g x + 1) ∧ (∀ x, 1 ≤ g x) ∧
    ∀ x, ∃ b, g b = 1 ∧ Relation.ReflTransGen (fun a b : P => a ⋖ b ∨ b ⋖ a) b x
abbrev NormalizedGrading := @definition_13_3

private theorem grade_le {f g : P → ℕ} (hf : definition_13_3 f) (hg : definition_13_3 g)
    (x : P) : f x ≤ g x := by
  obtain ⟨b, hb, path⟩ := hf.2.2.2 x
  induction path with
  | refl => exact hb.le.trans (hg.2.2.1 b)
  | @tail y z _ step ih =>
    rcases step with yz | zy
    · rw [hf.2.1 _ _ yz, hg.2.1 _ _ yz]
      exact Nat.succ_le_succ ih
    · rw [hf.2.1 _ _ zy, hg.2.1 _ _ zy] at ih
      exact Nat.le_of_succ_le_succ ih

theorem proposition_13_4 {f g : P → ℕ} (hf : definition_13_3 f) (hg : definition_13_3 g) :
    f = g := funext fun x => le_antisymm (grade_le hf hg x) (grade_le hg hf x)
abbrev UniqueNormalizedGrading := @proposition_13_4

def definition_13_5 (n k : ℕ) : Set (PartialOrder (Fin n)) :=
  {o | ∃ g : Fin n → ℕ, @definition_13_3 (Fin n) o g ∧ ∀ x, g x ≤ k}
abbrev OrdersWithBoundedGrades := definition_13_5

theorem p344_l35 (n k : ℕ) : definition_13_5 n k ⊆ definition_13_5 n (k + 1) := by
  rintro o ⟨g, hg, h⟩
  exact ⟨g, hg, fun x => (h x).trans (Nat.le_succ k)⟩
abbrev IncreasingLevelBudget := p344_l35

noncomputable def definition_13_8 (a : ℕ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (fun n => a n / (Nat.factorial n : ℝ))
noncomputable abbrev ExponentialGeneratingSeries := definition_13_8

def definition_13_12 (a b : ℕ → ℝ) : Prop := Tendsto (fun n => a n / b n) atTop (𝓝 1)
abbrev AsymptoticallyEqual := definition_13_12

theorem exercise_13_16 (e : P ≃o P) (k : ℕ) (b x : P) :
    b ≤ x ↔ (⇑e)^[k] b ≤ (⇑e)^[k] x := by
  induction k generalizing b x with
  | zero => exact Iff.rfl
  | succ k ih => exact e.le_iff_le.symm.trans (ih (e b) (e x))
abbrev OrbitComparison := @exercise_13_16

theorem exercise_13_17 (f a b : ℝ) (h : a ≤ b) (k : (b - a) / 2 ≤ f) :
    (f + a)^2 + b^2 ≤ (f + (a + b) / 2)^2 + ((a + b) / 2)^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
abbrev AveragingInequality := exercise_13_17

def p342_l07 (g : P → ℕ) (k : ℕ) := {x | g x = k}
abbrev GradeLevel := @p342_l07

def definition_13_6_corrected (n k : ℕ) : Set ((Fin n → Fin k) × PartialOrder (Fin n)) :=
  {z | letI : PartialOrder (Fin n) := z.2
       ∀ x y : Fin n, x ⋖ y → (z.1 y).val = (z.1 x).val + 1}
abbrev LevelledOrders := definition_13_6_corrected

noncomputable def definition_13_10 (k : ℕ) : PowerSeries ℝ × PowerSeries ℝ × PowerSeries ℝ :=
  let c := definition_13_8 (fun n => Nat.card (definition_13_6_corrected n k))
  let g := definition_13_8 (fun n => Nat.card (definition_13_5 n k))
  (c, g, c⁻¹)
noncomputable abbrev GradedSeries := definition_13_10

end Schroder.OrderedSets.Chapter13
