import Kaplansky.SetTheoryAndMetricSpaces.Section4_1.Exercises

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section4_1
open Set

theorem exercise_12 (x₀ : ℝ) :
    (∀ f : ℝ → ℝ, (Isometry f ∧ f x₀ = x₀) ↔
      f = id ∨ f = fun x => 2*x₀-x) ∧ (id : ℝ → ℝ) ≠ (fun x => 2*x₀-x) := by
  constructor
  · intro f
    constructor
    · rintro ⟨hf, hfix⟩
      have hu := hf.dist_eq (x₀+1) x₀
      simp only [Real.dist_eq, hfix] at hu
      rcases abs_eq_abs.mp hu with hu | hu
      · left
        funext x
        have ha := hf.dist_eq x x₀
        have hb := hf.dist_eq x (x₀+1)
        simp only [Real.dist_eq, hfix] at ha hb
        rcases abs_eq_abs.mp ha with ha | ha <;>
          rcases abs_eq_abs.mp hb with hb | hb <;> dsimp [id] <;> linarith
      · right
        funext x
        have ha := hf.dist_eq x x₀
        have hb := hf.dist_eq x (x₀+1)
        simp only [Real.dist_eq, hfix] at ha hb
        rcases abs_eq_abs.mp ha with ha | ha <;>
          rcases abs_eq_abs.mp hb with hb | hb <;> linarith
    · rintro (rfl | rfl)
      · exact ⟨isometry_id, rfl⟩
      · constructor
        · apply Isometry.of_dist_eq
          intro a b
          simp only [Real.dist_eq]
          rw [show (2*x₀-a)-(2*x₀-b) = -(a-b) by ring, abs_neg]
        · dsimp; ring
  · intro he
    have hh := congrFun he (x₀+1)
    dsimp at hh
    linarith
abbrev RealIsometriesFixingPoint := exercise_12

end Kaplansky.SetTheoryAndMetricSpaces.Section4_1
