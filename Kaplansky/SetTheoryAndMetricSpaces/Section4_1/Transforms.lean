import Kaplansky.SetTheoryAndMetricSpaces.Section4_1.Exercises
import Mathlib.Tactic.Positivity

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section4_1
open Set
open scoped Classical
universe u

theorem exercise_9 {α : Type u} [base : MetricSpace α] :
    (∃ m : MetricSpace α, ∀ a b, @dist α m.toDist a b = Real.sqrt (@dist α base.toDist a b)) ∧
    (∃ m : MetricSpace α, ∀ a b, @dist α m.toDist a b =
      @dist α base.toDist a b / (1 + @dist α base.toDist a b)) ∧
    (∃ m : MetricSpace α, ∀ a b, @dist α m.toDist a b = min (@dist α base.toDist a b) 1) := by
  have make (f : ℝ → ℝ) (h0 : f 0 = 0) (hp : ∀ x, 0 < x → 0 < f x)
      (hm : MonotoneOn f (Ici 0))
      (hs : ∀ a b, 0 ≤ a → 0 ≤ b → f (a+b) ≤ f a + f b) :
      ∃ m : MetricSpace α, ∀ a b, @dist α m.toDist a b = f (@dist α base.toDist a b) := by
    let m : MetricSpace α := {
      dist a b := f (dist a b)
      dist_self a := by simp [h0]
      dist_comm a b := by rw [dist_comm]
      dist_triangle a b c :=
        (hm dist_nonneg (add_nonneg dist_nonneg dist_nonneg) (dist_triangle a b c)).trans
          (hs _ _ dist_nonneg dist_nonneg)
      eq_of_dist_eq_zero := by
        intro a b hh
        by_contra hn
        exact (hp _ (dist_pos.mpr hn)).ne' hh }
    exact ⟨m, fun _ _ => rfl⟩
  refine ⟨make Real.sqrt Real.sqrt_zero (fun _ h => Real.sqrt_pos.mpr h)
    (fun _ _ _ _ h => Real.sqrt_le_sqrt h) ?_, ?_, ?_⟩
  · intro a b ha hb
    have h1 := Real.sq_sqrt ha
    have h2 := Real.sq_sqrt hb
    have h3 := Real.sq_sqrt (add_nonneg ha hb)
    have h4 := Real.sqrt_nonneg a
    have h5 := Real.sqrt_nonneg b
    have h6 := Real.sqrt_nonneg (a+b)
    nlinarith [mul_nonneg h4 h5]
  · refine make (fun x => x / (1+x)) (by norm_num) ?_ ?_ ?_
    · intro x hx; exact div_pos hx (by linarith)
    · intro a ha b hb hab
      change 0 ≤ a at ha
      change 0 ≤ b at hb
      apply (div_le_div_iff₀ (by linarith : 0 < 1+a) (by linarith : 0 < 1+b)).mpr
      nlinarith
    · intro a b ha hb
      rw [add_div]
      exact add_le_add
        (div_le_div_of_nonneg_left ha (by linarith) (by linarith))
        (div_le_div_of_nonneg_left hb (by linarith) (by linarith))
  · refine make (fun x => min x 1) (by norm_num) ?_ ?_ ?_
    · intro x hx; exact lt_min hx (by norm_num)
    · intro a _ b _ hab; exact min_le_min_right 1 hab
    · intro a b ha hb
      by_cases h1 : a ≤ 1 <;> by_cases h2 : b ≤ 1
      · rw [min_eq_left h1, min_eq_left h2]
        exact min_le_left (a+b) 1
      · rw [min_eq_left h1, min_eq_right (le_of_not_ge h2)]
        exact (min_le_right _ _).trans (by linarith)
      · rw [min_eq_right (le_of_not_ge h1), min_eq_left h2]
        exact (min_le_right _ _).trans (by linarith)
      · rw [min_eq_right (le_of_not_ge h1), min_eq_right (le_of_not_ge h2)]
        exact (min_le_right _ _).trans (by norm_num)
abbrev ThreeMetricTransforms := @exercise_9

end Kaplansky.SetTheoryAndMetricSpaces.Section4_1
