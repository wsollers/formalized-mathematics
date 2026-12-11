import Kaplansky.SetTheoryAndMetricSpaces.Section4_1.Exercises

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section4_1
open Set
open scoped Classical
universe u

theorem exercise_10 : ∃ a b c : ℝ, (dist a b)^2 + (dist b c)^2 < (dist a c)^2 := by
  refine ⟨0, 1, 2, ?_⟩
  norm_num [Real.dist_eq]
abbrev SquaredMetricCounterexample := exercise_10

theorem exercise_11 (α : Type u) (m₁ m₂ : MetricSpace α) :
    (∃ m : MetricSpace α, ∀ a b, @dist α m.toDist a b =
      @dist α m₁.toDist a b + @dist α m₂.toDist a b) ∧
    (∃ m : MetricSpace α, ∀ a b, @dist α m.toDist a b =
      max (@dist α m₁.toDist a b) (@dist α m₂.toDist a b)) ∧
    (∃ p q : MetricSpace (Fin 3), ¬ ∃ m : MetricSpace (Fin 3), ∀ a b,
      @dist _ m.toDist a b = min (@dist _ p.toDist a b) (@dist _ q.toDist a b)) := by
  have h₁ := @dist_triangle α m₁.toPseudoMetricSpace
  have h₂ := @dist_triangle α m₂.toPseudoMetricSpace
  have n₁ := @dist_nonneg α m₁.toPseudoMetricSpace
  have n₂ := @dist_nonneg α m₂.toPseudoMetricSpace
  constructor
  · let m : MetricSpace α := {
      dist a b := @dist α m₁.toDist a b + @dist α m₂.toDist a b
      dist_self a := by simp only [@dist_self α m₁.toPseudoMetricSpace, @dist_self α m₂.toPseudoMetricSpace, add_zero]
      dist_comm a b := by rw [@dist_comm α m₁.toPseudoMetricSpace a b, @dist_comm α m₂.toPseudoMetricSpace a b]
      dist_triangle a b c := by linarith [h₁ a b c, h₂ a b c]
      eq_of_dist_eq_zero := by
        intro a b hh
        apply @eq_of_dist_eq_zero α m₁ a b
        have := n₁ (x := a) (y := b)
        have := n₂ (x := a) (y := b)
        linarith }
    exact ⟨m, fun _ _ => rfl⟩
  constructor
  · let m : MetricSpace α := {
      dist a b := max (@dist α m₁.toDist a b) (@dist α m₂.toDist a b)
      dist_self a := by simp only [@dist_self α m₁.toPseudoMetricSpace, @dist_self α m₂.toPseudoMetricSpace, max_self]
      dist_comm a b := by rw [@dist_comm α m₁.toPseudoMetricSpace a b, @dist_comm α m₂.toPseudoMetricSpace a b]
      dist_triangle a b c := max_le
        ((h₁ a b c).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
        ((h₂ a b c).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
      eq_of_dist_eq_zero := by
        intro a b hh
        apply @eq_of_dist_eq_zero α m₁ a b
        exact le_antisymm ((le_max_left _ _).trans_eq hh) (n₁ (x := a) (y := b)) }
    exact ⟨m, fun _ _ => rfl⟩
  · let f : Fin 3 → ℝ := ![0,1,3]
    let g : Fin 3 → ℝ := ![0,2,3]
    have hf : Function.Injective f := by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp_all [f]
    have hg : Function.Injective g := by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp_all [g]
    let p := MetricSpace.induced f hf inferInstance
    let q := MetricSpace.induced g hg inferInstance
    refine ⟨p, q, ?_⟩
    rintro ⟨m, hm⟩
    have hh := @dist_triangle _ m.toPseudoMetricSpace 0 1 2
    rw [hm 0 2, hm 0 1, hm 1 2] at hh
    change min (dist (0:ℝ) 3) (dist (0:ℝ) 3) ≤
      min (dist (0:ℝ) 1) (dist (0:ℝ) 2) + min (dist (1:ℝ) 3) (dist (2:ℝ) 3) at hh
    norm_num [Real.dist_eq] at hh
abbrev CombiningMetrics := exercise_11

end Kaplansky.SetTheoryAndMetricSpaces.Section4_1
