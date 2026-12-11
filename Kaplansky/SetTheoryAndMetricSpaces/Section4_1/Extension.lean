import Kaplansky.SetTheoryAndMetricSpaces.Section4_1.Exercises

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section4_1
open Set

theorem exercise_18 (S : Set ℝ) (f : S → ℝ) (hf : Isometry f) :
    ∃ F : ℝ → ℝ, Isometry F ∧ Function.Surjective F ∧ ∀ x : S, F x.val = f x := by
  classical
  cases isEmpty_or_nonempty S with
  | inl h => exact ⟨id, isometry_id, Function.surjective_id, fun x => isEmptyElim x⟩
  | inr h =>
    let a : S := Classical.choice h
    let P : ℝ → ℝ := fun x => f a + (x-a.val)
    let N : ℝ → ℝ := fun x => f a - (x-a.val)
    have hP : Isometry P ∧ Function.Surjective P := by
      constructor
      · apply Isometry.of_dist_eq
        intro x y
        simp only [P, Real.dist_eq]
        congr 1; ring
      · intro y; exact ⟨y-f a+a.val, by dsimp [P]; ring⟩
    have hN : Isometry N ∧ Function.Surjective N := by
      constructor
      · apply Isometry.of_dist_eq
        intro x y
        simp only [N, Real.dist_eq]
        rw [show (f a-(x-a.val))-(f a-(y-a.val)) = -(x-y) by ring, abs_neg]
      · intro y; exact ⟨f a+a.val-y, by dsimp [N]; ring⟩
    by_cases hs : ∀ b : S, b = a
    · exact ⟨P, hP.1, hP.2, fun x => by rw [hs x]; simp [P]⟩
    push Not at hs
    obtain ⟨b, hb⟩ := hs
    have hne : b.val ≠ a.val := fun hh => hb (Subtype.ext hh)
    have hu := hf.dist_eq b a
    change |f b-f a| = |b.val-a.val| at hu
    rcases abs_eq_abs.mp hu with hu | hu
    · refine ⟨P, hP.1, hP.2, ?_⟩
      intro x
      have hx := hf.dist_eq x a
      have hy := hf.dist_eq x b
      change |f x-f a| = |x.val-a.val| at hx
      change |f x-f b| = |x.val-b.val| at hy
      dsimp [P]
      rcases abs_eq_abs.mp hx with hx | hx <;>
        rcases abs_eq_abs.mp hy with hy | hy <;>
        rcases lt_or_gt_of_ne hne with hn | hn <;> linarith
    · refine ⟨N, hN.1, hN.2, ?_⟩
      intro x
      have hx := hf.dist_eq x a
      have hy := hf.dist_eq x b
      change |f x-f a| = |x.val-a.val| at hx
      change |f x-f b| = |x.val-b.val| at hy
      dsimp [N]
      rcases abs_eq_abs.mp hx with hx | hx <;>
        rcases abs_eq_abs.mp hy with hy | hy <;>
        rcases lt_or_gt_of_ne hne with hn | hn <;> linarith
abbrev ExtendRealSubsetIsometry := exercise_18

end Kaplansky.SetTheoryAndMetricSpaces.Section4_1
