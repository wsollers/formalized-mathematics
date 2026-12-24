import Zorich.MathematicalAnalysis2.Chapter09.Contractions

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Function

variable {X : Type*} [MetricSpace X]

-- PDF 57:4–7. The strict inequality must concern distinct points.
theorem exercise_9_7_1_obstruction [Nonempty X] (f : X → X) :
    ¬ ∀ x y, dist (f x) (f y) < dist x y := by
  obtain ⟨x⟩ := ‹Nonempty X›
  intro shrink
  simpa using shrink x x

-- The half-line provides a complete space. Adding the reciprocal
-- shortens each nonzero distance by a factor that depends on the pair.
theorem exercise_9_7_1_corrected :
    CompleteSpace (Ici (1 : ℝ)) ∧ Nonempty (Ici (1 : ℝ)) ∧
      ∃ f : Ici (1 : ℝ) → Ici (1 : ℝ),
        (∀ x y, x ≠ y → dist (f x) (f y) < dist x y) ∧
        (¬ ∃ a, definition_9_7_1 f a) ∧ ¬ definition_9_7_2 f := by
  have positive (x : Ici (1 : ℝ)) : 0 < x.val := zero_lt_one.trans_le x.property
  let f : Ici (1 : ℝ) → Ici (1 : ℝ) :=
    fun x => ⟨x.val + x.val⁻¹, x.property.trans
      (le_add_of_nonneg_right (inv_pos.mpr (positive x)).le)⟩
  have noFixed : ¬ ∃ a, definition_9_7_1 f a := by
    rintro ⟨a, fixed⟩
    have same : a.val + a.val⁻¹ = a.val := congrArg Subtype.val (show f a = a from fixed)
    exact (lt_add_of_pos_right a.val (inv_pos.mpr (positive a))).ne same.symm
  letI : Nonempty (Ici (1 : ℝ)) := ⟨⟨1, self_mem_Ici⟩⟩
  letI : CompleteSpace (Ici (1 : ℝ)) := isClosed_Ici.isComplete.completeSpace_coe
  refine ⟨inferInstance, inferInstance, f, ?_, noFixed, ?_⟩
  · intro x y distinct
    have product : 1 ≤ x.val * y.val := one_le_mul_of_one_le_of_one_le x.property y.property
    have factor : 0 ≤ 1 - (x.val * y.val)⁻¹ :=
      sub_nonneg.mpr (inv_le_one_of_one_le₀ product)
    have smaller : 1 - (x.val * y.val)⁻¹ < 1 :=
      sub_lt_self _ (inv_pos.mpr (zero_lt_one.trans_le product))
    have difference : (f x).val - (f y).val = (1 - (x.val * y.val)⁻¹) * (x.val-y.val) := by
      have first := (positive x).ne'
      have second := (positive y).ne'
      dsimp [f]
      field_simp
      ring
    calc
      dist (f x) (f y) = (1 - (x.val * y.val)⁻¹) * dist x y := by
        change dist (f x).val (f y).val = _ * dist x.val y.val
        rw [Real.dist_eq, Real.dist_eq, difference, abs_mul, abs_of_nonneg factor]
      _ < dist x y := mul_lt_of_lt_one_left (dist_pos.mpr distinct) smaller
  rintro ⟨q, contracts⟩
  obtain ⟨a, fixed, _⟩ := theorem_9_7_corrected contracts
  exact noFixed ⟨a, fixed⟩

-- PDF 57:8–10. Even the first iterate contracts on the empty space.
theorem exercise_9_7_2_a_obstruction :
    CompleteSpace (∅ : Set ℝ) ∧ ∃ f : (∅ : Set ℝ) → (∅ : Set ℝ),
      (∃ n : ℕ, 0 < n ∧ definition_9_7_2 (f^[n])) ∧
      ¬ ∃ a, definition_9_7_1 f a := by
  obtain ⟨complete, f, contracts, none⟩ := theorem_9_7_obstruction
  exact ⟨complete, f, ⟨1, by decide, by simpa using contracts⟩, none⟩

-- If a is fixed by the iterate, so is f(a). Uniqueness therefore
-- gives f(a) = a, without any continuity requirement on f.
theorem exercise_9_7_2_a_corrected [CompleteSpace X] [Nonempty X] {f : X → X} {n : ℕ}
    (contracts : definition_9_7_2 (f^[n])) : ∃! a, definition_9_7_1 f a := by
  obtain ⟨q, bound⟩ := contracts
  obtain ⟨a, fixed, unique, _⟩ := theorem_9_7_corrected bound
  refine ⟨a, unique (f a) ?_, fun b other => unique b (iterate_fixed (show f b = b from other) n)⟩
  change f^[n] (f a) = f a
  rw [← iterate_succ_apply, iterate_succ_apply', show f^[n] a = a from fixed]

abbrev StrictDistanceDecreaseExcludesDiagonal := @exercise_9_7_1_obstruction
abbrev StrictDistanceDecreaseWithoutFixedPoint := exercise_9_7_1_corrected
abbrev EmptySpaceHasContractingIterate := exercise_9_7_2_a_obstruction
abbrev FixedPointOfContractingIterate := @exercise_9_7_2_a_corrected

end
end Zorich.MathematicalAnalysis2.Chapter09
