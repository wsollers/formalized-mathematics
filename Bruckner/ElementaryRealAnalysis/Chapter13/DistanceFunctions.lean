import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Kuratowski
import Mathlib.Analysis.Normed.Lp.lpSpace

/-! Problems 13.15.14 and 13.15.16. Distances separate closed sets
and recover any metric inside the sup norm, with no separability assumption. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Metric
open scoped ENNReal

variable {X : Type*} [MetricSpace X] {A B : Set X}

abbrev note_386 (A B : Set X) (x : X) : ℝ :=
  infDist x A / (infDist x A + infDist x B)

abbrev ClosedSetDistanceRatio := @note_386

theorem exercise_13_15_14 (hA : IsClosed A) (hB : IsClosed B) (ha : A.Nonempty)
    (hb : B.Nonempty) (hd : Disjoint A B) :
    ∃ g : X → ℝ, Continuous g ∧ (∀ x ∈ A, g x = 0) ∧ (∀ x ∈ B, g x = 1) ∧
      ∀ x ∈ (A ∪ B)ᶜ, 0 < g x ∧ g x < 1 := by
  have hpos (x : X) : 0 < infDist x A + infDist x B := by
    by_cases hx : x ∈ A
    · exact add_pos_of_nonneg_of_pos infDist_nonneg
        ((hB.notMem_iff_infDist_pos hb).mp (disjoint_left.mp hd hx))
    · exact add_pos_of_pos_of_nonneg ((hA.notMem_iff_infDist_pos ha).mp hx) infDist_nonneg
  refine ⟨ClosedSetDistanceRatio A B, (continuous_infDist_pt A).div
    ((continuous_infDist_pt A).add (continuous_infDist_pt B)) (fun x => (hpos x).ne'),
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · simp [ClosedSetDistanceRatio, note_386, infDist_zero_of_mem hx]
  · have h := (hA.notMem_iff_infDist_pos ha).mp (disjoint_right.mp hd hx)
    simp [ClosedSetDistanceRatio, note_386, infDist_zero_of_mem hx, h.ne']
  · have h := (hA.notMem_iff_infDist_pos ha).mp (fun h => hx (Or.inl h))
    have k := (hB.notMem_iff_infDist_pos hb).mp (fun h => hx (Or.inr h))
    exact ⟨div_pos h (hpos x), (div_lt_one (hpos x)).mpr (lt_add_of_pos_right _ k)⟩

abbrev StrictMetricUrysohnSeparation := @exercise_13_15_14

theorem exercise_13_15_16_a (x₀ x : X) :
    ∀ y : X, |dist x y - dist y x₀| ≤ dist x x₀ := by
  intro y
  rw [dist_comm y x₀]
  exact abs_dist_sub_le _ _ _

abbrev BasePointSubtractionMakesEachDistanceFunctionBounded := @exercise_13_15_16_a

def p950_l13 (x₀ x : X) : lp (fun _ : X => ℝ) ∞ :=
  ⟨fun y => dist x y - dist y x₀, by
    apply memℓp_infty
    refine ⟨dist x x₀, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact exercise_13_15_16_a x₀ x y⟩

abbrev BoundedDistanceProfile := @p950_l13

theorem exercise_13_15_16_b (x₀ : X) : Isometry (BoundedDistanceProfile x₀) := by
  refine Isometry.of_dist_eq fun x z => ?_
  rw [dist_eq_norm]
  have he (y : X) : (BoundedDistanceProfile x₀ x - BoundedDistanceProfile x₀ z) y =
      dist x y - dist z y := sub_sub_sub_cancel_right _ _ _
  refine le_antisymm (lp.norm_le_of_forall_le dist_nonneg fun y => ?_) ?_
  · rw [he, Real.norm_eq_abs]
    exact abs_dist_sub_le _ _ _
  · have h := lp.norm_apply_le_norm (by simp : (∞ : ℝ≥0∞) ≠ 0)
      (BoundedDistanceProfile x₀ x - BoundedDistanceProfile x₀ z) z
    simpa only [he, dist_self, sub_zero, Real.norm_eq_abs, abs_of_nonneg dist_nonneg] using h

abbrev ProfileDistanceAttainsTheOriginalDistance := @exercise_13_15_16_b

theorem exercise_13_15_16_c (X : Type*) [MetricSpace X] :
    CompleteSpace (lp (fun _ : X => ℝ) ∞) ∧
    ∃ h : X → lp (fun _ : X => ℝ) ∞, Isometry h := by
  refine ⟨inferInstance, ?_⟩
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨fun _ => 0, Isometry.of_dist_eq fun x => isEmptyElim x⟩
  | inr h => exact ⟨_, exercise_13_15_16_b (Classical.choice h)⟩

abbrev ArbitraryMetricSpaceEmbedsInCompleteBoundedFunctions := exercise_13_15_16_c

end Bruckner.ElementaryRealAnalysis.Chapter13
