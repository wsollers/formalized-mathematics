import OSearcoid.MetricSpaces.Chapter02.Accumulation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.GCongr

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter02

open Set Metric Filter
open scoped ENNReal Topology

def countingNumbers := range (fun n : ℕ => (n : ℝ) + 1)
def reciprocal (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
def reciprocals := range reciprocal

theorem example_2_6_2 :
    AccumulationPoints (range ((↑) : ℚ → ℝ)) = univ ∧
    AccumulationPoints (univ : Set ℝ) = univ := by
  have dense : AccumulationPoints (range ((↑) : ℚ → ℝ)) = univ := by
    refine eq_univ_of_forall fun x => accumulation_iff.mpr fun ε positive => ?_
    obtain ⟨q, above, below⟩ := exists_rat_btwn (lt_add_of_pos_right x positive)
    refine ⟨q, ⟨q, rfl⟩, above.ne', ?_⟩
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr above)]
    linarith
  exact ⟨dense, eq_univ_of_forall fun x => theorem_2_6_5 (subset_univ _)
    (show x ∈ AccumulationPoints (range ((↑) : ℚ → ℝ)) by rw [dense]; trivial)⟩
abbrev RationalAndRealDerivedSets := example_2_6_2

theorem example_2_5_3 :
    (∀ x ∈ countingNumbers, PointDistance x (countingNumbers \ {x}) = 1 ∧
      x ∈ IsolatedPoints countingNumbers) ∧ IsolatedPoints (univ : Set ℝ) = ∅ := by
  constructor
  · rintro _ ⟨n, rfl⟩
    let x : ℝ := n + 1
    have gap : PointDistance x (countingNumbers \ {x}) = 1 := by
      rw [← ENNReal.ofReal_one]
      refine pointDistance_of_bound (y := x + 1) ⟨⟨n + 1, by simp [x]⟩, ?_⟩ ?_ ?_
      · exact (lt_add_one x).ne'
      · simp [Real.dist_eq]
      rintro _ ⟨⟨m, rfl⟩, different⟩
      have unequal : m ≠ n := by rintro rfl; exact different rfl
      rw [Real.dist_eq]
      dsimp [x]
      rcases lt_or_gt_of_ne unequal with smaller | larger
      · have separated : (m : ℝ) + 1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt smaller)
        exact (by linarith : (1 : ℝ) ≤ n + 1 - (m + 1 : ℝ)).trans (le_abs_self _)
      have separated : (n : ℝ) + 1 ≤ m := by exact_mod_cast (Nat.succ_le_of_lt larger)
      rw [abs_sub_comm]
      exact (by linarith : (1 : ℝ) ≤ m + 1 - (n + 1 : ℝ)).trans (le_abs_self _)
    exact ⟨gap, ⟨n, rfl⟩, gap.symm ▸ one_ne_zero⟩
  apply eq_empty_of_forall_notMem
  intro x
  apply (theorem_2_6_4_ii (mem_univ x)).mp
  rw [example_2_6_2.2]; trivial
abbrev IntegerSpacingVersusRealNonisolation := example_2_5_3

private theorem reciprocal_pos (n : ℕ) : 0 < reciprocal n := by
  unfold reciprocal; positivity

private theorem reciprocal_limit : Tendsto reciprocal atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem zero_not_reciprocal : (0 : ℝ) ∉ reciprocals := by
  rintro ⟨n, zero⟩
  exact (reciprocal_pos n).ne' zero

private theorem reciprocal_step (n : ℕ) :
    reciprocal n - reciprocal (n + 1) = 1 / (((n : ℝ) + 1) * (n + 1 + 1 : ℝ)) := by
  simp only [reciprocal, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

private theorem reciprocal_separation {n m : ℕ} (different : m ≠ n) :
    reciprocal n - reciprocal (n + 1) ≤ dist (reciprocal n) (reciprocal m) := by
  rw [Real.dist_eq]
  rcases lt_or_gt_of_ne different with earlier | later
  · have laterTerm : reciprocal n ≤ reciprocal (m + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (Nat.succ_le_of_lt earlier) 1)
    have indexOrder : (m : ℝ) ≤ n := by exact_mod_cast earlier.le
    have stepOrder : reciprocal n - reciprocal (n + 1) ≤ reciprocal m - reciprocal (m + 1) := by
      rw [reciprocal_step, reciprocal_step]
      apply one_div_le_one_div_of_le (by positivity)
      gcongr
    rw [abs_sub_comm]
    exact (stepOrder.trans (sub_le_sub le_rfl laterTerm)).trans (le_abs_self _)
  have earlierTerm : reciprocal m ≤ reciprocal (n + 1) :=
    one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (Nat.succ_le_of_lt later) 1)
  exact (sub_le_sub le_rfl earlierTerm).trans (le_abs_self _)

theorem example_2_5_4_terms (n : ℕ) :
    PointDistance (reciprocal n) (insert 0 reciprocals \ {reciprocal n}) =
      ENNReal.ofReal (1 / (((n : ℝ) + 1) * (n + 1 + 1 : ℝ))) ∧
    reciprocal n ∈ IsolatedPoints (insert 0 reciprocals) := by
  have smaller : reciprocal (n + 1) < reciprocal n := by
    apply sub_pos.mp; rw [reciprocal_step]; positivity
  have attained : PointDistance (reciprocal n) (insert 0 reciprocals \ {reciprocal n}) =
      ENNReal.ofReal (reciprocal n - reciprocal (n + 1)) := by
    refine pointDistance_of_bound (y := reciprocal (n + 1))
      ⟨Or.inr ⟨n + 1, rfl⟩, smaller.ne⟩ ?_ ?_
    · rw [Real.dist_eq, abs_of_pos (sub_pos.mpr smaller)]
    rintro _ ⟨rfl | ⟨m, rfl⟩, different⟩
    · rw [Real.dist_eq, sub_zero, abs_of_pos (reciprocal_pos n)]
      exact sub_le_self _ (reciprocal_pos _).le
    exact reciprocal_separation (fun equal => different (congrArg reciprocal equal))
  refine ⟨attained.trans (congrArg ENNReal.ofReal (reciprocal_step n)), Or.inr ⟨n, rfl⟩, ?_⟩
  rw [attained]
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr smaller)).ne'
abbrev ReciprocalIsolationRadius := example_2_5_4_terms

theorem example_2_5_4_zero :
    PointDistance 0 (insert 0 reciprocals \ {0}) = 0 ∧
    (0 : ℝ) ∉ IsolatedPoints (insert 0 reciprocals) := by
  have zero : PointDistance 0 (insert 0 reciprocals \ {0}) = 0 := by
    apply mem_closure_iff_infEDist_zero.mp
    exact mem_closure_of_tendsto reciprocal_limit (Eventually.of_forall fun n =>
      ⟨Or.inr ⟨n, rfl⟩, (reciprocal_pos n).ne'⟩)
  exact ⟨zero, fun isolated => isolated.2 zero⟩
abbrev ReciprocalLimitNotIsolated := example_2_5_4_zero

theorem example_2_5_5 :
    (∀ r : ℚ, PointDistance (r : ℝ) (range ((↑) : ℚ → ℝ) \ {↑r}) = 0) ∧
    IsolatedPoints (range ((↑) : ℚ → ℝ)) = ∅ := by
  have limit (x : ℝ) : x ∈ AccumulationPoints (range ((↑) : ℚ → ℝ)) := by
    rw [example_2_6_2.1]; trivial
  exact ⟨fun r => limit r, eq_empty_of_forall_notMem fun x isolated => isolated.2 (limit x)⟩
abbrev RationalsHaveNoIsolatedPoints := example_2_5_5

theorem example_2_6_3 :
    AccumulationPoints reciprocals = {0} ∧ (0 : ℝ) ∉ reciprocals ∧
    IsolatedPoints reciprocals = reciprocals := by
  have isolated : IsolatedPoints reciprocals = reciprocals := by
    refine Subset.antisymm (fun _ h => h.1) ?_
    rintro _ ⟨n, rfl⟩
    exact theorem_2_5_7 (subset_insert 0 reciprocals) ⟨⟨n, rfl⟩, (example_2_5_4_terms n).2⟩
  refine ⟨?_, zero_not_reciprocal, isolated⟩
  apply Subset.antisymm
  · intro x limit
    obtain ⟨notIsolated, zero⟩ := (theorem_2_6_4_iii x reciprocals).mp limit
    rw [isolated] at notIsolated
    have closed : IsClosed (insert 0 reciprocals) := reciprocal_limit.isCompact_insert_range.isClosed
    exact (show x ∈ insert 0 reciprocals from
      (closure_minimal (subset_insert 0 reciprocals) closed)
        (mem_closure_iff_infEDist_zero.mpr zero)).resolve_right notIsolated
  apply singleton_subset_iff.mpr
  apply (theorem_2_6_4_i zero_not_reciprocal).mpr
  exact mem_closure_iff_infEDist_zero.mp (mem_closure_of_tendsto reciprocal_limit
    (Eventually.of_forall fun n => ⟨n, rfl⟩))
abbrev UniqueExternalReciprocalLimit := example_2_6_3

end OSearcoid.MetricSpaces.Chapter02
