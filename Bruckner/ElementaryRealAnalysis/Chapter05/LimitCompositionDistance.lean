import Bruckner.ElementaryRealAnalysis.Chapter05.Limits
import Bruckner.ElementaryRealAnalysis.Chapter04.ChallengeDistance
import Bruckner.ElementaryRealAnalysis.Chapter04.ComponentsComplements

/-! §5.2.6. Distance to a nonempty closed set. In the graphs, every
bounded complementary interval gives a tent and each exterior ray a line. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology
open Chapter04 (CountingPoints ComponentIntervals)

noncomputable section

abbrev p321_l34 := Chapter04.DistanceFromRealSet
abbrev ClosedSetDistance := p321_l34

theorem p321_l35 (C : Set ℝ) (hc : C.Nonempty) (x : ℝ) :
    IsGLB ((fun y => |x - y|) '' C) (ClosedSetDistance C x) := by
  exact Chapter04.exercise_4_7_8 C hc x

abbrev ClosedSetDistanceGreatestLowerBound := p321_l35

theorem p322_l04_obstruction :
    IsClosed (∅ : Set ℝ) ∧ (0 : ℝ) ∉ (∅ : Set ℝ) ∧
      ¬ ∃ d : ℝ, IsGLB ((fun y : ℝ => |0 - y|) '' (∅ : Set ℝ)) d := by
  refine ⟨isClosed_empty, notMem_empty _, ?_⟩
  rintro ⟨d, h⟩
  have hle : d + 1 ≤ d := h.2 (by simp [lowerBounds])
  linarith

abbrev EmptyClosedSetHasNoRealDistanceInfimum := p322_l04_obstruction

theorem p322_l04_corrected (C : Set ℝ) (hc : C.Nonempty) (hC : IsClosed C) (x : ℝ) :
    (x ∈ C ↔ ClosedSetDistance C x = 0) ∧ (x ∉ C ↔ 0 < ClosedSetDistance C x) := by
  exact ⟨hC.mem_iff_infDist_zero hc, hC.notMem_iff_infDist_pos hc⟩

abbrev ClosedSetDistanceZeroOrPositive := p322_l04_corrected

theorem p322_l06 (C : Set ℝ) (hc : C.Nonempty) (hC : IsClosed C) :
    Continuous (ClosedSetDistance C) := by
  exact Metric.continuous_infDist_pt C

abbrev ClosedSetDistanceContinuous := p322_l06

theorem p322_l10 (C : Set ℝ) (hc : C.Nonempty) (x y : ℝ) :
    |ClosedSetDistance C x - ClosedSetDistance C y| ≤ |x - y| := by
  have hx : ClosedSetDistance C x ≤ ClosedSetDistance C y + dist x y :=
    Metric.infDist_le_infDist_add_dist
  have hy : ClosedSetDistance C y ≤ ClosedSetDistance C x + dist y x :=
    Metric.infDist_le_infDist_add_dist
  rw [dist_comm] at hy
  rw [← Real.dist_eq x y, abs_le]
  constructor <;> linarith

abbrev DistanceChangesByAtMostDisplacement := p322_l10

theorem exercise_5_2_42 (C : Set ℝ) (hc : C.Nonempty) (hC : IsClosed C) (x : ℝ) :
    Tendsto (ClosedSetDistance C) (𝓝[≠] x) (𝓝 (ClosedSetDistance C x)) := by
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro y _ hy
  rw [Real.dist_eq] at hy ⊢
  exact (p322_l10 C hc y x).trans_lt hy

abbrev DistanceLimitWithSameRadius := exercise_5_2_42

private theorem exteriorLeft {C : Set ℝ} {a x : ℝ} (ha : a ∈ C)
    (h : ∀ y ∈ C, a ≤ y) (hx : x ≤ a) : ClosedSetDistance C x = a - x := by
  apply le_antisymm
  · simpa only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx), neg_sub] using
      (Metric.infDist_le_dist_of_mem (x := x) ha)
  apply (Metric.le_infDist ⟨a, ha⟩).mpr
  intro y hy
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hx.trans (h y hy))), neg_sub]
  linarith [h y hy]

private theorem exteriorRight {C : Set ℝ} {a x : ℝ} (ha : a ∈ C)
    (h : ∀ y ∈ C, y ≤ a) (hx : a ≤ x) : ClosedSetDistance C x = x - a := by
  apply le_antisymm
  · simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx)] using
      (Metric.infDist_le_dist_of_mem (x := x) ha)
  apply (Metric.le_infDist ⟨a, ha⟩).mpr
  intro y hy
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ((h y hy).trans hx))]
  linarith [h y hy]

private theorem tent {C : Set ℝ} {a b x : ℝ} (ha : a ∈ C) (hb : b ∈ C)
    (h : Ioo a b ⊆ Cᶜ) (hx : x ∈ Icc a b) :
    ClosedSetDistance C x = min (x - a) (b - x) := by
  apply le_antisymm
  · apply le_min
    · simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)] using
        (Metric.infDist_le_dist_of_mem (x := x) ha)
    · simpa only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub] using
        (Metric.infDist_le_dist_of_mem (x := x) hb)
  apply (Metric.le_infDist ⟨a, ha⟩).mpr
  intro y hy
  rw [Real.dist_eq]
  rcases le_or_gt y a with hya | hay
  · apply (min_le_left _ _).trans
    linarith [le_abs_self (x - y)]
  have hby : b ≤ y := le_of_not_gt fun hyb => h ⟨hay, hyb⟩ hy
  apply (min_le_right _ _).trans
  linarith [neg_le_abs (x - y)]

private theorem componentAvoids {C I : Set ℝ} (h : I ∈ ComponentIntervals Cᶜ) : I ⊆ Cᶜ := by
  obtain ⟨y, _, rfl⟩ := h
  exact connectedComponentIn_subset _ _

theorem exercise_5_2_43_a (x : ℝ) : ClosedSetDistance {0} x = |x| := by
  simp [ClosedSetDistance, p321_l34, Chapter04.DistanceFromRealSet,
    Chapter04.exercise_4_7_8_definition, Metric.infDist_singleton, Real.dist_eq]

abbrev SingletonDistanceVGraph := exercise_5_2_43_a

theorem exercise_5_2_43_b (x : ℝ) :
    (x ≤ 1 → ClosedSetDistance CountingPoints x = 1 - x) ∧
    (∀ n : ℕ, x ∈ Icc ((n : ℝ) + 1) ((n : ℝ) + 2) →
      ClosedSetDistance CountingPoints x = min (x - ((n : ℝ) + 1)) ((n : ℝ) + 2 - x)) ∧
    (x ≤ 1 ∨ ∃ n : ℕ, x ∈ Icc ((n : ℝ) + 1) ((n : ℝ) + 2)) := by
  refine ⟨exteriorLeft ⟨0, by simp⟩ ?_, ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  · intro n hx
    refine tent ⟨n, rfl⟩ ⟨n + 1, by dsimp only; rw [Nat.cast_succ]; ring⟩ (componentAvoids ?_) hx
    rw [Chapter04.exercise_4_3_19.2]
    exact mem_insert_of_mem _ ⟨n, rfl⟩
  · by_cases hx : x ∈ CountingPoints
    · obtain ⟨n, rfl⟩ := hx
      exact .inr ⟨n, le_rfl, by linarith⟩
    have hm : connectedComponentIn CountingPointsᶜ x ∈ ComponentIntervals CountingPointsᶜ :=
      ⟨x, hx, rfl⟩
    have hy := mem_connectedComponentIn (show x ∈ CountingPointsᶜ from hx)
    rw [Chapter04.exercise_4_3_19.2] at hm
    rcases mem_insert_iff.mp hm with h | ⟨n, h⟩
    · rw [h] at hy
      exact .inl (mem_Iio.mp hy).le
    · rw [← h] at hy
      exact .inr ⟨n, Ioo_subset_Icc_self hy⟩

abbrev CountingPointDistanceRayAndUnitTents := exercise_5_2_43_b

theorem exercise_5_2_43_c (x : ℝ) :
    ClosedSetDistance (Icc 0 1) x = if x < 0 then -x else if 1 < x then x - 1 else 0 := by
  by_cases h : x < 0
  · rw [if_pos h]
    simpa only [zero_sub] using
      exteriorLeft (C := Icc (0 : ℝ) 1) ⟨le_rfl, zero_le_one⟩ (fun _ hy => hy.1) h.le
  rw [if_neg h]
  by_cases h' : 1 < x
  · rw [if_pos h']
    exact exteriorRight ⟨zero_le_one, le_rfl⟩ (fun _ hy => hy.2) h'.le
  rw [if_neg h']
  exact Metric.infDist_zero_of_mem ⟨le_of_not_gt h, le_of_not_gt h'⟩

abbrev UnitIntervalDistanceFlatBaseAndRays := exercise_5_2_43_c

theorem exercise_5_2_43_d (x : ℝ) :
    let C : Set ℝ := insert 0 (range fun n : ℕ => 1 / ((n : ℝ) + 1))
    IsClosed C ∧ (x ≤ 0 → ClosedSetDistance C x = -x) ∧
    (1 ≤ x → ClosedSetDistance C x = x - 1) ∧ (x ∈ C → ClosedSetDistance C x = 0) ∧
    (∀ n : ℕ, x ∈ Icc (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)) →
      ClosedSetDistance C x =
        min (x - 1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1) - x)) ∧
    (x ∈ C ∨ x < 0 ∨ 1 < x ∨
      ∃ n : ℕ, x ∈ Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))) := by
  intro C
  have hc : C ⊆ Icc 0 1 := by
    intro y hy
    rcases mem_insert_iff.mp hy with rfl | ⟨n, rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    exact ⟨by positivity, div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg _))⟩
  have he : ComponentIntervals Cᶜ = insert (Iio 0) (insert (Ioi 1)
      (range fun n : ℕ => Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)))) :=
    Chapter04.exercise_4_3_20.2
  refine ⟨Chapter04.exercise_4_3_20.1, ?_, ?_, fun h => Metric.infDist_zero_of_mem h, ?_, ?_⟩
  · intro hx
    simpa only [zero_sub] using exteriorLeft (C := C) (mem_insert _ _)
      (fun _ h => (hc h).1) hx
  · exact exteriorRight (mem_insert_of_mem _ ⟨0, by norm_num⟩) (fun _ h => (hc h).2)
  · intro n hx
    have hleft : 1 / ((n : ℝ) + 2) ∈ C := by
      exact mem_insert_of_mem _ ⟨n + 1, by dsimp only; rw [Nat.cast_succ, add_assoc]; norm_num⟩
    refine tent hleft (mem_insert_of_mem _ ⟨n, rfl⟩) (componentAvoids ?_) hx
    rw [he]
    exact mem_insert_of_mem _ (mem_insert_of_mem _ ⟨n, rfl⟩)
  · by_cases hx : x ∈ C
    · exact .inl hx
    have hm : connectedComponentIn Cᶜ x ∈ ComponentIntervals Cᶜ := ⟨x, hx, rfl⟩
    have hy := mem_connectedComponentIn (show x ∈ Cᶜ from hx)
    rw [he, mem_insert_iff, mem_insert_iff] at hm
    rcases hm with h | h | ⟨n, h⟩
    · rw [h] at hy; exact .inr (.inl hy)
    · rw [h] at hy; exact .inr (.inr (.inl hy))
    · rw [← h] at hy; exact .inr (.inr (.inr ⟨n, hy⟩))

abbrev ReciprocalDistanceShrinkingTentsAndRays := exercise_5_2_43_d

theorem exercise_5_2_43_e (x : ℝ) :
    ClosedSetDistance (Icc 0 1 ∪ Icc 2 3) x =
      if x < 0 then -x else if x ≤ 1 then 0 else if x < 2 then min (x - 1) (2 - x)
      else if x ≤ 3 then 0 else x - 3 := by
  let C : Set ℝ := Icc 0 1 ∪ Icc 2 3
  have hs : C ⊆ Icc 0 3 := by
    rintro y (h | h) <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  by_cases h : x < 0
  · rw [if_pos h]
    simpa only [zero_sub] using exteriorLeft (C := C) (.inl ⟨le_rfl, zero_le_one⟩)
      (fun _ hy => (hs hy).1) h.le
  rw [if_neg h]
  by_cases h₁ : x ≤ 1
  · rw [if_pos h₁]
    exact Metric.infDist_zero_of_mem (show x ∈ C from .inl ⟨le_of_not_gt h, h₁⟩)
  rw [if_neg h₁]
  by_cases h₂ : x < 2
  · rw [if_pos h₂]
    refine tent (C := C) (.inl ⟨zero_le_one, le_rfl⟩) (.inr ⟨le_rfl, by norm_num⟩)
      ?_ ⟨(lt_of_not_ge h₁).le, h₂.le⟩
    rintro y hy (hl | hr)
    · exact hy.1.not_ge hl.2
    exact hy.2.not_ge hr.1
  rw [if_neg h₂]
  by_cases h₃ : x ≤ 3
  · rw [if_pos h₃]
    exact Metric.infDist_zero_of_mem (show x ∈ C from .inr ⟨le_of_not_gt h₂, h₃⟩)
  rw [if_neg h₃]
  exact exteriorRight (C := C) (.inr ⟨by norm_num, le_rfl⟩) (fun _ hy => (hs hy).2)
    (lt_of_not_ge h₃).le

abbrev TwoIntervalDistanceWithCentralTent := exercise_5_2_43_e

end
end Bruckner.ElementaryRealAnalysis.Chapter05
