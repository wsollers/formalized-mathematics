import Zorich.MathematicalAnalysis2.Chapter09.Completeness
import Zorich.MathematicalAnalysis2.Chapter09.Balls

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Filter Topology Metric

variable {X : Type*} [MetricSpace X]

-- PDF 44:50–55. Use positive radii as in §9.1. A ball of radius r
-- has diameter at most 2r, whether or not that bound is attained.
def NestedBallProperty (X : Type*) [MetricSpace X] :=
  ∀ (x : ℕ → X) (r : ℕ → ℝ), (∀ n, 0 < r n) → Tendsto r atTop (𝓝 0) →
    Antitone (fun n => closedBall (x n) (r n)) →
      ∃! a, ∀ n, a ∈ closedBall (x n) (r n)

theorem p044_l50 (complete : CompleteSpace X) : NestedBallProperty X := by
  intro x r positive shrinking nested
  have bound (n) {a b : X} (ha : a ∈ closedBall (x n) (r n))
      (hb : b ∈ closedBall (x n) (r n)) : dist a b ≤ r n + r n :=
    (dist_triangle_right a b (x n)).trans (add_le_add (mem_closedBall.mp ha) (mem_closedBall.mp hb))
  have tail (n m) (later : n ≤ m) : x m ∈ closedBall (x n) (r n) :=
    nested later (mem_closedBall_self (positive m).le)
  have small (ε : ℝ) (h : 0 < ε) : ∃ n, r n + r n < ε := by
    obtain ⟨n,below⟩ := (shrinking.eventually (gt_mem_nhds (half_pos h))).exists
    exact ⟨n,(add_lt_add below below).trans_eq (add_halves ε)⟩
  have cauchy : CauchySeq x := by
    apply Metric.cauchySeq_iff.mpr
    intro ε h
    obtain ⟨N,tiny⟩ := small ε h
    exact ⟨N,fun m hm n hn => (bound N (tail N m hm) (tail N n hn)).trans_lt tiny⟩
  obtain ⟨a,limit⟩ := (definition_9_5_3 X).mp complete x cauchy
  have inside (n) : a ∈ closedBall (x n) (r n) :=
    (p022_l34 _ _).2.mem_of_tendsto limit ((eventually_ge_atTop n).mono (tail n))
  refine ⟨a,inside,fun b all => ?_⟩
  by_contra different
  obtain ⟨n,tiny⟩ := small _ (dist_pos.mpr different)
  exact (not_lt_of_ge (bound n (all n) (inside n))) tiny

-- For a given Cauchy sequence choose a tail of diameter < rₙ/2.
-- The next center must still lie in this tail. Taking the maximum
-- of two successive thresholds achieves exactly that.
theorem p044_l54 (nested : NestedBallProperty X) : CompleteSpace X := by
  apply (definition_9_5_3 X).mpr
  intro x cauchy
  let r := fun n : ℕ => (1/2 : ℝ)^n
  have positive (n) : 0 < r n := by unfold r; positivity
  have shrinking : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  choose N close using fun n => Metric.cauchySeq_iff.mp cauchy _ (half_pos (positive n))
  let index := fun n => max (N (n-1)) (N n)
  have after (n) : N n ≤ index n := le_max_right _ _
  have step : Antitone (fun n => closedBall (x (index n)) (r n)) := by
    apply antitone_nat_of_succ_le
    intro n z inside
    have nearby := close n (index (n+1)) (le_max_left (N n) _) _ (after n)
    have half : r (n+1) = r n / 2 := by unfold r; rw [pow_succ]; ring
    apply mem_closedBall.mpr
    apply (dist_triangle _ (x (index (n+1))) _).trans
    exact (add_le_add ((mem_closedBall.mp inside).trans_eq half) nearby.le).trans_eq (add_halves _)
  obtain ⟨a,inside,_⟩ := nested _ r positive shrinking step
  refine ⟨a,Metric.tendsto_atTop.mpr ?_⟩
  intro ε h
  obtain ⟨n,tiny⟩ := (shrinking.eventually (gt_mem_nhds (half_pos h))).exists
  refine ⟨N n,fun m hm => ?_⟩
  have first := (close n m hm _ (after n)).trans (half_lt_self (positive n))
  exact (dist_triangle_right _ _ (x (index n))).trans_lt
    ((add_lt_add (first.trans tiny) ((mem_closedBall.mp (inside n)).trans_lt tiny)).trans_eq
      (add_halves ε))

theorem exercise_9_5_1_a (X : Type*) [MetricSpace X] :
    CompleteSpace X ↔ NestedBallProperty X := ⟨p044_l50,p044_l54⟩

-- PDF 45:3–5. Give point n weight 1 + 1/(n+1). The distance
-- between distinct points is the larger of the two weights.
namespace WeightedPoints

structure Point where
  index : ℕ
  deriving DecidableEq

def weight (x : Point) := 1 + 1 / ((x.index : ℝ)+1)

lemma above (x : Point) : 1 < weight x := lt_add_of_pos_right _ (by positivity)

lemma ordered (x y : Point) : weight x ≤ weight y ↔ y.index ≤ x.index := by
  unfold weight
  rw [add_le_add_iff_left,one_div_le_one_div (by positivity) (by positivity),add_le_add_iff_right]
  exact Nat.cast_le

def distance (x y : Point) := if x = y then 0 else max (weight x) (weight y)

lemma separated {x y : Point} (different : x ≠ y) : 1 < distance x y := by
  rw [distance,if_neg different]
  exact (above x).trans_le (le_max_left _ _)

theorem metric : definition_9_1_1 distance := by
  constructor
  · intro x y
    constructor
    · intro zero
      by_contra different
      linarith [separated different]
    rintro rfl
    simp [distance]
  · intro x y
    simp [distance,eq_comm,max_comm]
  intro x y z
  by_cases left : x = y
  · subst y
    simp [distance]
  by_cases right : y = z
  · subst z
    simp [distance]
  have one := separated left
  have two := separated right
  by_cases same : x = z
  · rw [distance,if_pos same]
    linarith
  rw [distance,if_neg same]
  apply max_le
  · have low : weight x ≤ distance x y := by rw [distance,if_neg left]; exact le_max_left _ _
    linarith
  have low : weight z ≤ distance y z := by rw [distance,if_neg right]; exact le_max_right _ _
  linarith

instance : MetricSpace Point := metric.toMetricSpace

theorem complete : CompleteSpace Point := by
  apply (definition_9_5_3 Point).mpr
  intro x cauchy
  obtain ⟨N,near⟩ := Metric.cauchySeq_iff.mp cauchy 1 zero_lt_one
  refine ⟨x N,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  exact Classical.byContradiction fun different => (separated different).not_ge (near N le_rfl n hn).le

theorem tail (n : ℕ) (x : Point) : x ∈ closedBall (Point.mk n) (weight ⟨n⟩) ↔ n ≤ x.index := by
  rw [mem_closedBall]
  change distance x ⟨n⟩ ≤ weight ⟨n⟩ ↔ _
  by_cases same : x = ⟨n⟩
  · subst x
    simp [distance,(lt_trans zero_lt_one (above ⟨n⟩)).le]
  rw [distance,if_neg same,max_le_iff,ordered]
  simp

end WeightedPoints

theorem exercise_9_5_1_b :
    ∃ X : Type, ∃ _metric : MetricSpace X, CompleteSpace X ∧
      ∃ (x : ℕ → X) (r : ℕ → ℝ), (∀ n, 1 < r n) ∧
        Antitone (fun n => closedBall (x n) (r n)) ∧ ¬ ∃ z, ∀ n, z ∈ closedBall (x n) (r n) := by
  refine ⟨WeightedPoints.Point,inferInstance,WeightedPoints.complete,WeightedPoints.Point.mk,
    fun n => WeightedPoints.weight ⟨n⟩,fun _ => WeightedPoints.above _,?_,?_⟩
  · intro m n before x member
    exact (WeightedPoints.tail m x).mpr (before.trans ((WeightedPoints.tail n x).mp member))
  rintro ⟨z,all⟩
  exact Nat.not_succ_le_self z.index ((WeightedPoints.tail _ z).mp (all (z.index+1)))

abbrev NestedBallsInCompleteSpace := @p044_l50
abbrev CompletenessFromNestedBalls := @p044_l54
abbrev NestedBallLemma := @exercise_9_5_1_a
abbrev EmptyIntersectionOfClosedBalls := @exercise_9_5_1_b

end
end Zorich.MathematicalAnalysis2.Chapter09
