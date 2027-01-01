import OSearcoid.MetricSpaces.Chapter01.Conservation
import OSearcoid.MetricSpaces.Chapter02.Accumulation
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter02

open Set Metric Chapter01
open scoped ENNReal

private theorem pointDistanceAsInfimum {Y : Type*} {d : Y → Y → ℝ} (metric : IsMetric d)
    (a : Y) (S : Set Y) :
    @PointDistance Y metric.toSpace a S = ⨅ x ∈ S, ENNReal.ofReal (d a x) := by
  letI := metric.toSpace
  change (⨅ x ∈ S, edist a x) = _
  exact iInf_congr fun x => iInf_congr fun _ => edist_dist a x

section Products

variable {ι : Type*} [Fintype ι] [Nonempty ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]
  {e : (∀ i, X i) → (∀ i, X i) → ℝ} (conserves : definition_1_6_2 e)
  {S : Set (∀ i, X i)} {a : ∀ i, X i}

def productLimits (conserves : definition_1_6_2 e) (S : Set (∀ i, X i)) :=
  letI := conserves.1.toSpace
  AccumulationPoints S

def productIsolated (conserves : definition_1_6_2 e) (S : Set (∀ i, X i)) :=
  letI := conserves.1.toSpace
  IsolatedPoints S

def projection (S : Set (∀ i, X i)) (i : ι) := (fun x : ∀ j, X j => x i) '' S

theorem productLimit_iff : a ∈ productLimits conserves S ↔
    ∀ ε : ℝ, 0 < ε → ∃ x ∈ S, x ≠ a ∧ e a x < ε := by
  letI := conserves.1.toSpace
  exact accumulation_iff (S := S) (x := a)

theorem p296_l57 (conserves : definition_1_6_2 e)
    (isolated : ∀ i, a i ∈ IsolatedPoints (projection S i)) :
    let gap := fun i => PointDistance (a i) (projection S i \ {a i})
    letI := conserves.1.toSpace
    ∃ i, IsLeast (range gap) (gap i) ∧ 0 < gap i ∧ gap i ≤ PointDistance a (S \ {a}) := by
  let gap := fun i => PointDistance (a i) (projection S i \ {a i})
  obtain ⟨i, _, smallest⟩ := Finset.exists_min_image Finset.univ gap Finset.univ_nonempty
  have bound (x : ∀ j, X j) (member : x ∈ S) (different : x ≠ a) :
      gap i ≤ ENNReal.ofReal (e a x) := by
    obtain ⟨j, differs⟩ := Function.ne_iff.mp different
    apply le_trans (smallest j (Finset.mem_univ j))
    have projected : x j ∈ projection S j \ {a j} := ⟨⟨x, member, rfl⟩, differs⟩
    exact (infEDist_le_edist_of_mem projected).trans
      ((edist_dist _ _).trans_le (ENNReal.ofReal_le_ofReal
        ((dist_le_pi_dist a x j).trans (conserves.2 a x).1)))
  refine ⟨i, ⟨mem_range_self i, ?_⟩, bot_lt_iff_ne_bot.mpr (isolated i).2, ?_⟩
  · rintro _ ⟨j, rfl⟩; exact smallest j (Finset.mem_univ j)
  rw [pointDistanceAsInfimum conserves.1]
  exact le_iInf₂ fun x member => bound x member.1 member.2
abbrev MinimumProjectedGapBoundsProductGap := @p296_l57

theorem exercise_2_10_a (limit : a ∈ productLimits conserves S) :
    ∃ j, a j ∈ AccumulationPoints (projection S j) := by
  classical
  by_contra! none
  have chooseRadius (j : ι) : ∃ r : ℝ, 0 < r ∧
      ∀ y ∈ projection S j, y ≠ a j → r ≤ dist (a j) y := by
    have notLimit := mt accumulation_iff.mpr (none j)
    push_neg at notLimit
    exact notLimit
  choose radius positive separated using chooseRadius
  obtain ⟨i, _, smallest⟩ := Finset.exists_min_image Finset.univ radius Finset.univ_nonempty
  obtain ⟨x, member, different, close⟩ := (productLimit_iff conserves).mp limit _ (positive i)
  obtain ⟨j, differs⟩ := Function.ne_iff.mp different
  exact close.not_ge ((smallest j (Finset.mem_univ j)).trans
    ((separated j _ ⟨x, member, rfl⟩ differs).trans
      ((dist_le_pi_dist a x j).trans (conserves.2 a x).1)))
abbrev ProductLimitForcesCoordinateLimit := @exercise_2_10_a

theorem exercise_2_9_a (member : a ∈ S)
    (isolated : ∀ i, a i ∈ IsolatedPoints (projection S i)) :
    a ∈ productIsolated conserves S := by
  refine ⟨member, fun limit => ?_⟩
  obtain ⟨i, coordinateLimit⟩ := exercise_2_10_a conserves (a := a) (S := S) limit
  exact (isolated i).2 coordinateLimit
abbrev CoordinateIsolationImpliesProductIsolation := @exercise_2_9_a

theorem p297_l09 (a : ∀ i, X i) :
    a ∈ productLimits conserves univ ↔ ∃ i, a i ∈ AccumulationPoints (univ : Set (X i)) := by
  constructor
  · intro limit
    obtain ⟨i, projected⟩ := exercise_2_10_a conserves limit
    exact ⟨i, theorem_2_6_5 (subset_univ _) projected⟩
  rintro ⟨i, limit⟩
  refine (productLimit_iff conserves).mpr fun ε positive => ?_
  obtain ⟨y, _, different, close⟩ := accumulation_iff.mp limit ε positive
  obtain ⟨onto, preserves⟩ := theorem_1_6_4 conserves i a
  obtain ⟨x, coordinate⟩ := onto y
  change x.val i = y at coordinate
  let base : Slice i a := ⟨a, fun _ _ => rfl⟩
  refine ⟨x.val, mem_univ _, fun equal => different (coordinate.symm.trans (congrFun equal i)), ?_⟩
  change e base.val x.val < ε
  rw [preserves, coordinate]
  exact close
abbrev FullProductLimitCriterion := @p297_l09

theorem p296_l61 (a : ∀ i, X i) :
    a ∈ productIsolated conserves univ ↔ ∀ i, a i ∈ IsolatedPoints (univ : Set (X i)) := by
  have complement : a ∈ productIsolated conserves univ ↔ a ∉ productLimits conserves univ :=
    ⟨fun isolated => isolated.2, fun noLimit => ⟨mem_univ _, noLimit⟩⟩
  rw [complement, p297_l09 conserves, not_exists]
  exact forall_congr' fun i => ⟨fun noLimit => ⟨mem_univ _, noLimit⟩, fun isolated => isolated.2⟩
abbrev FullProductIsolationCriterion := @p296_l61

end Products

abbrev CoordinatePlane := Fin 2 → ℝ
def cross : Set CoordinatePlane :=
  {x | (0 < x 0 ∧ x 1 = 1) ∨ (x 0 = 1 ∧ 0 < x 1)}
def markedCross := insert (0 : CoordinatePlane) cross

theorem p297_l06 :
    (0 : CoordinatePlane) ∉ cross ∧
    ∀ i, projection cross i = Ioi 0 ∧ (0 : ℝ) ∈ AccumulationPoints (projection cross i) := by
  refine ⟨by simp [cross], fun i => ?_⟩
  have image : projection cross i = Ioi 0 := by
    ext t
    constructor
    · rintro ⟨x, left | right, rfl⟩
      · fin_cases i
        · exact left.1
        · exact (show 0 < x 1 by rw [left.2]; norm_num)
      fin_cases i
      · exact (show 0 < x 0 by rw [right.1]; norm_num)
      exact right.2
    intro positive
    fin_cases i
    · exact ⟨![t, 1], Or.inl ⟨positive, rfl⟩, rfl⟩
    exact ⟨![1, t], Or.inr ⟨rfl, positive⟩, rfl⟩
  rw [image]
  refine ⟨rfl, (theorem_2_6_4_i (by simp : (0 : ℝ) ∉ Ioi 0)).mpr ?_⟩
  apply mem_closure_iff_infEDist_zero.mp
  simp [closure_Ioi]
abbrev UnmarkedCrossProjectedLimits := p297_l06

theorem p296_l67 (i : Fin 2) :
    projection markedCross i = Ici 0 ∧ (0 : ℝ) ∈ AccumulationPoints (projection markedCross i) := by
  have image : projection markedCross i = insert 0 (projection cross i) := by
    simp only [markedCross, projection, Set.image_insert_eq, Pi.zero_apply]
  refine ⟨?_, theorem_2_6_5 (show projection cross i ⊆ projection markedCross i by
    rw [image]; exact subset_insert _ _) (p297_l06.2 i).2⟩
  rw [image, (p297_l06.2 i).1]
  ext t; simp [le_iff_eq_or_lt, eq_comm]
abbrev MarkedCrossProjectedHalfLines := p296_l67

variable {e : CoordinatePlane → CoordinatePlane → ℝ}
  (conserves : definition_1_6_2 (X := fun _ : Fin 2 => ℝ) e)

include conserves in
private theorem crossLower (x : CoordinatePlane) (member : x ∈ cross) : 1 ≤ e 0 x := by
  obtain ⟨i, one⟩ : ∃ i, x i = 1 := by
    rcases member with left | right
    · exact ⟨1, left.2⟩
    exact ⟨0, right.1⟩
  apply le_trans _ ((dist_le_pi_dist (0 : CoordinatePlane) x i).trans (conserves.2 0 x).1)
  simp [one, Real.dist_eq]

theorem p297_l08 (conserves : definition_1_6_2 (X := fun _ : Fin 2 => ℝ) e) :
    letI := conserves.1.toSpace
    PointDistance 0 cross = 1 := by
  have lower := crossLower conserves
  have upper (r : ℝ) (positive : 0 < r) : e 0 ![r, 1] ≤ r + 1 := by
    apply (conserves.2 _ _).2.trans
    simp [sumDistance, Fin.sum_univ_two, Real.dist_eq, abs_of_pos positive]
  change @PointDistance CoordinatePlane conserves.1.toSpace 0 cross = 1
  rw [pointDistanceAsInfimum conserves.1]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add ?_) (le_iInf₂ fun x member => ?_)
  · intro r positive _
    have positiveReal : 0 < (r : ℝ) := NNReal.coe_pos.mpr positive
    have onCross : ![(r : ℝ), 1] ∈ cross := Or.inl ⟨positiveReal, rfl⟩
    refine iInf₂_le_of_le ![(r : ℝ), 1] onCross
      ((ENNReal.ofReal_le_ofReal (upper r positiveReal)).trans_eq ?_)
    rw [ENNReal.ofReal_add positiveReal.le zero_le_one, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_one, add_comm]
  exact ENNReal.ofReal_one.symm.trans_le (ENNReal.ofReal_le_ofReal (lower x member))
abbrev UnmarkedCrossDistanceOne := @p297_l08

theorem exercise_2_9_b (conserves : definition_1_6_2 (X := fun _ : Fin 2 => ℝ) e) :
    (0 : CoordinatePlane) ∈ markedCross ∧ 0 ∈ productIsolated conserves markedCross ∧
    ∀ i, (0 : ℝ) ∉ IsolatedPoints (projection markedCross i) := by
  have puncture : markedCross \ {0} = cross := by
    have outside := p297_l06.1
    ext x; simp [markedCross]; grind
  refine ⟨Or.inl rfl, ⟨Or.inl rfl, ?_⟩, fun i isolated => isolated.2 (p296_l67 i).2⟩
  rw [puncture, p297_l08 conserves]
  exact one_ne_zero
abbrev IsolatedOriginWithNonisolatedProjections := @exercise_2_9_b

-- The origin is in the set because of Errata OSearcoid-045.
theorem exercise_2_10_b (conserves : definition_1_6_2 (X := fun _ : Fin 2 => ℝ) e) :
    (0 : CoordinatePlane) ∈ markedCross ∧ 0 ∉ productLimits conserves markedCross ∧
    ∀ i, (0 : ℝ) ∈ AccumulationPoints (projection markedCross i) :=
  ⟨(exercise_2_9_b conserves).1, (exercise_2_9_b conserves).2.1.2, fun i => (p296_l67 i).2⟩
abbrev CoordinateLimitsWithoutProductLimit := @exercise_2_10_b

end OSearcoid.MetricSpaces.Chapter02
