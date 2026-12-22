import Vasudeva.MetricSpaces.Chapter01.Metrics
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter02
open Set Metric Filter Chapter01
open scoped Topology ENNReal
variable {X : Type*} [MetricSpace X] {x y : X} {r : ℝ} {A B : Set X}

abbrev definition_2_1_1_open (x : X) (r : ℝ) (_ : 0 < r) := ball x r
abbrev OpenMetricBall := @definition_2_1_1_open
abbrev definition_2_1_1_closed (x : X) (r : ℝ) (_ : 0 < r) := closedBall x r
abbrev ClosedMetricBall := @definition_2_1_1_closed

theorem example_2_1_2_i (x a b : ℝ) (positive : 0 < r) (ordered : a < b) :
    ball x r = Ioo (x-r) (x+r) ∧ closedBall x r = Icc (x-r) (x+r) ∧
    x+r - (x-r) = 2*r ∧ 0 < (b-a)/2 ∧
    ball ((a+b)/2) ((b-a)/2) = Ioo a b ∧ closedBall ((a+b)/2) ((b-a)/2) = Icc a b := by
  refine ⟨Real.ball_eq_Ioo _ _, Real.closedBall_eq_Icc, by ring, by linarith, ?_, ?_⟩
  · rw [Real.ball_eq_Ioo]; congr 1 <;> ring
  · rw [Real.closedBall_eq_Icc]; congr 1 <;> ring
abbrev IntervalBallCorrespondence := @example_2_1_2_i

theorem example_2_1_2_ii (center point : Tuple 2 2) (positive : 0 < r) :
    point ∈ ball center r ↔
      (point 0 - center 0)^2 + (point 1 - center 1)^2 < r^2 := by
  rw [mem_ball, p035_l44, Real.sqrt_lt' positive]
abbrev DiskEquation := @example_2_1_2_ii

theorem figure_2_2 (point : Tuple 1 2) :
    point ∈ ball 0 1 ↔ |point 0| + |point 1| < 1 := by
  simp only [mem_ball, dist_zero_right, PiLp.norm_eq_of_L1, Fin.sum_univ_two, Real.norm_eq_abs]
abbrev DiamondEquation := figure_2_2

theorem figure_2_3 (point : Tuple ∞ 2) :
    point ∈ ball 0 1 ↔ |point 0| < 1 ∧ |point 1| < 1 := by
  have maximum (f : Fin 2 → ℝ) : (⨆ i, f i) = max (f 0) (f 1) := by
    refine le_antisymm (ciSup_le ?_) (max_le
      (le_ciSup (finite_range f).bddAbove 0) (le_ciSup (finite_range f).bddAbove 1))
    rw [Fin.forall_fin_two]
    exact ⟨le_max_left _ _, le_max_right _ _⟩
  simp only [mem_ball, dist_zero_right, PiLp.norm_eq_ciSup, maximum, max_lt_iff, Real.norm_eq_abs]
abbrev SquareEquation := figure_2_3

def UnitDiscrete (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, x ≠ y → dist x y = 1

theorem example_2_1_2_iii (unit : UnitDiscrete X) (x : X) (positive : 0 < r) :
    (r ≤ 1 → ball x r = {x}) ∧ (1 < r → ball x r = univ) := by
  constructor
  · intro small
    ext y
    by_cases equal : y = x
    · simp [equal, positive]
    simp [mem_ball, unit y x equal, equal, not_lt.mpr small]
  · intro large
    ext y
    by_cases equal : y = x
    · simp [equal, positive]
    simp [mem_ball, unit y x equal, large]
abbrev DiscreteBalls := @example_2_1_2_iii

theorem example_2_1_2_iv {a b : ℝ} (f g : C(Icc a b, ℝ)) (positive : 0 < r) :
    g ∈ ball f r ↔ ∀ t, f t - r < g t ∧ g t < f t + r := by
  rw [mem_ball, ContinuousMap.dist_lt_iff positive]
  exact forall_congr' fun t => by rw [Real.dist_eq, abs_lt]; constructor <;> intro bounds <;>
    constructor <;> linarith [bounds.1, bounds.2]
abbrev UniformBand := @example_2_1_2_iv

def definition_2_1_3 (x : X) (U : Set X) := ∃ r : ℝ, 0 < r ∧ U = ball x r
abbrev CenteredNeighborhood := @definition_2_1_3

theorem definition_2_1_4 (A : Set X) :
    IsOpen A ↔ ∀ x ∈ A, ∃ r > 0, ball x r ⊆ A := Metric.isOpen_iff
abbrev OpenBallCriterion := @definition_2_1_4

theorem theorem_2_1_5 (x : X) (r : ℝ) : IsOpen (ball x r) := isOpen_ball
abbrev OpenBallsAreOpen := @theorem_2_1_5

theorem figure_2_5 (inside : y ∈ ball x r) :
    0 < r - dist y x ∧ ball y (r - dist y x) ⊆ ball x r := by
  refine ⟨sub_pos.mpr inside, fun z near => ?_⟩
  exact (dist_triangle z y x).trans_lt (lt_sub_iff_add_lt.mp near)
abbrev NestedBallMargin := @figure_2_5

theorem example_2_1_6_i (a b : ℝ) :
    IsOpen (Ioo a b) ∧ IsOpen (Iio b) ∧ IsOpen (Ioi a) :=
  ⟨isOpen_Ioo, isOpen_Iio, isOpen_Ioi⟩
abbrev OpenRealIntervals := example_2_1_6_i

theorem example_2_1_6_ii {E : Type*} [NormedAddCommGroup E] :
    let G := {x : PowerSpace E 2 | (∑' i, ‖x i‖^2) < 1}
    G = ball 0 1 ∧ IsOpen G := by
  intro G
  have equality : G = ball 0 1 := by
    ext x
    have square : ‖x‖^2 = ∑' i, ‖x i‖^2 := by
      simpa [Real.rpow_two] using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
    change (∑' i, ‖x i‖^2) < 1 ↔ dist x 0 < 1
    rw [← square, dist_zero_right]
    constructor <;> intro bound <;> nlinarith [norm_nonneg x]
  exact ⟨equality, equality.symm ▸ isOpen_ball⟩
abbrev SquareSummableUnitBall := @example_2_1_6_ii

theorem example_2_1_6_iii (unit : UnitDiscrete X) (A : Set X) : IsOpen A := by
  refine Metric.isOpen_iff.mpr fun x member => ⟨1/2, by norm_num, ?_⟩
  rw [(example_2_1_2_iii unit x (by norm_num : (0 : ℝ) < 1/2)).1 (by norm_num)]
  exact singleton_subset_iff.mpr member
abbrev AllDiscreteSetsOpen := @example_2_1_6_iii

theorem theorem_2_1_7_i (X : Type*) [MetricSpace X] :
    IsOpen (∅ : Set X) ∧ IsOpen (univ : Set X) := ⟨isOpen_empty, isOpen_univ⟩
abbrev TrivialOpenSets := @theorem_2_1_7_i

theorem theorem_2_1_7_ii {ι : Type*} {U : ι → Set X} (opened : ∀ i, IsOpen (U i)) :
    IsOpen (⋃ i, U i) := isOpen_iUnion opened
abbrev OpenUnions := @theorem_2_1_7_ii

theorem theorem_2_1_7_iii {ι : Type*} [Finite ι] {U : ι → Set X}
    (opened : ∀ i, IsOpen (U i)) : IsOpen (⋂ i, U i) := isOpen_iInter_of_finite opened
abbrev FiniteOpenIntersections := @theorem_2_1_7_iii

def stepRadius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
lemma radiusPositive (n : ℕ) : 0 < stepRadius n := by unfold stepRadius; positivity
lemma radiusLimit : Tendsto stepRadius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
lemma smallRadius {ε : ℝ} (positive : 0 < ε) : ∃ n, stepRadius n < ε :=
  (radiusLimit.eventually (gt_mem_nhds positive)).exists

theorem remark_2_1_8 :
    (∀ n, IsOpen (ball (0 : ℂ) (stepRadius n))) ∧
    (⋂ n, ball (0 : ℂ) (stepRadius n)) = {0} ∧ ¬IsOpen ({0} : Set ℂ) := by
  refine ⟨fun _ => isOpen_ball, ?_, not_isOpen_singleton _⟩
  ext z
  constructor
  · intro member
    by_contra unequal
    obtain ⟨n, small⟩ := smallRadius (dist_pos.mpr (show z ≠ 0 from unequal))
    exact (mem_ball.mp (mem_iInter.mp member n)).not_ge small.le
  · rintro rfl
    exact mem_iInter.mpr fun n => mem_ball_self (radiusPositive n)
abbrev ShrinkingComplexDisks := remark_2_1_8

theorem theorem_2_1_9 (A : Set X) :
    IsOpen A ↔ A = ⋃₀ {U | U ⊆ A ∧ ∃ x, definition_2_1_3 x U} := by
  constructor
  · intro opened
    refine Subset.antisymm (fun x member => ?_) (sUnion_subset fun _ contained => contained.1)
    obtain ⟨r, positive, contained⟩ := Metric.isOpen_iff.mp opened x member
    exact ⟨ball x r, ⟨contained, x, r, positive, rfl⟩, mem_ball_self positive⟩
  · intro equality
    refine equality.symm ▸ isOpen_sUnion (s := {U | U ⊆ A ∧ ∃ x, definition_2_1_3 x U}) ?_
    rintro _ ⟨_, x, r, _, rfl⟩
    exact isOpen_ball
abbrev UnionOfContainedBalls := @theorem_2_1_9

theorem definition_2_1_12 (x : X) (A : Set X) :
    x ∈ interior A ↔ ∃ r > 0, ball x r ⊆ A := mem_interior_iff_mem_nhds.trans Metric.mem_nhds_iff
abbrev InteriorBallCriterion := @definition_2_1_12

theorem example_2_1_13 : interior (Icc (0 : ℝ) 1) = Ioo 0 1 := interior_Icc
abbrev UnitIntervalInterior := example_2_1_13

theorem theorem_2_1_14_i (A : Set X) : IsOpen (interior A) ∧ interior A ⊆ A ∧
    ∀ U ⊆ A, IsOpen U → U ⊆ interior A :=
  ⟨isOpen_interior, interior_subset, fun _ contained opened => interior_maximal contained opened⟩
abbrev LargestOpenSubset := @theorem_2_1_14_i

theorem theorem_2_1_14_ii (A : Set X) : IsOpen A ↔ A = interior A :=
  ⟨fun opened => opened.interior_eq.symm, fun equality => equality.symm ▸ isOpen_interior⟩
abbrev InteriorFixedPoints := @theorem_2_1_14_ii

theorem theorem_2_1_15_i (inclusion : A ⊆ B) : interior A ⊆ interior B := interior_mono inclusion
abbrev InteriorMonotonicity := @theorem_2_1_15_i
theorem theorem_2_1_15_ii (A B : Set X) : interior (A ∩ B) = interior A ∩ interior B :=
  interior_inter
abbrev InteriorOfIntersection := @theorem_2_1_15_ii
theorem theorem_2_1_15_iii (A B : Set X) : interior A ∪ interior B ⊆ interior (A ∪ B) :=
  union_subset (interior_mono subset_union_left) (interior_mono subset_union_right)
abbrev InteriorUnionBound := @theorem_2_1_15_iii

theorem remark_2_1_16 : interior (Icc (0 : ℝ) 1 ∪ Icc 1 2) ≠
    interior (Icc 0 1) ∪ interior (Icc 1 2) := by
  have joined : Icc (0 : ℝ) 1 ∪ Icc 1 2 = Icc 0 2 := by
    ext x; simp only [mem_union, mem_Icc]; grind
  rw [joined, interior_Icc, interior_Icc, interior_Icc]
  intro equality
  have member : (1 : ℝ) ∈ Ioo 0 1 ∪ Ioo 1 2 := equality ▸ (by norm_num : (1 : ℝ) ∈ Ioo 0 2)
  norm_num at member
abbrev MissingJoint := remark_2_1_16

end Vasudeva.MetricSpaces.Chapter02
