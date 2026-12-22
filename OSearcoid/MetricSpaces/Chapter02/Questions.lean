import OSearcoid.MetricSpaces.Chapter02.RealNearest
import Mathlib.Data.Set.Card

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter02

open Set Metric
open scoped ENNReal

variable {X : Type*} [MetricSpace X]

theorem exercise_2_1 (X : Type*) [MetricSpace X] [Nontrivial X] :
    ∃ A B : Set X, Diameter A + Diameter B < Diameter (A ∪ B) := by
  obtain ⟨a, b, different⟩ := exists_pair_ne X
  refine ⟨{a}, {b}, ?_⟩
  rw [example_2_1_2_singleton, example_2_1_2_singleton, add_zero]
  exact example_2_1_2_positive ⟨a, Or.inl rfl, b, Or.inr rfl, different⟩
abbrev UnionDiameterExceedsSum := @exercise_2_1

private theorem longest_side {a b c : X} (ac : a ≠ c) (bc : b ≠ c)
    (first : edist a c ≤ edist a b) (second : edist b c ≤ edist a b) :
    ∃ A B : Set X, A ⊂ B ∧ Diameter A = Diameter B := by
  refine ⟨{a, b}, {a, b, c}, ⟨by intro x hx; simp at hx ⊢; grind, ?_⟩, ?_⟩
  · intro included
    have impossible := included (show c ∈ ({a, b, c} : Set X) by simp)
    simp [ac.symm, bc.symm] at impossible
  rw [diameter_nonempty (show ({a, b} : Set X).Nonempty from ⟨a, by simp⟩),
    diameter_nonempty (show ({a, b, c} : Set X).Nonempty from ⟨a, by simp⟩),
    ediam_pair, ediam_triple, max_eq_left first, max_eq_left second]

theorem exercise_2_2 (a b c : X) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ A B : Set X, A ⊂ B ∧ Diameter A = Diameter B := by
  rcases le_total (edist a c) (edist a b) with first | first
  · rcases le_total (edist b c) (edist a b) with second | second
    · exact longest_side ac bc first second
    exact longest_side ab.symm ac.symm (by rw [edist_comm b a]; exact second)
      (by rw [edist_comm c a]; exact first.trans second)
  rcases le_total (edist b c) (edist a c) with second | second
  · exact longest_side ab bc.symm first (by rw [edist_comm c b]; exact second)
  exact longest_side ab.symm ac.symm (by rw [edist_comm b a]; exact first.trans second)
    (by rw [edist_comm c a]; exact second)
abbrev ThreePointsSufficeForEqualDiameters := @exercise_2_2

abbrev splitLine := Ioo (0 : ℝ) 1 ∪ Ico 4 7
def lowerInterval : Set splitLine := Subtype.val ⁻¹' Ioo 0 1
def upperInterval : Set splitLine := Subtype.val ⁻¹' Ico 4 7
def firstUpper : splitLine := ⟨4, by norm_num [splitLine]⟩

theorem p296_l40 : upperBounds lowerInterval = upperInterval ∧ IsLeast upperInterval firstUpper := by
  constructor
  · ext x
    constructor
    · intro bounds
      rcases x.property with lower | upper
      · obtain ⟨y, above, below⟩ := exists_between lower.2
        have inside : y ∈ Ioo (0 : ℝ) 1 := ⟨lower.1.trans above, below⟩
        have contradicts : (⟨y, Or.inl inside⟩ : splitLine) ≤ x := bounds inside
        exact (above.not_ge contradicts).elim
      exact upper
    intro upper y lower
    change x.val ∈ Ico (4 : ℝ) 7 at upper
    change y.val ∈ Ioo (0 : ℝ) 1 at lower
    change y.val ≤ x.val
    linarith [lower.2, upper.1]
  exact ⟨show (4 : ℝ) ∈ Ico 4 7 by norm_num, fun x member =>
    (show x.val ∈ Ico (4 : ℝ) 7 from member).1⟩
abbrev UpperBoundsAcrossGap := p296_l40

theorem exercise_2_3 : IsLUB lowerInterval firstUpper ∧
    PointDistance firstUpper lowerInterval = 3 ∧ PointDistance firstUpper lowerInterval ≠ 0 := by
  have lub : IsLUB lowerInterval firstUpper := by
    change IsLeast (upperBounds lowerInterval) firstUpper
    rw [p296_l40.1]; exact p296_l40.2
  have image : (Subtype.val '' lowerInterval : Set ℝ) = Ioo 0 1 := by
    ext y
    constructor
    · rintro ⟨x, member, rfl⟩; exact member
    exact fun member => ⟨⟨y, Or.inl member⟩, member, rfl⟩
  have gap : PointDistance firstUpper lowerInterval = 3 := by
    change infEDist firstUpper lowerInterval = 3
    rw [← infEDist_image isometry_subtype_coe, image]
    change infEDist (4 : ℝ) (Ioo 0 1) = 3
    rw [← infEDist_closure, closure_Ioo zero_ne_one]
    have nearest := pointDistance_at_minimum (x := (4 : ℝ))
      (right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))
      (fun y member => by
        rw [Real.dist_eq, Real.dist_eq]
        exact (by norm_num; linarith [member.2] : |(4 : ℝ) - 1| ≤ 4 - y).trans (le_abs_self _))
    refine nearest.trans ?_
    norm_num [Real.dist_eq]
  exact ⟨lub, gap, by rw [gap]; norm_num⟩
abbrev SubspaceSupremumThreeUnitsAway := exercise_2_3

theorem exercise_2_4 :
    ∃ (x : ℝ) (A B : Set ℝ), A.Nonempty ∧ B.Nonempty ∧ A ⊆ B ∧ (B \ A).Nonempty ∧
      (PointDistance x B : EReal) + Diameter (B \ A) < (PointDistance x A : EReal) := by
  have remainder : ({0, 1} : Set ℝ) \ {1} = {0} := by
    ext y; simp
  refine ⟨0, {1}, {0, 1}, ⟨1, rfl⟩, ⟨0, by simp⟩, by simp,
    ⟨0, by simp⟩, ?_⟩
  rw [remainder, example_2_1_2_singleton, p045_l41 (by simp : (0 : ℝ) ∈ ({0, 1} : Set ℝ)),
    PointDistance, definition_2_2_1, infEDist_singleton, cast_edist]
  simp [Real.dist_eq]
abbrev RemovedPartDiameterInsufficient := exercise_2_4

theorem exercise_2_5 (S : Set X) : IsolatedPoints S = S \ AccumulationPoints S := rfl
abbrev IsolationAsRelativeComplement := @exercise_2_5

theorem exercise_2_6 {F : Set X} (finite : F.Finite) : AccumulationPoints F = ∅ :=
  eq_empty_of_forall_notMem fun x => finite_puncture finite x
abbrev FiniteSetsHaveNoLimits := @exercise_2_6

theorem exercise_2_7_a {family : Set (Set X)} {S : Set X} (belongs : S ∈ family) :
    (⋂₀ family) ∩ IsolatedPoints S ⊆ IsolatedPoints (⋂₀ family) :=
  theorem_2_5_7 (sInter_subset_of_mem belongs)
abbrev MemberIsolationRestrictsToIntersection := @exercise_2_7_a

theorem exercise_2_7_b {family : Set (Set X)} {S : Set X} (belongs : S ∈ family) :
    S ∩ IsolatedPoints (⋃₀ family) ⊆ IsolatedPoints S :=
  theorem_2_5_7 (subset_sUnion_of_mem belongs)
abbrev UnionIsolationRestrictsToMembers := @exercise_2_7_b

theorem exercise_2_8_a (family : Set (Set X)) :
    AccumulationPoints (⋂₀ family) ⊆ ⋂₀ (AccumulationPoints '' family) := by
  apply subset_sInter
  rintro _ ⟨S, belongs, rfl⟩
  exact theorem_2_6_5 (sInter_subset_of_mem belongs)
abbrev AccumulationOfIntersectionIncluded := @exercise_2_8_a

theorem exercise_2_8_b (family : Set (Set X)) :
    ⋃₀ (AccumulationPoints '' family) ⊆ AccumulationPoints (⋃₀ family) := by
  apply sUnion_subset
  rintro _ ⟨S, belongs, rfl⟩
  exact theorem_2_6_5 (subset_sUnion_of_mem belongs)
abbrev UnionOfAccumulationsIncluded := @exercise_2_8_b

def shrinkingIntervals := (fun r : ℝ => Ioo 0 r) '' Ioi 0
def shiftedRays := (fun r : ℝ => Ioi r) '' Ioi 0

theorem p296_l44 : ⋂₀ shrinkingIntervals = ∅ ∧
    (0 : ℝ) ∈ ⋂₀ (AccumulationPoints '' shrinkingIntervals) := by
  constructor
  · refine eq_empty_of_forall_notMem fun x member => ?_
    have first := sInter_subset_of_mem
      (show Ioo (0 : ℝ) 1 ∈ shrinkingIntervals from ⟨1, mem_Ioi.mpr zero_lt_one, rfl⟩) member
    exact (lt_irrefl x) (sInter_subset_of_mem
      (show Ioo 0 x ∈ shrinkingIntervals from ⟨x, mem_Ioi.mpr first.1, rfl⟩) member).2
  apply mem_sInter.mpr
  rintro _ ⟨_, ⟨r, positive, rfl⟩, rfl⟩
  rw [mem_Ioi] at positive
  rw [theorem_2_6_4_i (by simp : (0 : ℝ) ∉ Ioo 0 r)]
  exact mem_closure_iff_infEDist_zero.mp ((isGLB_Ioo positive).mem_closure (nonempty_Ioo.mpr positive))
abbrev ShrinkingIntervalsLoseCommonLimit := p296_l44

theorem exercise_2_8_c : shrinkingIntervals.Nonempty ∧
    AccumulationPoints (⋂₀ shrinkingIntervals) ⊂ ⋂₀ (AccumulationPoints '' shrinkingIntervals) := by
  refine ⟨⟨_, 1, mem_Ioi.mpr zero_lt_one, rfl⟩, exercise_2_8_a _, fun reverse => ?_⟩
  have impossible := reverse p296_l44.2
  rw [p296_l44.1, exercise_2_6 finite_empty] at impossible
  exact impossible
abbrev StrictIntersectionOfAccumulations := exercise_2_8_c

theorem p296_l50 : ⋃₀ shiftedRays = Ioi 0 ∧ (0 : ℝ) ∈ AccumulationPoints (⋃₀ shiftedRays) ∧
    (0 : ℝ) ∉ ⋃₀ (AccumulationPoints '' shiftedRays) := by
  have union : ⋃₀ shiftedRays = Ioi 0 := by
    ext x
    rw [mem_Ioi]
    constructor
    · rintro ⟨_, ⟨r, positive, rfl⟩, above⟩
      exact (mem_Ioi.mp positive).trans (mem_Ioi.mp above)
    intro above
    exact ⟨Ioi (x / 2), ⟨x / 2, mem_Ioi.mpr (half_pos above), rfl⟩,
      mem_Ioi.mpr (half_lt_self above)⟩
  refine ⟨union, ?_, ?_⟩
  · rw [union, theorem_2_6_4_i (by simp : (0 : ℝ) ∉ Ioi 0)]
    apply mem_closure_iff_infEDist_zero.mp
    simp [closure_Ioi]
  rintro ⟨_, ⟨_, ⟨r, positive, rfl⟩, rfl⟩, limit⟩
  have closed := mem_closure_iff_infEDist_zero.mpr ((theorem_2_6_4_iii _ _).mp limit).2
  rw [closure_Ioi, mem_Ici] at closed
  exact (mem_Ioi.mp positive).not_ge closed
abbrev ShiftedRaysAcquireNewLimit := p296_l50

theorem exercise_2_8_d : shiftedRays.Nonempty ∧
    ⋃₀ (AccumulationPoints '' shiftedRays) ⊂ AccumulationPoints (⋃₀ shiftedRays) :=
  ⟨⟨_, 1, mem_Ioi.mpr zero_lt_one, rfl⟩, exercise_2_8_b _,
    fun reverse => p296_l50.2.2 (reverse p296_l50.2.1)⟩
abbrev StrictAccumulationOfUnion := exercise_2_8_d

theorem exercise_2_12 (S : Set ℝ) (x : ℝ) : {s | Nearest x S s}.encard ≤ 2 := by
  let radius := (PointDistance x S).toReal
  have candidates : {s | Nearest x S s} ⊆ {x - radius, x + radius} := by
    intro s nearest
    have equality : dist x s = radius := (dist_edist x s).trans (congrArg ENNReal.toReal nearest.2)
    rw [Real.dist_eq] at equality
    simp only [mem_insert_iff, mem_singleton_iff]
    rcases le_total s x with leftSide | rightSide
    · rw [abs_of_nonneg (sub_nonneg.mpr leftSide)] at equality
      left; linarith
    rw [abs_of_nonpos (sub_nonpos.mpr rightSide)] at equality
    right; linarith
  apply (encard_le_encard candidates).trans
  by_cases coincide : x - radius = x + radius
  · rw [coincide, pair_eq_singleton, encard_singleton]; exact one_le_two
  exact (encard_pair coincide).le
abbrev AtMostTwoRealNearestPoints := exercise_2_12

end OSearcoid.MetricSpaces.Chapter02
