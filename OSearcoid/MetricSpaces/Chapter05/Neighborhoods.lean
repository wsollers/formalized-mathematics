import OSearcoid.MetricSpaces.Chapter05.Balls
import OSearcoid.MetricSpaces.Chapter04.Products
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter05

open Set Metric Chapter01 Chapter02 Chapter04
open scoped ENNReal
variable {X : Type*} [MetricSpace X] {S : Set X}

theorem theorem_5_2_1_i (x : X) (S : Set X) :
    x ∈ closure S ↔ ∀ r > 0, (S ∩ ball x r).Nonempty := by
  rw [Metric.mem_closure_iff]
  simp only [Set.Nonempty, mem_inter_iff, mem_ball, dist_comm x, and_assoc]
abbrev ClosureByAllCenteredBalls := @theorem_5_2_1_i

theorem theorem_5_2_1_ii (x : X) (S : Set X) :
    x ∈ frontier S ↔ ∀ r > 0, (S ∩ ball x r).Nonempty ∧ (Sᶜ ∩ ball x r).Nonempty := by
  rw [frontier_eq_closure_inter_closure, mem_inter_iff, theorem_5_2_1_i, theorem_5_2_1_i]
  exact ⟨fun ⟨inside, outside⟩ r positive => ⟨inside r positive, outside r positive⟩,
    fun test => ⟨fun r positive => (test r positive).1, fun r positive => (test r positive).2⟩⟩
abbrev FrontierByTwoSidedBallIntersections := @theorem_5_2_1_ii

theorem theorem_5_2_1_iii (x : X) (S : Set X) :
    x ∈ interior S ↔ ∃ r > 0, ball x r ⊆ S :=
  mem_interior_iff_mem_nhds.trans Metric.mem_nhds_iff
abbrev InteriorByOneCenteredBall := @theorem_5_2_1_iii

theorem p093_l04 (x : X) (S : Set X) :
    PointDistance x S = 0 ↔ ∀ r > 0, (S ∩ ball x r).Nonempty :=
  mem_closure_iff_infEDist_zero.symm.trans (theorem_5_2_1_i x S)
abbrev ZeroPointDistanceByBallTests := @p093_l04

theorem p093_l06 (x : X) (S : Set X) (apart : PointDistance x S ≠ 0) :
    S = ∅ ∨ 0 < infDist x S ∧ Disjoint (ball x (infDist x S)) S := by
  rcases S.eq_empty_or_nonempty with empty | member
  · exact Or.inl empty
  exact Or.inr ⟨(infDist_pos_iff_notMem_closure member).mp
    (mt mem_closure_iff_infEDist_zero.mp apart), disjoint_ball_infDist⟩
abbrev PositiveClearanceGivesAnAvoidingBall := @p093_l06

theorem p093_l11 (x : X) (S : Set X) :
    x ∉ frontier S ↔ ∃ r > 0, ball x r ⊆ S ∨ ball x r ⊆ Sᶜ := by
  have outside (T : Set X) : x ∉ closure T ↔ ∃ r > 0, ball x r ⊆ Tᶜ := by
    rw [← theorem_5_2_1_iii, interior_compl, mem_compl_iff]
  rw [frontier_eq_closure_inter_closure, mem_inter_iff, not_and_or, outside, outside, compl_compl]
  constructor
  · rintro (⟨r, positive, misses⟩ | ⟨r, positive, inside⟩)
    · exact ⟨r, positive, Or.inr misses⟩
    exact ⟨r, positive, Or.inl inside⟩
  rintro ⟨r, positive, inside | misses⟩
  · exact Or.inr ⟨r, positive, inside⟩
  exact Or.inl ⟨r, positive, misses⟩
abbrev OffBoundaryExactlyWhenOneSideContainsABall := @p093_l11

theorem theorem_5_2_2_i_ii (_inhabited : S.Nonempty) :
    IsOpen S ↔ ∀ x ∈ S, ∃ r > 0, ball x r ⊆ S := Metric.isOpen_iff
abbrev OpennessByLocalBalls := @theorem_5_2_2_i_ii

theorem p093_l25 (opened : IsOpen S) :
    S = ⋃₀ {B | B ∈ ballFamily (dist : X → X → ℝ) ∧ B ⊆ S} := by
  refine Subset.antisymm ?_ (sUnion_subset fun _ member => member.2)
  intro x inside
  obtain ⟨r, positive, contained⟩ := Metric.isOpen_iff.mp opened x inside
  exact mem_sUnion.mpr ⟨ball x r, ⟨⟨x, r, positive, Set.ext fun y => by
    rw [mem_ball, dist_comm y x, mem_setOf_eq]⟩, contained⟩, mem_ball_self positive⟩
abbrev CanonicalUnionOfAllInscribedBalls := @p093_l25

theorem theorem_5_2_2_iii (inhabited : S.Nonempty) :
    IsOpen S ↔ ∃ family ⊆ ballFamily (dist : X → X → ℝ), family.Nonempty ∧ S = ⋃₀ family := by
  constructor
  · intro opened
    obtain ⟨x, inside⟩ := inhabited
    rw [p093_l25 opened] at inside
    obtain ⟨B, member, _⟩ := mem_sUnion.mp inside
    exact ⟨{A | A ∈ ballFamily (dist : X → X → ℝ) ∧ A ⊆ S}, fun _ belongs => belongs.1,
      ⟨B, member⟩, p093_l25 opened⟩
  rintro ⟨family, balls, _, rfl⟩
  refine isOpen_sUnion fun B member => ?_
  obtain ⟨a, r, _, rfl⟩ := balls member
  exact isOpen_lt (continuous_const.dist continuous_id) continuous_const
abbrev NonemptyOpenSetsAreNonemptyUnionsOfBalls := @theorem_5_2_2_iii

theorem example_5_2_3 (a : X) :
    (∀ x, x ∈ ball a (dist a x + 1)) ∧ (⋃ r > 0, ball a r) = univ := by
  have covers (x : X) : x ∈ ball a (dist a x + 1) := by
    rw [mem_ball, dist_comm]
    linarith
  exact ⟨covers, eq_univ_of_forall fun x => mem_iUnion₂.mpr
    ⟨dist a x + 1, by positivity, covers x⟩⟩
abbrev ConcentricBallsCoverTheSpace := @example_5_2_3

theorem clearance {x : X} (opened : IsOpen S) (proper : S ≠ univ) (inside : x ∈ S) :
    0 < infDist x Sᶜ := by
  apply (infDist_pos_iff_notMem_closure (nonempty_compl.mpr proper)).mp
  rwa [opened.isClosed_compl.closure_eq, notMem_compl_iff]

theorem example_5_2_4_extremes :
    (⋃₀ (∅ : Set (Set ℝ))) = ∅ ∧ (⋃ a : ℝ, ⋃ b > a, Ioo a b) = univ := by
  refine ⟨sUnion_empty, eq_univ_of_forall fun x => ?_⟩
  exact mem_iUnion.mpr ⟨x-1, mem_iUnion₂.mpr ⟨x+1, by linarith, by constructor <;> linarith⟩⟩
abbrev EmptyAndWholeLineIntervalCovers := example_5_2_4_extremes

theorem example_5_2_4 {U : Set ℝ} (opened : IsOpen U) (_inhabited : U.Nonempty)
    (proper : U ≠ univ) :
    (∀ x ∈ U, 0 < infDist x Uᶜ) ∧
    U = ⋃ x ∈ U, Ioo (x - infDist x Uᶜ) (x + infDist x Uᶜ) := by
  refine ⟨fun _ => clearance opened proper, ?_⟩
  simp_rw [← Real.ball_eq_Ioo]
  exact Subset.antisymm (fun x inside => mem_iUnion₂.mpr
    ⟨x, inside, mem_ball_self (clearance opened proper inside)⟩)
    (iUnion₂_subset fun _ _ => ball_infDist_compl_subset)
abbrev ProperOpenRealSetCoveredByClearanceIntervals := @example_5_2_4

theorem p093_l42 {U : Set ℝ} (opened : IsOpen U) :
    U = ⋃₀ {I | ∃ a b : ℝ, a < b ∧ I = Ioo a b ∧ I ⊆ U} := by
  refine Subset.antisymm ?_ (sUnion_subset fun _ ⟨_, _, _, _, contained⟩ => contained)
  intro x inside
  obtain ⟨r, positive, contained⟩ := Metric.isOpen_iff.mp opened x inside
  exact mem_sUnion.mpr ⟨ball x r, ⟨x-r, x+r, by linarith, Real.ball_eq_Ioo x r, contained⟩,
    mem_ball_self positive⟩
abbrev AllRealOpensAreUnionsOfBoundedOpenIntervals := @p093_l42

theorem example_5_2_5 :
    {z : ℂ | 0 < z.im} = ⋃ z : ℂ, ⋃ (_ : 0 < z.im), ball z z.im := by
  refine Subset.antisymm (fun z inside => mem_iUnion₂.mpr ⟨z, inside, mem_ball_self inside⟩)
    (iUnion₂_subset fun z _ w near => ?_)
  rw [mem_ball, dist_eq_norm] at near
  have lower := (abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt near)).1
  rw [Complex.sub_im] at lower
  change 0 < w.im
  linarith
abbrev UpperHalfPlaneAsUnionOfTangentDiscs := example_5_2_5

def squareAt (x : Euclidean 2) (r : ℝ) :=
  {y : Euclidean 2 | y 0 ∈ ball (x 0) r ∧ y 1 ∈ ball (x 1) r}

theorem p094_l38 (x : Euclidean 2) (r : ℝ) :
    squareAt x r = {y | y 0 ∈ Ioo (x 0-r) (x 0+r) ∧ y 1 ∈ Ioo (x 1-r) (x 1+r)} := by
  simp only [squareAt, Real.ball_eq_Ioo]
abbrev EqualCoordinateBallsGiveAnOpenSquare := p094_l38

theorem p094_l29_counterexample :
    ∀ x : Euclidean 2, PointDistance x (univ : Set (Euclidean 2))ᶜ = ∞ := by
  intro x
  rw [compl_univ, (example_2_2_2 _).2]
abbrev WholePlaneHasInfiniteClearance := p094_l29_counterexample

-- `proper` added because of Errata OSearcoid-007.
theorem example_5_2_6_proper {U : Set (Euclidean 2)} (opened : IsOpen U) (proper : U ≠ univ) :
    U = ⋃ x ∈ U, squareAt x (infDist x Uᶜ / √2) := by
  have rootPositive : 0 < √(2:ℝ) := by positivity
  refine Subset.antisymm (fun x inside => ?_) (iUnion₂_subset fun x inside y member => ?_)
  · have radius := div_pos (clearance opened proper inside) rootPositive
    exact mem_iUnion₂.mpr ⟨x, inside, mem_ball_self radius, mem_ball_self radius⟩
  apply ball_infDist_compl_subset (x := x)
  rw [mem_ball, dist_comm, example_1_1_8.1, Real.sqrt_lt' (clearance opened proper inside)]
  have coordinate {a b : ℝ} (close : b ∈ ball a (infDist x Uᶜ / √2)) :
      (b-a)^2 * 2 < infDist x Uᶜ ^ 2 := by
    rw [mem_ball, Real.dist_eq, lt_div_iff₀ rootPositive] at close
    have squared := pow_lt_pow_left₀ close (by positivity) (by decide : (2:ℕ) ≠ 0)
    rwa [mul_pow, sq_abs, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at squared
  linarith [coordinate member.1, coordinate member.2]
abbrev InscribedSquaresCoverProperEuclideanOpens := @example_5_2_6_proper

theorem p094_l35 :
    (⋃ x : Euclidean 2, ⋃ r > 0, squareAt x r) = univ :=
  eq_univ_of_forall fun x => mem_iUnion.mpr ⟨x, mem_iUnion₂.mpr
    ⟨1, zero_lt_one, mem_ball_self zero_lt_one, mem_ball_self zero_lt_one⟩⟩
abbrev FiniteRadiusSquaresCoverWholePlane := p094_l35

theorem theorem_5_3_1_i (Z : Set X) (x : Z) {r : ℝ} (_positive : 0 < r) :
    Subtype.val '' ball x r = Z ∩ ball x.val r := by
  exact (Subtype.image_ball x r).trans (inter_comm _ _)
abbrev OpenBallInASubspaceIsATrace := @theorem_5_3_1_i

theorem theorem_5_3_1_ii (Z : Set X) (x : Z) {r : ℝ} (_positive : 0 < r) :
    Subtype.val '' closedBall x r = Z ∩ closedBall x.val r := by
  exact (Subtype.image_closedBall x r).trans (inter_comm _ _)
abbrev ClosedBallInASubspaceIsATrace := @theorem_5_3_1_ii

theorem exercise_5_13 (S : Set X) :
    Dense S ↔ ∀ x : X, ∀ r > 0, (S ∩ ball x r).Nonempty :=
  forall_congr' fun x => theorem_5_2_1_i x S
abbrev DenseExactlyWhenEveryBallMeetsSet := @exercise_5_13

end OSearcoid.MetricSpaces.Chapter05
