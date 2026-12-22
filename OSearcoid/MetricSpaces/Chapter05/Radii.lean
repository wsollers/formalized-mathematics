import OSearcoid.MetricSpaces.Chapter05.Neighborhoods

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter05

open Set Metric Chapter01 Chapter02 Chapter04
open scoped ENNReal
variable {X : Type*} [MetricSpace X] {a : X} {r t : ℝ}

theorem p299_l28 (a : X) (positive : 0 < r) (localRadius : 0 < t) :
    min (t/2) (r/2) ∈ Ioo (0 : ℝ) r ∧ closedBall a (min (t/2) (r/2)) ⊆ ball a t :=
  ⟨⟨lt_min (half_pos localRadius) (half_pos positive),
      (min_le_right _ _).trans_lt (half_lt_self positive)⟩,
    closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self localRadius))⟩
abbrev HalfTheSmallerRadiusFitsTheClosedBall := @p299_l28

theorem exercise_5_2 {U : Set X} (_inhabited : U.Nonempty) (opened : IsOpen U)
    (inside : a ∈ U) (positive : 0 < r) :
    ∃ s ∈ Ioo (0 : ℝ) r, closedBall a s ⊆ U := by
  obtain ⟨t, posT, contained⟩ := Metric.isOpen_iff.mp opened a inside
  obtain ⟨bounds, nested⟩ := p299_l28 a positive posT
  exact ⟨_, bounds, nested.trans contained⟩
abbrev ArbitrarilySmallClosedBallsInsideOpenSets := @exercise_5_2

theorem exercise_5_3_a (a : X) (_positive : 0 < r) :
    ball a r = ⋃ s ∈ Ioo (0 : ℝ) r, ball a s := by
  refine Subset.antisymm ?_ (iUnion₂_subset fun _ bounds => ball_subset_ball bounds.2.le)
  intro x member
  obtain ⟨s, near, small⟩ := exists_between (mem_ball.mp member)
  exact mem_iUnion₂.mpr ⟨s, ⟨dist_nonneg.trans_lt near, small⟩, near⟩
abbrev OpenBallFromStrictlySmallerOpenBalls := @exercise_5_3_a

theorem exercise_5_3_b (a : X) (positive : 0 < r) :
    ball a r = ⋃ s ∈ Ioo (0 : ℝ) r, closedBall a s := by
  refine Subset.antisymm ?_ (iUnion₂_subset fun _ bounds => closedBall_subset_ball bounds.2)
  exact (exercise_5_3_a a positive).subset.trans (iUnion₂_subset fun s bounds _ near =>
    mem_iUnion₂.mpr ⟨s, bounds, ball_subset_closedBall near⟩)
abbrev OpenBallFromStrictlySmallerClosedBalls := @exercise_5_3_b

theorem exercise_5_3_c (a : X) (positive : 0 < r) :
    ball a r = ⋃ s ∈ Ioc (0 : ℝ) r, ball a s :=
  Subset.antisymm (fun _ member => mem_iUnion₂.mpr ⟨r, ⟨positive, le_rfl⟩, member⟩)
    (iUnion₂_subset fun _ bounds => ball_subset_ball bounds.2)
abbrev OpenBallUnionIncludingItsOwnRadius := @exercise_5_3_c

theorem exercise_5_3_d (a : X) (_positive : 0 < r) :
    closedBall a r = ⋂ s ∈ Ioi r, ball a s := by
  refine Subset.antisymm (fun _ member => mem_iInter₂.mpr fun _ larger =>
    closedBall_subset_ball larger member) ?_
  intro x member
  exact mem_closedBall.mpr (le_of_not_gt fun farther =>
    lt_irrefl _ (mem_ball.mp (mem_iInter₂.mp member (dist x a) farther)))
abbrev ClosedBallFromStrictlyLargerOpenBalls := @exercise_5_3_d

theorem exercise_5_3_e (a : X) (_positive : 0 < r) :
    closedBall a r = ⋂ s ∈ Ici r, closedBall a s :=
  Subset.antisymm (fun _ member => mem_iInter₂.mpr fun _ larger =>
    (mem_closedBall.mp member).trans larger)
    (fun _ member => mem_iInter₂.mp member r (mem_Ici.mpr le_rfl))
abbrev ClosedBallIntersectionIncludingItsOwnRadius := @exercise_5_3_e

theorem exercise_5_3_f (a : X) (_positive : 0 < r) :
    closedBall a r = ⋂ s ∈ Ioi r, closedBall a s := by
  refine Subset.antisymm (fun _ member => mem_iInter₂.mpr fun _ larger =>
    (mem_closedBall.mp member).trans (le_of_lt larger)) ?_
  intro x member
  apply mem_closedBall.mpr
  by_contra! far
  obtain ⟨s, above, below⟩ := exists_between far
  exact below.not_ge (mem_closedBall.mp (mem_iInter₂.mp member s above))
abbrev ClosedBallFromStrictlyLargerClosedBalls := @exercise_5_3_f

theorem p299_l30 (z : X) (positive : 0 < r) :
    ball z r = {z} ↔ ENNReal.ofReal r ≤ PointDistance z (univ \ {z}) := by
  constructor
  · intro singleton
    refine le_infEDist.mpr fun x outside => ?_
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg, dist_comm]
    exact le_of_not_gt fun near => outside.2 (singleton.subset (mem_ball.mpr near))
  intro lower
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_ball_self positive))
  intro x inside
  by_contra outside
  have bound := lower.trans (infEDist_le_edist_of_mem (show x ∈ univ \ {z} from ⟨trivial, outside⟩))
  rw [edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg, dist_comm] at bound
  exact (mem_ball.mp inside).not_ge bound
abbrev ExactIsolatingRadiusThresholdIncludingInfinity := @p299_l30

theorem exercise_5_4 (z : X) :
    z ∈ IsolatedPoints univ ↔ ∃ r > 0, ball z r = {z} := by
  rw [← (example_4_1_8_singleton z).2]
  constructor
  · intro opened
    obtain ⟨s, positive, contained⟩ := Metric.isOpen_iff.mp opened z rfl
    exact ⟨s, positive, Subset.antisymm contained (singleton_subset_iff.mpr
      (mem_ball_self positive))⟩
  rintro ⟨s, _, equal⟩
  rw [← equal]
  exact isOpen_ball
abbrev IsolatedExactlyWhenSomeBallIsSingleton := @exercise_5_4

theorem exercise_5_5_open (a : X) (positive : 0 < r) :
    ∃ s > 0, ball a r ⊆ closedBall a s := ⟨r, positive, ball_subset_closedBall⟩
abbrev EveryOpenBallFitsInAClosedBall := @exercise_5_5_open

theorem exercise_5_5_closed (a : X) (positive : 0 < r) :
    ∃ s > 0, closedBall a r ⊆ ball a s :=
  ⟨r+1, by positivity, closedBall_subset_ball (by linarith)⟩
abbrev EveryClosedBallFitsInAnOpenBall := @exercise_5_5_closed

theorem exercise_5_11 [Nonempty X] (strong : Ultrametric (dist : X → X → ℝ))
    {B : Set X} (presentation : ∃ x r, 0 < r ∧ B = ball x r) :
    ∀ y ∈ B, ∃ s > 0, B = ball y s := by
  obtain ⟨x, radius, positive, rfl⟩ := presentation
  intro y member
  have recenter {u v : X} (inside : v ∈ ball u radius) : ball u radius ⊆ ball v radius := by
    intro z near
    have close := mem_ball.mp inside
    rw [dist_comm] at close
    exact mem_ball.mpr ((strong.2 z u v).trans_lt (max_lt (mem_ball.mp near) close))
  refine ⟨radius, positive, Subset.antisymm (recenter member) (recenter ?_)⟩
  rwa [mem_ball, dist_comm]
abbrev EveryUltrametricBallMemberIsACenter := @exercise_5_11

end OSearcoid.MetricSpaces.Chapter05
