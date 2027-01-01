import Vasudeva.MetricSpaces.Chapter02.Density
import Vasudeva.MetricSpaces.Chapter02.Diameter
import Vasudeva.MetricSpaces.Chapter01.Area

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter02
open Set Metric Filter
open scoped Topology ENNReal
variable {X : Type*} [MetricSpace X] {x y z : X} {r s : ℝ}

theorem exercise_2_5_1 (_positive : 0 < s) (margin : s < r - dist x z) :
    ball z s ⊆ ball x r :=
  ball_subset_ball' (by rw [dist_comm]; exact (lt_sub_iff_add_lt.mp margin).le)
abbrev SmallerBallFits := @exercise_2_5_1

theorem exercise_2_5_2_inclusion (x : X) (r : ℝ) : closure (ball x r) ⊆ closedBall x r :=
  closure_minimal ball_subset_closedBall isClosed_closedBall
abbrev ClosedBallContainsClosure := @exercise_2_5_2_inclusion

theorem exercise_2_5_2_strict [Nontrivial X] (unit : UnitDiscrete X) (x : X) :
    closure (ball x 1) = {x} ∧ closedBall x 1 = univ ∧ closure (ball x 1) ⊂ closedBall x 1 := by
  have full : closedBall x 1 = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases same : y = x
    · simp [same]
    exact (unit y x same).le
  obtain ⟨y, different⟩ := exists_ne x
  rw [(example_2_1_2_iii unit x one_pos).1 le_rfl, isClosed_singleton.closure_eq, full]
  exact ⟨rfl, rfl, subset_univ _, fun covers => different (covers (mem_univ y))⟩
abbrev DiscreteClosureGap := @exercise_2_5_2_strict

-- `different` added because of Errata Vasudeva-021.
theorem exercise_2_5_3 (different : x ≠ y) :
    0 < dist x y / 2 ∧ Disjoint (ball x (dist x y / 2)) (ball y (dist x y / 2)) :=
  ⟨half_pos (dist_pos.mpr different), ball_disjoint_ball (by linarith)⟩
abbrev SeparateCenters := @exercise_2_5_3
theorem p105_l17_counterexample (x : X) (first : 0 < r) (second : 0 < s) :
    ¬Disjoint (ball x r) (ball x s) :=
  fun disjoint => disjoint_left.mp disjoint (mem_ball_self first) (mem_ball_self second)
abbrev CoincidentCentersMeet := @p105_l17_counterexample

theorem exercise_2_5_4 (common : z ∈ ball x r ∩ ball y s) :
    ∃ t > 0, ball z t ⊆ ball x r ∩ ball y s := by
  obtain ⟨a, positive, fits⟩ := exists_ball_subset_ball common.1
  obtain ⟨b, large, contained⟩ := exists_ball_subset_ball common.2
  exact ⟨min a b, lt_min positive large, subset_inter
    ((ball_subset_ball (min_le_left _ _)).trans fits)
    ((ball_subset_ball (min_le_right _ _)).trans contained)⟩
abbrev CommonCenterRefinement := @exercise_2_5_4

theorem exercise_2_5_5 {A : Set X} (_closed : IsClosed A)
    (small : ediam A ≤ ENNReal.ofReal r) (meets : (A ∩ ball x r).Nonempty) :
    A ⊆ ball x (2*r) := by
  obtain ⟨y, member, near⟩ := meets
  have positive := dist_nonneg.trans_lt (mem_ball.mp near)
  intro z inside
  have bound : dist z y ≤ r := by
    have comparison := (edist_le_ediam_of_mem inside member).trans small
    rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff positive.le] at comparison
  rw [mem_ball]; linarith [dist_triangle z y x, mem_ball.mp near]
abbrev DoubleRadiusCover := @exercise_2_5_5

def vanish (A : Set (Icc (0 : ℝ) 1)) := {f : UnitCurve | ∀ t ∈ A, f t = 0}

theorem p105_l44 (t : Icc (0 : ℝ) 1) : IsClosed {f : UnitCurve | f t = 0} :=
  isClosed_eq (continuous_eval_const t) continuous_const
abbrev ClosedEvaluationKernel := p105_l44
theorem exercise_2_5_6 (A : Set (Icc (0 : ℝ) 1)) : IsClosed (vanish A) := by
  have equality : vanish A = ⋂ t ∈ A, {f : UnitCurve | f t = 0} := by
    ext; simp [vanish]
  rw [equality]
  exact isClosed_biInter fun t _ => p105_l44 t
abbrev UniformZeroConditions := exercise_2_5_6

def leftEndpoint : Icc (0 : ℝ) 1 := ⟨0, by simp⟩
theorem p106_l07 :
    (∀ n, Chapter01.ramp n ∈ vanish {leftEndpoint} ∧
      Chapter01.areaDistance zero_le_one (Chapter01.ramp n) 1 = 1 / (2*((n : ℝ)+1))) ∧
    (1 : UnitCurve) ∉ vanish {leftEndpoint} := by
  exact ⟨fun n => ⟨by simp [vanish, Chapter01.ramp, leftEndpoint], Chapter01.p050_l40 n⟩,
    by simp [vanish]⟩
abbrev RampKernelWitness := p106_l07

theorem exercise_2_5_7 :
    letI areaMetric := (Chapter01.example_1_2_2_x ℝ (zero_lt_one : (0 : ℝ) < 1)).space
    letI := areaMetric.toUniformSpace.toTopologicalSpace
    ¬IsClosed (vanish {leftEndpoint}) := by
  letI areaMetric := (Chapter01.example_1_2_2_x ℝ (zero_lt_one : (0 : ℝ) < 1)).space
  letI := areaMetric.toUniformSpace.toTopologicalSpace
  intro closed
  have converges : Tendsto Chapter01.ramp atTop (𝓝 (1 : UnitCurve)) :=
    (@Chapter01.approaches_dist UnitCurve areaMetric Chapter01.ramp 1).mp Chapter01.p050_l26.1
  exact p106_l07.2 (closed.mem_of_tendsto converges (Eventually.of_forall fun n => (p106_l07.1 n).1))
abbrev AreaKernelNotClosed := exercise_2_5_7

theorem exercise_2_5_8 :
    IsClosed {z : SupSequences | ∃ a : ℝ, Tendsto (fun k => z k) atTop (𝓝 a)} := by
  rw [← closure_subset_iff_isClosed]
  intro z limit
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε positive
  obtain ⟨u, ⟨a, converges⟩, close⟩ := Metric.mem_closure_iff.mp limit (ε/3) (by positivity)
  have uniform (k : ℕ) : dist (z k) (u k) < ε/3 := by
    rw [dist_eq_norm] at close ⊢
    exact (lp.norm_apply_le_norm (by simp : (∞ : ℝ≥0∞) ≠ 0) (z-u) k).trans_lt close
  obtain ⟨N, tail⟩ := Metric.cauchySeq_iff.mp converges.cauchySeq (ε/3) (by positivity)
  refine ⟨N, fun i large j larger => ?_⟩
  calc
    dist (z i) (z j) ≤ dist (z i) (u i) + dist (u i) (z j) := dist_triangle _ _ _
    _ ≤ dist (z i) (u i) + (dist (u i) (u j) + dist (u j) (z j)) :=
      add_le_add_right (dist_triangle _ _ _) _
    _ < ε := by rw [dist_comm (u j)]; linarith [uniform i, uniform j, tail i large j larger]
abbrev ClosedConvergentSequences := exercise_2_5_8

theorem exercise_2_5_9 (A : Set X) : closure A = ⋂₀ {F | IsClosed F ∧ A ⊆ F} := rfl
abbrev ClosedSupersetsIntersection := @exercise_2_5_9
end Vasudeva.MetricSpaces.Chapter02
