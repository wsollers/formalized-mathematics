import Copson.MetricSpaces.Chapter03.ClosedSets
import Copson.MetricSpaces.Chapter02.Exercises
import Mathlib.Topology.MetricSpace.Ultra.Basic

noncomputable section
open Set Metric
namespace Copson.MetricSpaces.Chapter03
open Chapter02

variable {X Y : Type*}

theorem exercise_3_20_i (distance : X → X → ℝ) (nonnegative : ∀ x y, 0 ≤ distance x y)
    (separates : ∀ x y, distance x y = 0 ↔ x = y)
    (strong : ∀ x y z, distance x y ≤ max (distance x z) (distance y z)) :
    ∃ laws : IsMetric distance, letI := metricOfLaws laws; IsUltrametricDist X := by
  have reverse (x y : X) : distance x y ≤ distance y x := by
    simpa only [(separates x x).mpr rfl, max_eq_right (nonnegative y x)] using strong x y x
  have symmetric (x y : X) := (reverse x y).antisymm (reverse y x)
  have laws : IsMetric distance := by
    refine ⟨separates, fun x y z => (strong y z x).trans ?_⟩
    rw [symmetric y x, symmetric z x]
    exact max_le (le_add_of_nonneg_right (nonnegative x z)) (le_add_of_nonneg_left (nonnegative x y))
  refine ⟨laws, ?_⟩
  letI : MetricSpace X := metricOfLaws laws
  refine ⟨fun x y z => ?_⟩
  change distance x z ≤ max (distance x y) (distance y z)
  rw [symmetric y z]
  exact strong x z y
abbrev StrongTriangleGivesMetric := @exercise_3_20_i

section Ultra
variable [MetricSpace X] [IsUltrametricDist X]

theorem exercise_3_20_ii (center : X) {radius : ℝ} (_positive : 0 < radius) :
    IsClopen (ball center radius) := IsUltrametricDist.isClopen_ball center radius
abbrev UltrametricBallClopen := @exercise_3_20_ii

theorem exercise_3_20_iii (center : X) {radius : ℝ} (positive : 0 < radius) :
    IsClopen (closedBall center radius) := IsUltrametricDist.isClopen_closedBall center positive.ne'
abbrev UltrametricClosedBallClopen := @exercise_3_20_iii

theorem exercise_3_20_iv {x y : X} {r s : ℝ} (_firstPositive : 0 < r) (_secondPositive : 0 < s)
    (meeting : (closedBall x r ∩ closedBall y s).Nonempty) :
    closedBall x r ⊆ closedBall y s ∨ closedBall y s ⊆ closedBall x r := by
  obtain ⟨point, first, second⟩ := meeting
  rw [IsUltrametricDist.closedBall_eq_of_mem first, IsUltrametricDist.closedBall_eq_of_mem second]
  exact (le_total r s).imp closedBall_subset_closedBall closedBall_subset_closedBall
abbrev MeetingUltrametricClosedBallsNested := @exercise_3_20_iv

end Ultra

section Products
variable [MetricSpace X] [MetricSpace Y] {A : Set X} {B : Set Y}

theorem exercise_3_21_metric (x y : X × Y) :
    dist x y = max (dist x.1 y.1) (dist x.2 y.2) := Prod.dist_eq
abbrev MaximumProductDistance := @exercise_3_21_metric

theorem exercise_3_21_i (a : X) (b : Y) {radius : ℝ} (_positive : 0 < radius) :
    ball (a, b) radius = ball a radius ×ˢ ball b radius := (ball_prod_same a b radius).symm
abbrev ProductBallFactors := @exercise_3_21_i

theorem exercise_3_21_ii (a : X) (b : Y) {radius : ℝ} (_positive : 0 < radius) :
    closedBall (a, b) radius = closedBall a radius ×ˢ closedBall b radius :=
  (closedBall_prod_same a b radius).symm
abbrev ProductClosedBallFactors := @exercise_3_21_ii

theorem exercise_3_21_iii (openA : IsOpen A) (openB : IsOpen B) : IsOpen (A ×ˢ B) :=
  openA.prod openB
abbrev OpenRectangle := @exercise_3_21_iii

theorem exercise_3_21_iv (A : Set X) (B : Set Y) :
    closure (A ×ˢ B) = closure A ×ˢ closure B := closure_prod_eq
abbrev RectangleClosure := @exercise_3_21_iv

theorem exercise_3_21_v_counterexample :
    IsClosed ((∅ : Set ℝ) ×ˢ Ioc (0 : ℝ) 1) ∧ ¬ IsClosed (Ioc (0 : ℝ) 1) :=
  ⟨by simp, p046_l16.2.2⟩
abbrev EmptyProductMasksNonclosedFactor := exercise_3_21_v_counterexample

-- Empty alternatives added because of Errata Copson-013.
theorem exercise_3_21_v_corrected (A : Set X) (B : Set Y) :
    IsClosed (A ×ˢ B) ↔ A = ∅ ∨ B = ∅ ∨ (IsClosed A ∧ IsClosed B) := by
  constructor
  · intro closed
    rcases A.eq_empty_or_nonempty with emptyA | ⟨a, inA⟩
    · exact Or.inl emptyA
    rcases B.eq_empty_or_nonempty with emptyB | ⟨b, inB⟩
    · exact Or.inr (Or.inl emptyB)
    have contains : closure A ×ˢ closure B ⊆ A ×ˢ B := by
      rw [← closure_prod_eq]
      exact closed.closure_subset
    exact Or.inr (Or.inr
      ⟨isClosed_of_closure_subset fun x member =>
        (contains (show (x, b) ∈ closure A ×ˢ closure B from ⟨member, subset_closure inB⟩)).1,
       isClosed_of_closure_subset fun y member =>
        (contains (show (a, y) ∈ closure A ×ˢ closure B from ⟨subset_closure inA, member⟩)).2⟩)
  · rintro (rfl | rfl | ⟨closedA, closedB⟩)
    · simp
    · simp
    · exact closedA.prod closedB
abbrev ClosedProductExactCriterion := @exercise_3_21_v_corrected

end Products

end Copson.MetricSpaces.Chapter03
