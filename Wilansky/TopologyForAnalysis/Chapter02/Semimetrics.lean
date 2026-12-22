import Wilansky.TopologyForAnalysis.Chapter01.Euclidean
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.NormNum

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter02
open Set Chapter01
variable {X Y : Type*}

structure definition_2_2_1 (d : X → X → ℝ) : Prop where
  nonnegative : ∀ x y, 0 ≤ d x y
  symmetric : ∀ x y, d x y = d y x
  diagonal : ∀ x, d x x = 0
  triangle : ∀ x y z, d x z ≤ d x y + d y z
abbrev IsSemimetric := @definition_2_2_1

def p032_l50 (d : X → X → ℝ) := IsSemimetric d ∧ ∀ x y, x ≠ y → 0 < d x y
abbrev IsMetric := @p032_l50

abbrev definition_2_2_2 (X : Type*) := PseudoMetricSpace X
abbrev SemimetricSpace := definition_2_2_2
abbrev p032_l53 (X : Type*) := MetricSpace X
abbrev SeparatedMetricSpace := p032_l53

def asSpace {d : X → X → ℝ} (valid : IsSemimetric d) : PseudoMetricSpace X where
  dist := d
  dist_self := valid.diagonal
  dist_comm := valid.symmetric
  dist_triangle := valid.triangle

theorem distSemimetric [PseudoMetricSpace X] : IsSemimetric (dist : X → X → ℝ) :=
  ⟨fun _ _ => dist_nonneg, dist_comm, dist_self, dist_triangle⟩

theorem distMetric [MetricSpace X] : IsMetric (dist : X → X → ℝ) :=
  ⟨distSemimetric, fun _ _ different => dist_pos.mpr different⟩

open Classical in
def discreteDistance (x y : X) : ℝ := if x = y then 0 else 1

theorem example_2_2_1 (X : Type*) : IsMetric (discreteDistance (X := X)) := by
  classical
  refine ⟨⟨fun x y => ?_, fun x y => ?_, fun x => ?_, fun x y z => ?_⟩, fun x y different => ?_⟩
  · unfold discreteDistance; split <;> norm_num
  · simp [discreteDistance, eq_comm]
  · simp [discreteDistance]
  · by_cases left : x = y
    · subst x; simp [discreteDistance]
    by_cases right : y = z
    · subst z; simp [discreteDistance]
    unfold discreteDistance
    rw [if_neg left, if_neg right]
    split <;> norm_num
  · simp [discreteDistance, different]
abbrev DiscreteMetricLaw := example_2_2_1

theorem example_2_2_2 (X : Type*) : IsSemimetric (fun _ _ : X => 0) :=
  ⟨fun _ _ => le_rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => by simp⟩
abbrev ZeroSemimetric := example_2_2_2

theorem example_2_2_3 (n : ℕ+) : IsMetric (dist : RealSpace n → RealSpace n → ℝ) :=
  distMetric
abbrev EuclideanMetricLaw := example_2_2_3

def p033_l24 (point : RealSpace 3) := |point 0| + |point 1|
abbrev HorizontalGauge := p033_l24

theorem problem_2_2_4_hint (x y : RealSpace 3) :
    HorizontalGauge (x+y) ≤ HorizontalGauge x + HorizontalGauge y := by
  change |x 0 + y 0| + |x 1 + y 1| ≤ (|x 0| + |x 1|) + (|y 0| + |y 1|)
  linarith [abs_add_le (x 0) (y 0), abs_add_le (x 1) (y 1)]
abbrev HorizontalSubadditivity := problem_2_2_4_hint

theorem problem_2_2_4 (x y z : RealSpace 3) :
    HorizontalGauge (x-z) ≤ HorizontalGauge (x-y) + HorizontalGauge (y-z) := by
  simpa only [sub_add_sub_cancel] using problem_2_2_4_hint (x-y) (y-z)
abbrev HorizontalTriangle := problem_2_2_4

def triple (x y z : ℝ) : RealSpace 3 := WithLp.toLp 2 ![x,y,z]

theorem p033_l27 : triple 1 2 3 ≠ triple 1 2 4 ∧ HorizontalGauge (triple 1 2 3 - triple 1 2 4) = 0 := by
  constructor
  · intro equal
    have impossible : (3 : ℝ) = 4 := congrArg (fun point : RealSpace 3 => point 2) equal
    norm_num at impossible
  · change |(1:ℝ)-1| + |(2:ℝ)-2| = 0
    simp
abbrev VerticalPairCoincides := p033_l27

theorem example_2_2_4 :
    let d := fun x y => HorizontalGauge (x-y)
    IsSemimetric d ∧ ¬ IsMetric d := by
  refine ⟨⟨fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _), ?_, ?_, problem_2_2_4⟩, ?_⟩
  · intro x y
    exact congrArg₂ (· + ·) (abs_sub_comm (x 0) (y 0)) (abs_sub_comm (x 1) (y 1))
  · intro x; simp [HorizontalGauge, p033_l24]
  · intro separated
    exact (separated.2 _ _ p033_l27.1).ne' p033_l27.2
abbrev HorizontalSemimetricOnly := example_2_2_4

abbrev p033_l30 := C(Icc (0 : ℝ) 1, ℝ)
abbrev UnitIntervalFunctions := p033_l30

theorem p033_l32 (f : UnitIntervalFunctions) :
    IsGreatest (range fun x => |f x|) ‖f‖ := by
  haveI : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  obtain ⟨point,_,maximal⟩ := isCompact_univ.exists_isMaxOn univ_nonempty f.continuous.norm.continuousOn
  have equality : ‖f point‖ = ‖f‖ :=
    le_antisymm (f.norm_coe_le_norm point) ((f.norm_le (norm_nonneg _)).2 fun x => maximal (mem_univ x))
  refine ⟨⟨point, by simpa [Real.norm_eq_abs] using equality⟩, ?_⟩
  rintro _ ⟨x,rfl⟩
  simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
abbrev UniformNormMaximum := p033_l32

theorem p033_l36 (f g : UnitIntervalFunctions) (x : Icc (0 : ℝ) 1) :
    |f x + g x| ≤ |f x| + |g x| ∧ |f x| + |g x| ≤ ‖f‖ + ‖g‖ :=
  ⟨abs_add_le _ _,add_le_add ((p033_l32 f).2 ⟨x,rfl⟩) ((p033_l32 g).2 ⟨x,rfl⟩)⟩
abbrev PointwiseUniformNormBound := p033_l36

theorem example_2_2_5 :
    IsMetric (fun f g : UnitIntervalFunctions => ‖f-g‖) ∧
    ∀ f g : UnitIntervalFunctions, ‖f+g‖ ≤ ‖f‖ + ‖g‖ := by
  refine ⟨?_, norm_add_le⟩
  simpa only [show (dist : UnitIntervalFunctions → UnitIntervalFunctions → ℝ) =
    fun f g => ‖f-g‖ from funext fun f => funext (dist_eq_norm f)] using
    (distMetric (X := UnitIntervalFunctions))
abbrev UniformMetricLaw := example_2_2_5

abbrev p033_l40 [PseudoMetricSpace X] (a : X) (r : ℝ) := Metric.ball a r
abbrev Cell := @p033_l40
abbrev p033_l41 [PseudoMetricSpace X] (a : X) (r : ℝ) := Metric.closedBall a r
abbrev Disc := @p033_l41
abbrev p033_l42 [PseudoMetricSpace X] (a : X) (r : ℝ) := Metric.sphere a r
abbrev Circumference := @p033_l42
abbrev p033_l44 (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1
abbrev UnitSphere := p033_l44

theorem p033_l45 (point : RealSpace 2) :
    point ∈ UnitSphere 1 ↔ point 0 ^ 2 + point 1 ^ 2 = 1 := by
  change dist point 0 = 1 ↔ _
  rw [dist_zero_right]
  have square : ‖point‖ ^ 2 = point 0 ^ 2 + point 1 ^ 2 :=
    (EuclideanSpace.real_norm_sq_eq (n := Fin 2) point).trans
      (Fin.sum_univ_two (fun i : Fin 2 => point i ^ 2))
  constructor <;> intro equality <;> nlinarith [norm_nonneg point]
abbrev PlaneCircleEquation := p033_l45

theorem p033_l46 [PseudoMetricSpace X] (a : X) :
    Metric.ball a 0 = ∅ ∧ Metric.closedBall a (-1) = ∅ := by
  constructor <;> ext x <;> simp [Metric.mem_ball, Metric.mem_closedBall, not_lt.mpr dist_nonneg,
    not_le.mpr (show -1 < dist x a by linarith [dist_nonneg (x := x) (y := a)])]
abbrev EmptyCellAndDisc := @p033_l46

theorem p033_l48 [PseudoMetricSpace X] (unit : ∀ x y : X, dist x y = discreteDistance x y) (a : X) :
    Metric.sphere a (1/2) = ∅ ∧ Metric.closedBall a (1/2) = {a} ∧ Metric.closedBall a (1/3) = {a} := by
  refine ⟨?_,?_,?_⟩ <;> ext x <;> by_cases same : x = a <;>
    norm_num [Metric.mem_sphere, Metric.mem_closedBall, unit, discreteDistance, same]
abbrev DiscreteMissingSphereRepeatedDisc := @p033_l48

abbrev p033_l50 [PseudoMetricSpace X] (x : X) (A : Set X) := Metric.infDist x A
abbrev PointDistance := @p033_l50

def p033_l52 [PseudoMetricSpace X] (A B : Set X) : ℝ := ⨅ pair : A × B, dist pair.1.val pair.2.val
abbrev SetDistance := @p033_l52
abbrev p033_l54 [PseudoMetricSpace X] (A : Set X) := Metric.ediam A
abbrev ExtendedDiameter := @p033_l54

theorem p033_l57 [PseudoMetricSpace X] (A : Set X) :
    Bornology.IsBounded A ↔ Metric.ediam A ≠ ⊤ := Metric.isBounded_iff_ediam_ne_top
abbrev FiniteDiameterTest := @p033_l57

theorem lemma_2_2_1 [PseudoMetricSpace X] (x y : X) {A : Set X} (_inhabited : A.Nonempty) :
    |Metric.infDist x A - Metric.infDist y A| ≤ dist x y := by
  have first : Metric.infDist x A ≤ Metric.infDist y A + dist x y := Metric.infDist_le_infDist_add_dist
  have second : Metric.infDist y A ≤ Metric.infDist x A + dist y x := Metric.infDist_le_infDist_add_dist
  rw [dist_comm y x] at second
  exact abs_le.mpr ⟨by linarith, by linarith⟩
abbrev DistanceToSetLipschitz := @lemma_2_2_1

def p034_l14 [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : X → Y) :=
  Function.Injective f ∧ Isometry f
abbrev IsometryInto := @p034_l14
def p034_l18 [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : X → Y) :=
  IsometryInto f ∧ Function.Surjective f
abbrev IsometryOnto := @p034_l18
def p034_l20 (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :=
  ∃ f : X → Y, IsometryOnto f
abbrev AreIsometric := p034_l20

theorem problem_2_2_10 [MetricSpace X] [PseudoMetricSpace Y] (f : X → Y)
    (preserves : ∀ x y, dist (f x) (f y) = dist x y) : IsometryInto f :=
  ⟨(isometry_iff_dist_eq.2 preserves).injective, isometry_iff_dist_eq.2 preserves⟩
abbrev MetricDomainForcesInjection := @problem_2_2_10

theorem example_2_2_6 : IsometryInto (fun x : ℝ => (EuclideanSpace.single 0 x : RealSpace 2)) :=
  problem_2_2_10 _ (fun x y => EuclideanSpace.dist_single_same _ x y)
abbrev HorizontalAxisEmbedding := example_2_2_6

theorem pullbackLaw [PseudoMetricSpace Y] (projection : X → Y) :
    IsSemimetric (fun x y => dist (projection x) (projection y)) :=
  ⟨fun _ _ => dist_nonneg, fun _ _ => dist_comm _ _, fun _ => dist_self _,
    fun _ _ _ => dist_triangle _ _ _⟩

theorem example_2_2_7 :
    let height : RealSpace 3 → ℝ := fun point => point 2
    let heightSpace := asSpace (pullbackLaw height)
    (∀ x y : RealSpace 3, @dist _ heightSpace.toDist x y = |(x-y) 2|) ∧
      @Isometry (RealSpace 3) ℝ heightSpace.toPseudoEMetricSpace inferInstance height ∧
      ¬ @IsometryInto (RealSpace 3) ℝ heightSpace inferInstance height := by
  intro height heightSpace
  refine ⟨fun x y => Real.dist_eq (height x) (height y),
    (@isometry_iff_dist_eq (RealSpace 3) ℝ heightSpace inferInstance height).2
      (fun _ _ => rfl), ?_⟩
  intro embedding
  have same : triple 0 0 0 = triple 1 0 0 := embedding.1 rfl
  have impossible : (0 : ℝ) = 1 := congrArg (fun point : RealSpace 3 => point 0) same
  exact zero_ne_one impossible
abbrev HeightPreservesButCollapses := example_2_2_7

end Wilansky.TopologyForAnalysis.Chapter02
