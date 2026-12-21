import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter01

variable {X Y : Type*} {d : X → X → ℝ}

structure definition_1_1_1 (d : X → X → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  zero : ∀ x y, d x y = 0 ↔ x = y
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z
abbrev IsMetric {X : Type*} := @definition_1_1_1 X

theorem metricDist (X : Type*) [MetricSpace X] : IsMetric (dist : X → X → ℝ) :=
  ⟨fun _ _ => dist_nonneg, fun _ _ => dist_eq_zero, dist_comm, dist_triangle⟩

def definition_1_1_1.toSpace (metric : IsMetric d) : MetricSpace X where
  dist := d
  dist_self x := (metric.zero x x).mpr rfl
  dist_comm := metric.symm
  dist_triangle := metric.triangle
  eq_of_dist_eq_zero := fun equality => (metric.zero _ _).mp equality

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem p021_l10 : IsMetric (dist : Euclidean 2 → Euclidean 2 → ℝ) := metricDist _
abbrev PlaneDistanceLaws := p021_l10

theorem theorem_1_1_2 (metric : IsMetric d) (a b c : X) :
    |d a b - d b c| ≤ d a c := by
  rw [abs_le]
  constructor <;> linarith [metric.triangle a c b, metric.triangle b a c,
    metric.symm b a, metric.symm b c]
abbrev ReverseTriangle := @theorem_1_1_2

theorem example_1_1_3 : IsMetric (fun x y : ℝ => |x - y|) ∧
    ∀ x y : ℝ, dist x y = if y ≤ x then x - y else y - x := by
  constructor
  · exact metricDist ℝ
  intro x y
  rw [Real.dist_eq]
  split
  · exact abs_of_nonneg (by linarith)
  · rw [abs_of_neg (by linarith : x - y < 0)]; ring
abbrev RealDistanceByOrder := example_1_1_3

theorem p022_l21 (a x b : ℝ) :
    ((a ≤ x ∧ x ≤ b ∨ b ≤ x ∧ x ≤ a) ↔
      |x - a| ≤ |a - b| ∧ |x - b| ≤ |a - b|) ∧
    ((a ≤ x ∧ x ≤ b ∨ b ≤ x ∧ x ≤ a) ↔ |a - b| = |a - x| + |x - b|) := by
  rw [abs_sub_comm a x]
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> grind
abbrev BetweennessTests := p022_l21

theorem example_1_1_4 (X : Type*) [Subsingleton X] (distance : X → X → ℝ) :
    IsMetric distance ↔ distance = fun _ _ => 0 := by
  constructor
  · intro metric
    exact funext fun x => funext fun y => (metric.zero x y).mpr (Subsingleton.elim x y)
  rintro rfl
  exact ⟨fun _ _ => le_rfl, fun x y => iff_of_true rfl (Subsingleton.elim x y),
    fun _ _ => rfl, fun _ _ _ => by simp⟩
abbrev UniqueSubsingletonMetric := @example_1_1_4

theorem normDistance (V : Type*) [NormedAddCommGroup V] : IsMetric (fun x y : V => ‖x - y‖) := by
  have formula : (dist : V → V → ℝ) = fun x y => ‖x - y‖ :=
    funext fun _ => funext fun _ => dist_eq_norm _ _
  rw [← formula]
  exact metricDist _

theorem example_1_1_5 : IsMetric (fun z w : ℂ => ‖z - w‖) ∧
    ∀ a b : ℝ, ‖(a : ℂ) - (b : ℂ)‖ = |a - b| :=
  ⟨normDistance _, fun a b => by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]⟩
abbrev ComplexDistanceExtendsReal := example_1_1_5

theorem pullMetric (metric : IsMetric d) (f : Y → X) (injective : Function.Injective f) :
    IsMetric (fun a b => d (f a) (f b)) :=
  ⟨fun _ _ => metric.nonneg _ _, fun _ _ => (metric.zero _ _).trans injective.eq_iff,
    fun _ _ => metric.symm _ _, fun _ _ _ => metric.triangle _ _ _⟩

theorem example_1_1_6 (center : Euclidean 2) (radius : ℝ) :
    IsMetric (fun a b : Metric.sphere center radius => dist a.val b.val) :=
  pullMetric (metricDist _) Subtype.val Subtype.val_injective
abbrev CircleChordDistance := example_1_1_6

open scoped Classical in
def discrete (x y : X) : ℝ := if x = y then 0 else 1

theorem example_1_1_7 (X : Type*) : IsMetric (discrete : X → X → ℝ) := by
  classical
  constructor
  · intro x y; unfold discrete; split <;> norm_num
  · intro x y; simp [discrete]
  · intro x y; simp [discrete, eq_comm]
  intro x y z
  by_cases equal : x = y
  · subst y; simp [discrete]
  unfold discrete
  split_ifs <;> norm_num <;> grind
abbrev DiscreteMetric := @example_1_1_7

theorem scaleMetric (metric : IsMetric d) {scale : ℝ} (positive : 0 < scale) :
    IsMetric (fun x y => scale * d x y) := by
  refine ⟨fun x y => mul_nonneg positive.le (metric.nonneg x y), ?_,
    fun x y => congrArg (scale * ·) (metric.symm x y), ?_⟩
  · intro x y; simp [mul_eq_zero, positive.ne', metric.zero]
  intro x y z
  simpa only [mul_add] using mul_le_mul_of_nonneg_left (metric.triangle x y z) positive.le

theorem p023_l16 [Nontrivial X] (metric : IsMetric d) {scale : ℝ}
    (positive : 0 < scale) (different : scale ≠ 1) :
    IsMetric (fun x y => scale * d x y) ∧ (fun x y => scale * d x y) ≠ d := by
  refine ⟨scaleMetric metric positive, fun same => different ?_⟩
  obtain ⟨x, y, distinct⟩ := exists_pair_ne X
  apply mul_right_cancel₀ (show d x y ≠ 0 from mt (metric.zero x y).mp distinct)
  rw [one_mul]
  exact congrFun (congrFun same x) y
abbrev DistinctPositiveRescalings := @p023_l16

def compress (t : ℝ) := t / (1 + t)

theorem p023_l20 {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (upper : z ≤ x + y) : compress z ≤ compress x + compress y := by
  unfold compress
  calc
    _ ≤ (x + y) / (1 + (x + y)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    _ ≤ _ := by
      rw [add_div]
      exact add_le_add (div_le_div_of_nonneg_left hx (by positivity) (by linarith))
        (div_le_div_of_nonneg_left hy (by positivity) (by linarith))
abbrev CompressionTriangle := @p023_l20

theorem p023_l22 (metric : IsMetric d) :
    IsMetric (fun a b => compress (d a b)) ∧
    ∀ a b, compress (d a b) ∈ Set.Ico (0 : ℝ) 1 := by
  have bounds (a b : X) : compress (d a b) ∈ Set.Ico (0 : ℝ) 1 := by
    have nonnegative := metric.nonneg a b
    unfold compress
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  refine ⟨⟨fun a b => (bounds a b).1, ?_, fun a b => congrArg compress (metric.symm a b),
    fun a b c => p023_l20 (metric.nonneg a b) (metric.nonneg b c) (metric.nonneg a c)
      (metric.triangle a b c)⟩, bounds⟩
  intro a b
  have positive : 0 < 1 + d a b := by linarith [metric.nonneg a b]
  simp [compress, div_eq_zero_iff, positive.ne', metric.zero]
abbrev BoundedMetricTransform := @p023_l22

end OSearcoid.MetricSpaces.Chapter01
