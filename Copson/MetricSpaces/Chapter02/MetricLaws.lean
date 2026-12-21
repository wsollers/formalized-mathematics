import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith

noncomputable section
namespace Copson.MetricSpaces.Chapter02

variable {X Y : Type*}

def p025_l04 (distance : X → X → ℝ) : Prop :=
  (∀ x y, distance x y = 0 ↔ x = y) ∧
  ∀ x y z, distance y z ≤ distance x y + distance x z
abbrev IsMetric (distance : X → X → ℝ) := p025_l04 distance

abbrev p025_l12 (X : Type*) := MetricSpace X
abbrev MetricStructure := p025_l12

theorem p025_l13 [MetricSpace X] : IsMetric (Dist.dist : X → X → ℝ) :=
  ⟨fun _ _ => dist_eq_zero, fun x y z => by
    rw [dist_comm x y]
    exact dist_triangle y x z⟩
abbrev StandardMetricLaws := @p025_l13

theorem p025_l16 (first second : MetricSpace X)
    (different : @dist X first.toPseudoMetricSpace.toDist ≠
      @dist X second.toPseudoMetricSpace.toDist) : first ≠ second := by
  rintro rfl
  exact different rfl
abbrev DifferentDistancesDifferentStructures := @p025_l16

section Laws
variable {distance : X → X → ℝ} (laws : IsMetric distance)
include laws

theorem p025_l25 (x y : X) : 0 ≤ distance x y := by
  linarith [laws.2 x y y, (laws.1 y y).mpr rfl]
abbrev DistanceNonnegative := @p025_l25

theorem p025_l27 (x y : X) : distance y x ≤ distance x y := by
  simpa only [(laws.1 x x).mpr rfl, add_zero] using laws.2 x y x
abbrev ReverseDistanceBound := @p025_l27

theorem p026_l02 (x y : X) : distance x y = distance y x :=
  le_antisymm (p025_l27 laws y x) (p025_l27 laws x y)
abbrev DistanceSymmetric := @p026_l02

theorem p026_l05 (x y z : X) : distance x y ≤ distance x z + distance z y := by
  rw [p026_l02 laws x z]
  exact laws.2 z x y
abbrev TriangleInequality := @p026_l05

theorem p026_l14 (x y z : X) : |distance x y - distance x z| ≤ distance y z := by
  rw [abs_le]
  constructor <;> linarith [p026_l05 laws x y z, p026_l05 laws x z y, p026_l02 laws y z]
abbrev ReverseTriangleInequality := @p026_l14

end Laws

def metricOfLaws {distance : X → X → ℝ} (valid : IsMetric distance) : MetricSpace X where
  dist := distance
  dist_self x := (valid.1 x x).mpr rfl
  dist_comm := p026_l02 valid
  dist_triangle x y z := p026_l05 valid x z y
  eq_of_dist_eq_zero := (valid.1 _ _).mp

theorem p026_l12 (distance : X → X → ℝ) :
    IsMetric distance ↔ ∃ structureOnX : MetricSpace X,
      @dist X structureOnX.toPseudoMetricSpace.toDist = distance := by
  constructor
  · intro laws
    exact ⟨metricOfLaws laws, rfl⟩
  · rintro ⟨structureOnX, rfl⟩
    letI := structureOnX
    exact p025_l13
abbrev MetricCharacterization := @p026_l12

theorem pullbackMetric [MetricSpace Y] (map : X → Y) (injective : Function.Injective map) :
    IsMetric (fun x y => dist (map x) (map y)) :=
  ⟨fun _ _ => dist_eq_zero.trans injective.eq_iff,
    fun x y z => (p025_l13 (X := Y)).2 (map x) (map y) (map z)⟩

def p026_l20 (distance : X → X → ℝ) : Prop :=
  ∃ bound : ℝ, 0 < bound ∧ ∀ x y, distance x y ≤ bound
abbrev IsBoundedMetric (distance : X → X → ℝ) := p026_l20 distance

theorem p026_l23 (distance : X → X → ℝ) :
    ¬ IsBoundedMetric distance ↔ ∀ bound : ℝ, ∃ x y, bound < distance x y := by
  constructor
  · intro unbounded bound
    by_contra! bounded
    exact unbounded ⟨max 1 bound, zero_lt_one.trans_le (le_max_left _ _),
      fun x y => (bounded x y).trans (le_max_right _ _)⟩
  · rintro exceeds ⟨bound, _, upper⟩
    obtain ⟨x, y, larger⟩ := exceeds bound
    exact larger.not_ge (upper x y)
abbrev UnboundedDistances := @p026_l23

theorem boundedUnivIff [MetricSpace X] :
    Bornology.IsBounded (Set.univ : Set X) ↔ IsBoundedMetric (Dist.dist : X → X → ℝ) := by
  constructor
  · intro bounded
    obtain ⟨bound, positive, upper⟩ := (Metric.isBounded_iff_exists_ge 1).mp bounded
    exact ⟨bound, zero_lt_one.trans_le positive, fun _ _ => upper (Set.mem_univ _) (Set.mem_univ _)⟩
  · rintro ⟨bound, _, upper⟩
    exact Metric.isBounded_iff.mpr ⟨bound, fun x _ y _ => upper x y⟩

end Copson.MetricSpaces.Chapter02
