import Bruckner.ElementaryRealAnalysis.Chapter11.Coordinates
import Mathlib.Topology.MetricSpace.Basic

/-! §§13.1–2. Candidate distances on the same type can be compared
without changing its ambient instances. Mathlib permits an empty carrier;
the text additionally asks that a metric space have a point. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Chapter11

variable {X : Type*}

def definition_13_1 (d : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
  (∀ x y, d x y = d y x) ∧ (∀ x y z, d x y ≤ d x z + d z y)

abbrev MetricLaws := @definition_13_1

def metricOfLaws {d : X → X → ℝ} (h : MetricLaws d) : MetricSpace X where
  dist := d
  dist_self x := (h.2.1 x x).mpr rfl
  dist_comm := h.2.2.1
  dist_triangle x y z := h.2.2.2 x z y
  eq_of_dist_eq_zero := fun {x y} => (h.2.1 x y).mp

theorem p819_l09 [MetricSpace X] : MetricLaws (dist : X → X → ℝ) :=
  ⟨fun _ _ => dist_nonneg, fun _ _ => dist_eq_zero, dist_comm,
    fun x y z => dist_triangle x z y⟩

abbrev DistanceSatisfiesTheFourMetricLaws := @p819_l09

theorem definition_13_1_iff (d : X → X → ℝ) :
    MetricLaws d ↔ ∃ m : MetricSpace X, ∀ x y, @dist X m.toDist x y = d x y := by
  constructor
  · exact fun h => ⟨metricOfLaws h, fun _ _ => rfl⟩
  · rintro ⟨m, he⟩
    letI : MetricSpace X := m
    have hd : (dist : X → X → ℝ) = d := funext fun x => funext (he x)
    exact hd ▸ (p819_l09 (X := X))

abbrev FourLawsIffRealizedByAMetricSpace := @definition_13_1_iff

abbrev definition_13_6 (d : X → X → ℝ) := Nonempty X ∧ MetricLaws d

abbrev NonemptyMetricCarrier := @definition_13_6

theorem p819_l07 (x y : ℝ) : dist x y = |x - y| := Real.dist_eq x y

abbrev UsualRealDistance := p819_l07

theorem p819_l24 {n : ℕ} (x y : Rn n) : dist x y = ‖x - y‖ := dist_eq_norm x y

abbrev EuclideanDistanceIsNormOfDifference := @p819_l24

end Bruckner.ElementaryRealAnalysis.Chapter13
