import Copson.MetricSpaces.Chapter02.MetricLaws
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace Copson.MetricSpaces.Chapter02

variable {X : Type*} {distance : X → X → ℝ}

def p026_l28 (distance : X → X → ℝ) (x y : X) :=
  distance x y / (1 + distance x y)
abbrev Compressed (distance : X → X → ℝ) := p026_l28 distance

theorem p026_l32 (laws : IsMetric distance) (x y : X) :
    Compressed distance x y = 0 ↔ x = y := by
  have positive : 0 < 1 + distance x y := by linarith [p025_l25 laws x y]
  simp [Compressed, p026_l28, div_eq_zero_iff, positive.ne', laws.1]
abbrev CompressionSeparates := @p026_l32

private lemma compressionStrict {small large : ℝ} (smallNonneg : 0 ≤ small)
    (largeNonneg : 0 ≤ large) :
    small / (1 + small) < large / (1 + large) ↔ small < large := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro comparison <;> nlinarith

theorem p027_l02 (laws : IsMetric distance) : IsMetric (Compressed distance) := by
  refine ⟨p026_l32 laws, fun x y z => ?_⟩
  have first := p025_l25 laws x y
  have second := p025_l25 laws x z
  have direct := p025_l25 laws y z
  unfold Compressed p026_l28
  calc
    _ ≤ (distance x y + distance x z) / (1 + (distance x y + distance x z)) :=
      le_of_not_gt fun smaller =>
        (laws.2 x y z).not_gt ((compressionStrict (add_nonneg first second) direct).mp smaller)
    _ ≤ _ := by
      rw [add_div]
      apply add_le_add
      · apply div_le_div_of_nonneg_left first (by positivity)
        linarith
      · apply div_le_div_of_nonneg_left second (by positivity)
        linarith
abbrev CompressionIsMetric := @p027_l02

theorem p027_l04_counterexample :
    let length := dist (0 : ℝ) 0
    length / (1 + length) ≠ 1 / (1 + 1 / length) := by simp
abbrev ReciprocalCompressionAtZero := p027_l04_counterexample

-- `positive` added because of Errata Copson-009.
theorem p027_l04_corrected (length : ℝ) (positive : 0 < length) :
    length / (1 + length) = 1 / (1 + 1 / length) := by
  field_simp <;> ring
abbrev ReciprocalCompressionPositive := p027_l04_corrected

theorem p027_l07 (laws : IsMetric distance) (x y : X) :
    Compressed distance x y ∈ Set.Ico (0 : ℝ) 1 := by
  have nonneg := p025_l25 laws x y
  exact ⟨p025_l25 (p027_l02 laws) x y, (div_lt_one (by positivity : 0 < 1 + distance x y)).mpr
    (by linarith)⟩
abbrev CompressionRange := @p027_l07

theorem p027_l07_b (laws : IsMetric distance) : IsBoundedMetric (Compressed distance) :=
  ⟨1, one_pos, fun x y => (p027_l07 laws x y).2.le⟩
abbrev CompressionBounded := @p027_l07_b

theorem p026_l25 (laws : IsMetric distance) (unbounded : ¬ IsBoundedMetric distance) :
    ∃ family : ℝ → X → X → ℝ, Set.InjOn family (Set.Ioi 0) ∧
      ∀ factor > 0, IsMetric (family factor) ∧ IsBoundedMetric (family factor) ∧
        family factor ≠ distance := by
  refine ⟨fun factor x y => factor * Compressed distance x y, ?_, ?_⟩
  · obtain ⟨x, y, positive⟩ := (p026_l23 distance).mp unbounded 0
    have nonzero : Compressed distance x y ≠ 0 := by unfold Compressed p026_l28; positivity
    intro first _ second _ same
    exact mul_right_cancel₀ nonzero (congrFun (congrFun same x) y)
  · intro factor positive
    have bounded : IsBoundedMetric (fun x y => factor * Compressed distance x y) :=
      ⟨factor, positive, fun x y => mul_le_of_le_one_right positive.le (p027_l07 laws x y).2.le⟩
    refine ⟨⟨?_, ?_⟩, bounded, fun same => unbounded ((congrArg IsBoundedMetric same).mp bounded)⟩
    · intro x y
      simp only [mul_eq_zero, positive.ne', false_or, p026_l32 laws]
    · intro x y z
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left ((p027_l02 laws).2 x y z) positive.le
abbrev ManyBoundedRemetrizations := @p026_l25

def openFor (distance : X → X → ℝ) (region : Set X) : Prop :=
  ∀ center ∈ region, ∃ radius > 0, ∀ point, distance point center < radius → point ∈ region

lemma openFor_dist [MetricSpace X] (region : Set X) :
    openFor dist region ↔ IsOpen region := by
  rw [Metric.isOpen_iff]
  exact forall_congr' fun _ => forall_congr' fun _ =>
    exists_congr fun _ => and_congr_right fun _ =>
      ⟨fun interior {_} inside => interior _ inside, fun interior _ inside => interior inside⟩

def p027_l10 (first second : X → X → ℝ) := ∀ region, openFor first region ↔ openFor second region
abbrev EquivalentMetrics (first second : X → X → ℝ) := p027_l10 first second

theorem p027_l08 (laws : IsMetric distance) : EquivalentMetrics distance (Compressed distance) := by
  intro region
  constructor
  · intro interior center member
    obtain ⟨radius, positive, subset⟩ := interior center member
    exact ⟨radius / (1 + radius), by positivity, fun point small =>
      subset point ((compressionStrict (p025_l25 laws point center) positive.le).mp small)⟩
  · intro interior center member
    obtain ⟨radius, positive, subset⟩ := interior center member
    refine ⟨radius, positive, fun point small => subset point (lt_of_le_of_lt ?_ small)⟩
    have nonneg := p025_l25 laws point center
    exact div_le_self nonneg (by linarith : 1 ≤ 1 + distance point center)
abbrev CompressionPreservesOpenSets := @p027_l08

end Copson.MetricSpaces.Chapter02
