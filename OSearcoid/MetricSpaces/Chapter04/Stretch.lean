import OSearcoid.MetricSpaces.Chapter04.Products

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter04

open Set Metric Chapter01 Chapter02 Chapter03
open scoped ENNReal

theorem p082_l08 :
    let scaled := fun (c : Ioi (0 : ℝ)) (x y : Fin 1 → ℝ) => c.val * dist x y
    Function.Injective scaled ∧
      ∀ c, ∃ metric : IsMetric (scaled c),
        definition_4_5_2_metric (X := fun _ : Fin 1 => ℝ) metric.toSpace ∧
        (definition_1_6_2 (scaled c) ↔ c.val = 1) := by
  intro scaled
  have usual := (example_1_6_3 (fun _ : Fin 1 => ℝ)).2.2
  have unit : dist (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 1) = 1 := by
    rw [p034_l07 usual]; norm_num [Real.dist_eq]
  constructor
  · intro a b equal
    have value := congrFun (congrFun equal (fun _ => 0)) (fun _ => 1)
    exact Subtype.ext (by simpa [scaled, unit] using value)
  intro c
  refine ⟨scaleMetric (metricDist _) c.property, ?_, ?_⟩
  · exact Eq.trans (scalePreservesTopology (X := Fin 1 → ℝ) c.property)
      (Set.ext fun W => (boxTopology W).symm)
  constructor
  · intro conserving
    have value := p034_l07 conserving (fun _ => 0) (fun _ => 1)
    simpa [scaled, unit, Real.dist_eq] using value
  intro one
  simpa [scaled, one] using usual
abbrev PositiveScalesGiveDistinctOneFactorProductMetrics := p082_l08

def stretch (x : ℝ) := if x < 0 then x else 2 * x
def stretched (a b : ℝ) := |stretch a - stretch b|

theorem example_4_5_4_formula {a b : ℝ} (order : a ≤ b) :
    stretched b a = stretched a b ∧
    stretched a b = if 0 ≤ a then 2*b - 2*a else if 0 ≤ b then 2*b - a else b - a := by
  refine ⟨abs_sub_comm _ _, ?_⟩
  simp only [stretched, stretch, abs_eq_max_neg]
  split_ifs <;> grind
abbrev ThreeCasesOfPositiveRayStretch := @example_4_5_4_formula

theorem p298_l34 : Function.Injective stretch := by
  intro x y equal
  unfold stretch at equal
  split_ifs at equal <;> linarith
abbrev PositiveRayStretchInjective := p298_l34

theorem exercise_4_12_metric : IsMetric stretched := pullMetric example_1_1_3.1 stretch p298_l34
abbrev PositiveRayStretchIsMetric := exercise_4_12_metric

private theorem bounds (a b : ℝ) : dist a b ≤ stretched a b ∧ stretched a b ≤ 2 * dist a b := by
  rw [Real.dist_eq]
  unfold stretched stretch
  split_ifs
  · exact ⟨le_rfl, by linarith [abs_nonneg (a-b)]⟩
  · rw [abs_of_nonpos (by linarith : a-b ≤ 0), abs_of_nonpos (by linarith : a-2*b ≤ 0)]
    constructor <;> linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ a-b), abs_of_nonneg (by linarith : 0 ≤ 2*a-b)]
    constructor <;> linarith
  · rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact ⟨by linarith [abs_nonneg (a-b)], le_rfl⟩

theorem exercise_4_12_topology :
    TopologicallyEquivalent exercise_4_12_metric.toSpace (inferInstance : MetricSpace ℝ) := by
  apply Subset.antisymm
  · apply opensTransfer
    intro r positive
    refine ⟨r / 2, half_pos positive, fun a b near => ?_⟩
    change dist a b < r/2 at near
    exact (bounds a b).2.trans_lt (by linarith)
  apply opensTransfer
  exact fun r positive => ⟨r, positive, fun a b near => (bounds a b).1.trans_lt near⟩
abbrev StretchPreservesRealTopology := exercise_4_12_topology

def stretchedGap (x : ℝ) (S : Set ℝ) :=
  letI := exercise_4_12_metric.toSpace
  PointDistance x S

theorem p298_l36 (x : ℝ) (S : Set ℝ) :
    PointDistance x S ≤ stretchedGap x S ∧ stretchedGap x S ≤ 2 * PointDistance x S := by
  have formula : stretchedGap x S = ⨅ y ∈ S, ENNReal.ofReal (stretched x y) := by
    letI := exercise_4_12_metric.toSpace
    change infEDist x S = _
    simp only [infEDist, edist_dist] <;> rfl
  rw [formula]
  constructor
  · refine le_iInf₂ fun y inside => (infEDist_le_edist_of_mem inside).trans ?_
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (bounds x y).1
  change _ ≤ 2 * ⨅ y ∈ S, edist x y
  simp only [ENNReal.mul_iInf_of_ne (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)]
  refine iInf_mono fun y => iInf_mono fun _ => ?_
  rw [edist_dist]
  refine (ENNReal.ofReal_le_ofReal (bounds x y).2).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num
abbrev StretchBoundsAllPointSetDistances := p298_l36

theorem p298_l37 (x : ℝ) (S : Set ℝ) : stretchedGap x S = 0 ↔ PointDistance x S = 0 := by
  obtain ⟨lower, upper⟩ := p298_l36 x S
  exact ⟨fun zero => nonpos_iff_eq_zero.mp (lower.trans_eq zero), fun zero =>
    nonpos_iff_eq_zero.mp (upper.trans_eq (by rw [zero, mul_zero]))⟩
abbrev StretchPreservesZeroSetDistance := p298_l37

theorem p298_l38 (S : Set ℝ) :
    (letI := exercise_4_12_metric.toSpace; Boundary S) = Boundary S := by
  ext x
  have stretchedCriterion :
      (letI := exercise_4_12_metric.toSpace; x ∈ Boundary S) ↔
        stretchedGap x S = 0 ∧ stretchedGap x Sᶜ = 0 := by
    letI := exercise_4_12_metric.toSpace
    exact definition_3_1_1 x S
  exact stretchedCriterion.trans (((p298_l37 x S).and (p298_l37 x Sᶜ)).trans
    (definition_3_1_1 x S).symm)
abbrev StretchPreservesAllBoundaries := p298_l38

def stretchedOne (a b : Fin 1 → ℝ) := stretched (a 0) (b 0)

theorem example_4_5_4 :
    (∃ metric : IsMetric stretchedOne, definition_4_5_2_metric (X := fun _ : Fin 1 => ℝ)
      metric.toSpace) ∧ ¬ definition_1_6_2 stretchedOne := by
  have projectionInjective : Function.Injective (fun x : Fin 1 → ℝ => x 0) := by
    intro x y equal; funext i; rw [Subsingleton.elim i 0]; exact equal
  have metric : IsMetric stretchedOne := pullMetric exercise_4_12_metric _ projectionInjective
  have formula (x y : Fin 1 → ℝ) : dist x y = dist (x 0) (y 0) :=
    p034_l07 (example_1_6_3 (fun _ : Fin 1 => ℝ)).2.2 x y
  refine ⟨⟨metric, ?_⟩, fun conserving => ?_⟩
  · have same : MetricTopology metric.toSpace =
        MetricTopology (inferInstance : MetricSpace (Fin 1 → ℝ)) := by
      apply Subset.antisymm
      · apply opensTransfer
        intro r positive
        refine ⟨r/2, half_pos positive, fun x y near => ?_⟩
        change dist x y < r/2 at near
        rw [formula] at near
        exact (bounds (x 0) (y 0)).2.trans_lt (by linarith)
      apply opensTransfer
      exact fun r positive => ⟨r, positive, fun x y near =>
        (formula x y).le.trans_lt ((bounds (x 0) (y 0)).1.trans_lt near)⟩
    exact same.trans (Set.ext fun W => (boxTopology W).symm)
  have rigidity := p034_l07 conserving (fun _ => 0) (fun _ => 1)
  norm_num [stretchedOne, stretched, stretch, Real.dist_eq] at rigidity
abbrev OneFactorProductMetricNeedNotConserve := example_4_5_4

end OSearcoid.MetricSpaces.Chapter04
