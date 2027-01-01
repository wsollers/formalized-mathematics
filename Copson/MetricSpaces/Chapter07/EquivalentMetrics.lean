import Copson.MetricSpaces.Chapter07.Continuity
import Copson.MetricSpaces.Chapter02.Compression
import Copson.MetricSpaces.Chapter02.RealLines
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.Equiv

noncomputable section
open Set Metric
namespace Copson.MetricSpaces.Chapter07
open Chapter02

variable {X Y : Type*} {first second : X → X → ℝ}

def p097_l04 (first second : MetricSpace X) :=
  @IsHomeomorph X X first.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    second.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace id
abbrev IdentityHomeomorphism := @p097_l04

theorem p097_l07 (left right : TopologicalSpace X) :
    @IsHomeomorph X X left right id ↔ ∀ U, @IsOpen X left U ↔ @IsOpen X right U := by
  rw [@isHomeomorph_iff_exists_inverse X X left right id]
  constructor
  · rintro ⟨forward, inverse, undo, _, backward⟩
    have same : inverse = id := funext undo
    subst inverse
    exact fun U => ⟨(@continuous_def X X right left id).mp backward U,
      (@continuous_def X X left right id).mp forward U⟩
  · intro opens
    exact ⟨(@continuous_def X X left right id).mpr (fun U => (opens U).mpr),
      id, fun _ => rfl, fun _ => rfl,
      (@continuous_def X X right left id).mpr (fun U => (opens U).mp)⟩
abbrev IdentityHomeomorphismIffSameOpens := @p097_l07

abbrev p097_l12 (X : Type*) [MetricSpace X] : Set (Set X) := {U | IsOpen U}
abbrev OpenFamily := p097_l12

def p097_l14 (property : MetricSpace X → Prop) :=
  ∀ first second, p097_l04 first second → (property first ↔ property second)
abbrev TopologicalProperty := @p097_l14

theorem p097_l16 (property : TopologicalSpace X → Prop) (left right : TopologicalSpace X)
    (same : ∀ U, @IsOpen X left U ↔ @IsOpen X right U) :
    property left ↔ property right := by
  rw [show left = right from TopologicalSpace.ext_iff.mpr same]
abbrev AllTopologyDefinedPredicatesAgree := @p097_l16

theorem p097_l17_counterexample :
    Nonempty (ℝ ≃ₜ Ioo (-1 : ℝ) 1) ∧ CompleteSpace ℝ ∧ ¬ CompleteSpace (Ioo (-1 : ℝ) 1) := by
  refine ⟨⟨(orderIsoIooNegOneOne ℝ).toHomeomorph⟩, inferInstance, fun complete => ?_⟩
  have closed := (completeSpace_coe_iff_isComplete.mp complete).isClosed
  have same := closed.closure_eq
  rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)] at same
  have endpoint : (1 : ℝ) ∈ Ioo (-1 : ℝ) 1 := same ▸ (by norm_num : (1 : ℝ) ∈ Icc (-1) 1)
  exact lt_irrefl _ endpoint.2
abbrev CompletenessNotTopological := p097_l17_counterexample

-- `≃ᵤ` instead of a homeomorphism because of Errata Copson-028.
theorem p097_l17_corrected [MetricSpace X] [MetricSpace Y] (equivalence : X ≃ᵤ Y) :
    CompleteSpace X ↔ CompleteSpace Y := equivalence.completeSpace_iff
abbrev UniformEquivalencePreservesCompleteness := @p097_l17_corrected

def controlsAt (first second : X → X → ℝ) (a : X) :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, first a x < δ → second a x < ε

private lemma controlOfOpens (left : IsMetric first) (right : IsMetric second)
    (transfer : ∀ U, openFor second U → openFor first U) (a : X) :
    controlsAt first second a := by
  intro ε positive
  have opened : openFor second {x | second a x < ε} := by
    intro x inside
    change second a x < ε at inside
    refine ⟨ε - second a x, by linarith, fun y near => ?_⟩
    change second a y < ε
    rw [p026_l02 right y x] at near
    linarith [p026_l05 right a y x]
  obtain ⟨δ, valid, inside⟩ := transfer _ opened a (by
    change second a a < ε
    rwa [(right.1 a a).mpr rfl])
  exact ⟨δ, valid, fun x near => inside x (by rwa [p026_l02 left x a])⟩

private lemma opensOfControl (left : IsMetric first) (right : IsMetric second)
    (control : ∀ a, controlsAt first second a) (U : Set X) (opened : openFor second U) :
    openFor first U := by
  intro a member
  obtain ⟨ε, positive, inside⟩ := opened a member
  obtain ⟨δ, valid, bound⟩ := control a ε positive
  refine ⟨δ, valid, fun x near => inside x ?_⟩
  rw [p026_l02 right]
  exact bound x (by rwa [p026_l02 left])

theorem p097_l21 (left : IsMetric first) (right : IsMetric second) :
    EquivalentMetrics first second ↔
      (∀ a, controlsAt first second a) ∧ (∀ a, controlsAt second first a) :=
  ⟨fun same => ⟨controlOfOpens left right (fun U => (same U).mpr),
    controlOfOpens right left (fun U => (same U).mp)⟩, fun both U =>
    ⟨opensOfControl right left both.2 U, opensOfControl left right both.1 U⟩⟩
abbrev TwoLocalRadiusConditions := @p097_l21

theorem p097_l26_example : ∃ h : ℝ ≃ₜ Ioo (-1 : ℝ) 1,
    ¬ (UniformContinuous h ∧ UniformContinuous h.symm) := by
  obtain ⟨⟨h⟩, complete, incomplete⟩ := p097_l17_counterexample
  refine ⟨h, fun both => incomplete ?_⟩
  let equivalence : ℝ ≃ᵤ Ioo (-1 : ℝ) 1 := ⟨h.toEquiv, both.1, both.2⟩
  exact (p097_l17_corrected equivalence).mp complete
abbrev LocalRadiiNeedNotBeUniform := p097_l26_example

def uniformControl (first second : X → X → ℝ) :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y, first x y < δ → second x y < ε

def p097_l26 (first second : X → X → ℝ) :=
  uniformControl first second ∧ uniformControl second first
abbrev UniformlyEquivalent := @p097_l26

theorem p097_l26_b (left : IsMetric first) (right : IsMetric second)
    (both : p097_l26 first second) : EquivalentMetrics first second := by
  have localize {d e : X → X → ℝ} (control : uniformControl d e) (a : X) : controlsAt d e a := by
    intro ε positive
    obtain ⟨δ, valid, bound⟩ := control ε positive
    exact ⟨δ, valid, bound a⟩
  exact (p097_l21 left right).mpr ⟨localize both.1, localize both.2⟩
abbrev UniformEquivalencePreservesTopology := @p097_l26_b

theorem p097_l30 {α β : ℝ} (positive : 0 < α) (valid : 0 < β)
    (comparison : ∀ x y, α * first x y ≤ second x y ∧ second x y ≤ β * first x y) :
    p097_l26 first second := by
  constructor
  · intro ε small
    refine ⟨ε / β, by positivity, fun x y near => (comparison x y).2.trans_lt ?_⟩
    rw [mul_comm]
    exact (lt_div_iff₀ valid).mp near
  · intro ε small
    exact ⟨α * ε, by positivity, fun x y near =>
      (mul_lt_mul_iff_right₀ positive).mp ((comparison x y).1.trans_lt near)⟩
abbrev LinearComparisonImpliesUniformEquivalence := @p097_l30

abbrev p097_l35 := @Chapter02.p027_l02
abbrev CompressionMetricRecalled := @p097_l35

theorem p098_l02 (laws : IsMetric first) (x y : X) {ε : ℝ} (positive : 0 < ε) :
    (first x y < ε → Compressed first x y < ε) ∧
    (Compressed first x y < ε / (1 + ε) → first x y < ε) := by
  have nonnegative := p025_l25 laws x y
  unfold Compressed Chapter02.p026_l28
  refine ⟨(div_le_self nonnegative (by linarith : 1 ≤ 1 + first x y)).trans_lt, ?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  intro short
  nlinarith
abbrev TwoCompressionThresholds := @p098_l02

theorem p098_l03 (laws : IsMetric first) : p097_l26 first (Compressed first) :=
  ⟨fun ε positive => ⟨ε, positive, fun x y => (p098_l02 laws x y positive).1⟩,
    fun ε positive => ⟨ε / (1 + ε), by positivity, fun x y => (p098_l02 laws x y positive).2⟩⟩
abbrev CompressionUniformEquivalence := @p098_l03

theorem p098_l04_counterexample (laws : IsMetric first) (bounded : IsBoundedMetric first) :
    ∃ α > 0, ∃ β > 0, ∀ x y,
      α * first x y ≤ Compressed first x y ∧ Compressed first x y ≤ β * first x y := by
  obtain ⟨bound, positive, below⟩ := bounded
  refine ⟨(1 + bound)⁻¹, by positivity, 1, one_pos, fun x y => ?_⟩
  have nonnegative := p025_l25 laws x y
  rw [one_mul, inv_mul_eq_div]
  exact ⟨div_le_div_of_nonneg_left nonnegative (by positivity) (by linarith [below x y]),
    div_le_self nonnegative (by linarith)⟩
abbrev BoundedCompressionAdmitsLinearComparison := @p098_l04_counterexample

-- `unbounded` added because of Errata Copson-029.
theorem p098_l04_corrected (laws : IsMetric first) (unbounded : ¬ IsBoundedMetric first) :
    ¬ ∃ α > 0, ∀ x y, α * first x y ≤ Compressed first x y := by
  rintro ⟨α, positive, lower⟩
  apply unbounded
  refine ⟨1 / α, by positivity, fun x y => (le_div_iff₀ positive).mpr ?_⟩
  rw [mul_comm]
  exact (lower x y).trans (p027_l07 laws x y).2.le
abbrev UnboundedCompressionHasNoLinearLowerBound := @p098_l04_corrected

theorem p097_l30_b :
    ∃ d e : ℝ → ℝ → ℝ, IsMetric d ∧ IsMetric e ∧ UniformlyEquivalent d e ∧
      ¬ ∃ α > 0, ∀ x y, α * d x y ≤ e x y :=
  ⟨_, _, p028_l31, p027_l02 p028_l31, p098_l03 p028_l31,
    p098_l04_corrected p028_l31 p028_l32⟩
abbrev LinearBoundsAreNotNecessary := p097_l30_b

abbrev p098_l07 := @Chapter02.p027_l07_b
abbrev BoundedCompressionRecalled := @p098_l07

variable [MetricSpace X] [MetricSpace Y]

def p098_l13 (x y : X × Y) := max (dist x.1 y.1) (dist x.2 y.2)
abbrev MaximumMetric := @p098_l13

def p098_l14 (x y : X × Y) := dist x.1 y.1 + dist x.2 y.2
abbrev SumMetric := @p098_l14

def p098_l15 (x y : X × Y) := Real.sqrt (dist x.1 y.1 ^ 2 + dist x.2 y.2 ^ 2)
abbrev QuadraticMetric := @p098_l15

theorem p098_l16 (X Y : Type*) [MetricSpace X] [MetricSpace Y] :
    IsMetric (p098_l13 (X := X) (Y := Y)) ∧ IsMetric (p098_l14 (X := X) (Y := Y)) ∧
      IsMetric (p098_l15 (X := X) (Y := Y)) := by
  refine ⟨p025_l13, ?_, ?_⟩
  · convert pullbackMetric (WithLp.toLp 1 : X × Y → _) (fun _ _ same =>
      congrArg WithLp.ofLp same) using 1
    funext x y
    rw [WithLp.prod_dist_eq_add (by simp : 0 < (1 : ENNReal).toReal)]
    simp [p098_l14]
  · convert pullbackMetric (WithLp.toLp 2 : X × Y → _) (fun _ _ same =>
      congrArg WithLp.ofLp same) using 1
    funext x y
    rw [WithLp.prod_dist_eq_add (by norm_num : 0 < (2 : ENNReal).toReal)]
    simp only [p098_l15, ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow] <;> rfl
abbrev ThreeProductDistanceLaws := p098_l16

theorem p098_l16_b (x y : X × Y) :
    p098_l13 x y ≤ p098_l15 x y ∧ p098_l15 x y ≤ p098_l14 x y ∧
      p098_l14 x y ≤ 2 * p098_l13 x y := by
  unfold p098_l13 p098_l14 p098_l15
  generalize firstValue : dist x.1 y.1 = a
  generalize secondValue : dist x.2 y.2 = b
  have left : 0 ≤ a := firstValue ▸ dist_nonneg
  have right : 0 ≤ b := secondValue ▸ dist_nonneg
  refine ⟨max_le ((Real.sqrt_sq left).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg b))))
    ((Real.sqrt_sq right).symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg a)))),
    (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩), ?_⟩
  linarith [le_max_left a b, le_max_right a b]
abbrev ProductMetricComparison := @p098_l16_b

theorem p098_l16_c (X Y : Type*) [MetricSpace X] [MetricSpace Y] :
    p097_l26 (p098_l13 (X := X) (Y := Y)) p098_l15 ∧
    p097_l26 (p098_l13 (X := X) (Y := Y)) p098_l14 ∧
    p097_l26 (p098_l15 (X := X) (Y := Y)) p098_l14 := by
  refine ⟨?_, ?_, ?_⟩ <;> apply p097_l30 one_pos (by norm_num : (0 : ℝ) < 2) <;>
    intro x y <;> obtain ⟨lower, middle, upper⟩ := p098_l16_b x y <;> constructor <;> linarith
abbrev ThreeUniformlyEquivalentProductMetrics := p098_l16_c

end Copson.MetricSpaces.Chapter07
