import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.TangentCone.Real

noncomputable section
open Set Filter MeasureTheory
open scoped Interval
namespace Copson.MetricSpaces.Chapter08

abbrev unitSegment := Icc (0 : ℝ) 1
abbrev p131_l07 := C(unitSegment, ℝ)
abbrev SlopeTrace := p131_l07

def trace (v : SlopeTrace) (t : ℝ) := v (projIcc 0 1 zero_le_one t)

lemma continuousTrace (v : SlopeTrace) : Continuous (trace v) :=
  v.continuous.comp continuous_projIcc

@[simp] lemma trace_at (v : SlopeTrace) (t : unitSegment) : trace v t = v t := by
  simp [trace, projIcc_of_mem _ t.property]

def p131_l15 (v : SlopeTrace) (t : ℝ) := ∫ u in (0 : ℝ)..t, trace v u
abbrev Position := p131_l15

lemma integralRight {g : ℝ → ℝ} (regular : Continuous g) (a t : ℝ) :
    HasDerivAt (fun s => ∫ u in a..s, g u) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right (regular.intervalIntegrable _ _)
    regular.stronglyMeasurable.stronglyMeasurableAtFilter regular.continuousAt

lemma integralLeft {g : ℝ → ℝ} (regular : Continuous g) (b t : ℝ) :
    HasDerivAt (fun s => ∫ u in s..b, g u) (-g t) t :=
  intervalIntegral.integral_hasDerivAt_left (regular.intervalIntegrable _ _)
    regular.stronglyMeasurable.stronglyMeasurableAtFilter regular.continuousAt

theorem p131_l16 (v : SlopeTrace) :
    Position v 0 = 0 ∧ ∀ t, HasDerivAt (Position v) (trace v t) t :=
  ⟨by simp [Position, p131_l15], integralRight (continuousTrace v) 0⟩
abbrev RecoverCurveFromSlope := p131_l16

theorem p131_l10 (v w : SlopeTrace) :
    dist v w = ⨆ t : unitSegment, |trace v t-trace w t| := by
  simp only [ContinuousMap.dist_eq_iSup, Real.dist_eq, trace_at]
abbrev DerivativeTraceDistance := p131_l10

theorem p131_l11 : CompleteSpace SlopeTrace := inferInstance
abbrev CompleteDerivativeTraces := p131_l11

theorem p131_l11_counterexample :
    ∃ v : SlopeTrace, (∀ t ∈ unitSegment, |Position v t| ≤ 1/2) ∧
      1/2 < dist v 0 := by
  let v : SlopeTrace := ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨v, fun t ht => ?_, ?_⟩
  · have primitive : Position v t = ∫ u in (0 : ℝ)..t, u := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le ht.1] at hu
      have time : u ∈ unitSegment := ⟨hu.1, hu.2.trans ht.2⟩
      simp [trace, v, projIcc_of_mem zero_le_one time]
    rw [primitive, integral_id, abs_le]
    constructor
    <;> nlinarith [ht.1, ht.2, mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  · have comparison := ContinuousMap.dist_apply_le_dist (f := v) (g := 0)
      (⟨1, zero_le_one, le_rfl⟩ : unitSegment)
    exact lt_of_lt_of_le (by norm_num [v, Real.dist_eq]) comparison
abbrev PositionInclusionNotIsometric := p131_l11_counterexample

theorem p132_l07 (v w : SlopeTrace) {t : ℝ} (inside : t ∈ unitSegment) :
    |Position v t-Position w t| ≤ dist v w * t ∧ dist v w * t ≤ dist v w := by
  have estimate : ‖∫ u in (0 : ℝ)..t, trace v u-trace w u‖ ≤ dist v w * |t-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u _
    rw [← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist (projIcc 0 1 zero_le_one u)
  rw [intervalIntegral.integral_sub ((continuousTrace v).intervalIntegrable _ _)
    ((continuousTrace w).intervalIntegrable _ _), Real.norm_eq_abs, sub_zero,
    abs_of_nonneg inside.1] at estimate
  exact ⟨estimate, mul_le_of_le_one_right dist_nonneg inside.2⟩
abbrev PositionControlledBySlopeDistance := @p132_l07

theorem p131_l13 {v : ℕ → SlopeTrace} (cauchy : CauchySeq v) :
    ∃ w : SlopeTrace, Tendsto v atTop (nhds w) ∧
      TendstoUniformlyOn (fun n => Position (v n)) (Position w) atTop unitSegment := by
  obtain ⟨w, limit⟩ := cauchySeq_tendsto_of_complete cauchy
  refine ⟨w, limit, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε positive
  filter_upwards [Metric.tendsto_nhds.mp limit ε positive] with n near t ht
  rw [dist_comm, Real.dist_eq]
  exact ((p132_l07 (v n) w ht).1.trans (p132_l07 (v n) w ht).2).trans_lt near
abbrev UniformLimitOfPrimitives := @p131_l13

def leftMoment (g : ℝ → ℝ) (t : ℝ) := ∫ u in (0 : ℝ)..t, u * g u
def rightMoment (g : ℝ → ℝ) (t : ℝ) := ∫ u in t..1, (1-u) * g u

def p131_l02 (λ₀ : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  -λ₀*(1-t)*leftMoment g t - λ₀*t*rightMoment g t
abbrev GreenPosition := p131_l02

def p131_l22 (λ₀ : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  λ₀*leftMoment g t - λ₀*rightMoment g t
abbrev GreenSlope := p131_l22

variable {g h : ℝ → ℝ} {λ₀ M : ℝ}

private lemma moments (regular : Continuous g) (t : ℝ) :
    HasDerivAt (leftMoment g) (t*g t) t ∧
    HasDerivAt (rightMoment g) (-((1-t)*g t)) t :=
  ⟨integralRight (continuous_id.mul regular) 0 t,
    integralLeft ((continuous_const.sub continuous_id).mul regular) 1 t⟩

theorem p131_l21 (regular : Continuous g) (λ₀ t : ℝ) :
    HasDerivAt (GreenPosition λ₀ g) (GreenSlope λ₀ g t) t := by
  obtain ⟨left, right⟩ := moments regular t
  convert ((((hasDerivAt_id' t).const_sub 1).const_mul (-λ₀)).mul left).sub
    (((hasDerivAt_id' t).const_mul λ₀).mul right) using 1
  unfold GreenSlope p131_l22
  ring
abbrev GreenPositionDerivative := @p131_l21

theorem p131_l05 (regular : Continuous g) (λ₀ : ℝ) :
    GreenPosition λ₀ g 0 = 0 ∧ GreenPosition λ₀ g 1 = 0 ∧
      ∀ t, HasDerivAt (GreenSlope λ₀ g) (λ₀*g t) t := by
  refine ⟨by simp [GreenPosition, p131_l02, leftMoment],
    by simp [GreenPosition, p131_l02, rightMoment], fun t => ?_⟩
  obtain ⟨left, right⟩ := moments regular t
  convert (left.const_mul λ₀).sub (right.const_mul λ₀) using 1
  ring
abbrev GreenBoundaryAndAcceleration := @p131_l05

theorem p132_l04 (left : Continuous g) (right : Continuous h) (λ₀ t : ℝ) :
    GreenSlope λ₀ g t - GreenSlope λ₀ h t = GreenSlope λ₀ (fun u => g u-h u) t := by
  simp only [GreenSlope, p131_l22, leftMoment, rightMoment, mul_sub]
  rw [intervalIntegral.integral_sub ((continuous_id.mul left).intervalIntegrable _ _)
        ((continuous_id.mul right).intervalIntegrable _ _),
      intervalIntegral.integral_sub (((continuous_const.sub continuous_id).mul left).intervalIntegrable _ _)
        (((continuous_const.sub continuous_id).mul right).intervalIntegrable _ _)]
  ring
abbrev GreenSlopeDifference := @p132_l04

theorem p131_l24 (λ₀ : ℝ) (nonneg : 0 ≤ M) (bound : ∀ u ∈ unitSegment, |g u| ≤ M)
    {t : ℝ} (inside : t ∈ unitSegment) :
    |GreenSlope λ₀ g t| ≤ |λ₀|*M/2*(1-2*t+2*t^2) ∧
      |λ₀|*M/2*(1-2*t+2*t^2) ≤ |λ₀|*M/2 := by
  have left : ‖leftMoment g t‖ ≤ ∫ u in (0 : ℝ)..t, M*u := by
    apply intervalIntegral.norm_integral_le_of_norm_le inside.1 _ (by
      exact (continuous_const.mul continuous_id).intervalIntegrable _ _)
    refine Eventually.of_forall fun u hu => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hu.1, mul_comm]
    exact mul_le_mul_of_nonneg_right (bound _ ⟨hu.1.le, hu.2.trans inside.2⟩) hu.1.le
  have right : ‖rightMoment g t‖ ≤ ∫ u in t..1, M*(1-u) := by
    apply intervalIntegral.norm_integral_le_of_norm_le inside.2 _ (by
      exact (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)
    refine Eventually.of_forall fun u hu => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu.2), mul_comm]
    exact mul_le_mul_of_nonneg_right (bound _ ⟨inside.1.trans hu.1.le, hu.2⟩) (sub_nonneg.mpr hu.2)
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_id] at left
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul,
    integral_id] at right
  constructor
  · apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left left (abs_nonneg λ₀),
      mul_le_mul_of_nonneg_left right (abs_nonneg λ₀)]
  · exact mul_le_of_le_one_right (by positivity)
      (by nlinarith [mul_nonneg inside.1 (sub_nonneg.mpr inside.2)])
abbrev GreenSlopeSharpBound := @p131_l24

lemma primitiveDifference {x v : ℝ → ℝ} (regular : ContinuousOn v unitSegment)
    (velocity : ∀ t ∈ unitSegment, HasDerivWithinAt x (v t) unitSegment t)
    {t} (inside : t ∈ unitSegment) : (∫ u in (0 : ℝ)..t, v u) = x t - x 0 := by
  have sub : Icc 0 t ⊆ unitSegment := Icc_subset_Icc_right inside.2
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le inside.1
    ((HasDerivWithinAt.continuousOn velocity).mono sub)
  · intro u hu
    exact (velocity u (sub (Ioo_subset_Icc_self hu))).hasDerivAt
      (Icc_mem_nhds hu.1 (hu.2.trans_le inside.2))
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le inside.1]
    exact regular.mono sub

theorem p131_l07_b {x v : ℝ → ℝ} (zero : x 0 = 0) (regular : ContinuousOn v unitSegment)
    (velocity : ∀ t ∈ unitSegment, HasDerivWithinAt x (v t) unitSegment t) :
    ∃! w : SlopeTrace, EqOn (Position w) x unitSegment := by
  let w : SlopeTrace := ⟨unitSegment.restrict v, continuousOn_iff_continuous_restrict.mp regular⟩
  have matches (t : ℝ) (ht : t ∈ unitSegment) : trace w t = v t := by
    simp [trace, w, projIcc_of_mem zero_le_one ht]
  refine ⟨w, fun t ht => ?_, fun z same => ?_⟩
  · have integral := primitiveDifference (x := x) (continuousTrace w).continuousOn
      (fun u hu => by rw [matches u hu]; exact velocity u hu) ht
    simpa [Position, p131_l15, zero] using integral
  · ext t
    rw [← trace_at z t, ← trace_at w t, matches t t.property]
    exact UniqueDiffWithinAt.eq_deriv unitSegment (uniqueDiffOn_Icc zero_lt_one _ t.property)
      (((p131_l16 z).2 t).hasDerivWithinAt.congr_of_mem (fun _ hu => (same hu).symm) t.property)
      (velocity _ t.property)
abbrev UniqueSlopeRepresentation := @p131_l07_b

theorem p130_l24 (regular : Continuous g) {x v : ℝ → ℝ}
    (velocity : ∀ t ∈ unitSegment, HasDerivWithinAt x (v t) unitSegment t)
    (acceleration : ∀ t ∈ unitSegment, HasDerivWithinAt v (λ₀*g t) unitSegment t)
    {t} (inside : t ∈ unitSegment) :
    v t = v 0 + λ₀*(∫ u in (0 : ℝ)..t, g u) ∧
    x t = v 0 * t + x 0 + λ₀*(∫ u in (0 : ℝ)..t, (t-u)*g u) := by
  have first := primitiveDifference (continuous_const.mul regular).continuousOn acceleration inside
  rw [intervalIntegral.integral_const_mul] at first
  have second := primitiveDifference
    (show ContinuousOn (fun u => λ₀*((t-u)*g u)) unitSegment by fun_prop)
    (x := fun u => x u + (t-u)*v u) (by
      intro u hu
      convert (velocity u hu).add
        (((hasDerivWithinAt_id _ _).const_sub t).mul (acceleration u hu)) using 1
      ring) inside
  rw [intervalIntegral.integral_const_mul] at second
  exact ⟨by linarith, by linarith⟩
abbrev TwoSuccessiveIntegrations := @p130_l24

theorem p130_l27 (regular : Continuous g) {x v : ℝ → ℝ}
    (velocity : ∀ t ∈ unitSegment, HasDerivWithinAt x (v t) unitSegment t)
    (acceleration : ∀ t ∈ unitSegment, HasDerivWithinAt v (λ₀*g t) unitSegment t)
    (left : x 0 = 0) (right : x 1 = 0) :
    v 0 + λ₀ * rightMoment g 0 = 0 ∧ EqOn v (GreenSlope λ₀ g) unitSegment := by
  have initial : v 0 + λ₀ * rightMoment g 0 = 0 := by
    simpa [rightMoment, left, right, eq_comm] using
      (p130_l24 regular velocity acceleration (show (1 : ℝ) ∈ unitSegment by simp [unitSegment])).2
  refine ⟨initial, fun t ht => ?_⟩
  have constant := primitiveDifference (v := fun _ => 0) (x := fun u => v u-GreenSlope λ₀ g u)
    continuousOn_const (fun u hu => by simpa using (acceleration u hu).sub
      ((p131_l05 regular λ₀).2.2 u).hasDerivWithinAt) ht
  have start : GreenSlope λ₀ g 0 = v 0 := by
    simp [GreenSlope, p131_l22, leftMoment]; linarith
  simpa [start, eq_comm, sub_eq_zero] using constant
abbrev BoundaryDeterminesInitialSlope := @p130_l27

theorem p131_l02_formula (regular : Continuous g) {x v : ℝ → ℝ}
    (velocity : ∀ t ∈ unitSegment, HasDerivWithinAt x (v t) unitSegment t)
    (acceleration : ∀ t ∈ unitSegment, HasDerivWithinAt v (λ₀*g t) unitSegment t)
    (left : x 0 = 0) (right : x 1 = 0) :
    EqOn x (GreenPosition λ₀ g) unitSegment := by
  have slopes := (p130_l27 regular velocity acceleration left right).2
  intro t ht
  have constant := primitiveDifference (v := fun _ => 0)
    (x := fun u => x u - GreenPosition λ₀ g u)
    continuousOn_const (fun u hu => by
      simpa [slopes hu] using (velocity u hu).sub (p131_l21 regular λ₀ u).hasDerivWithinAt) ht
  simpa [left, (p131_l05 regular λ₀).1, eq_comm, sub_eq_zero] using constant
abbrev GreenRepresentationOfPosition := @p131_l02_formula

end Copson.MetricSpaces.Chapter08
