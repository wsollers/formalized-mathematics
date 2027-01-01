import Copson.MetricSpaces.Chapter04.SmoothFunctions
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

open Chapter02 Chapter04 in
theorem p131_l11_subspace :
    ∃ e : SlopeTrace ≃ {f : SmoothInterval (zero_le_one' ℝ) // initialValue f = 0},
      (∀ v t, (e v).val.val t = Position v t) ∧
        ∀ v w, smoothDistance (e v).val (e w).val = dist v w := by
  have derives (v : SlopeTrace) : EqOn (extendInterval zero_le_one fun t => Position v t)
      (Position v) unitSegment := fun t inside => by
    simp [extendInterval, projIcc_of_mem _ inside]
  have slopes (v : SlopeTrace) (t : ℝ) (inside : t ∈ unitSegment) :
      HasDerivWithinAt (extendInterval zero_le_one fun t => Position v t) (trace v t)
        unitSegment t :=
    ((p131_l16 v).2 t).hasDerivWithinAt.congr_of_mem (derives v) inside
  have recovered (v : SlopeTrace) : EqOn
      (derivWithin (extendInterval zero_le_one fun t => Position v t) unitSegment)
      (trace v) unitSegment := fun t inside =>
    (slopes v t inside).derivWithin (uniqueDiffOn_Icc zero_lt_one t inside)
  let curve (v : SlopeTrace) : SmoothInterval (zero_le_one' ℝ) :=
    ⟨fun t => Position v t, fun t inside => (slopes v t inside).differentiableWithinAt,
      (continuousTrace v).continuousOn.congr (recovered v)⟩
  have start (v : SlopeTrace) : initialValue (curve v) = 0 := (p131_l16 v).1
  have slope (v : SlopeTrace) : derivativeTrace zero_le_one (curve v) = v :=
    ContinuousMap.ext fun t => (recovered v t.property).trans (trace_at v t)
  refine ⟨⟨fun v => ⟨curve v, start v⟩, fun f => derivativeTrace zero_le_one f.val,
    slope, fun f => Subtype.ext (((p063_l27 zero_le_one).1 _ _).mp ?_)⟩, fun _ _ => rfl, ?_⟩
  · simp [smoothDistance, start, slope, f.property]
  · intro v w
    change smoothDistance (curve v) (curve w) = _
    simp [smoothDistance, start, slope]
abbrev AnchoredCurvesAreSmoothSubspace := p131_l11_subspace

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

def p131_l02 (scale : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  -scale*(1-t)*leftMoment g t - scale*t*rightMoment g t
abbrev GreenPosition := p131_l02

def p131_l22 (scale : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  scale*leftMoment g t - scale*rightMoment g t
abbrev GreenSlope := p131_l22

variable {g h : ℝ → ℝ} {scale M : ℝ}

private lemma moments (regular : Continuous g) (t : ℝ) :
    HasDerivAt (leftMoment g) (t*g t) t ∧
    HasDerivAt (rightMoment g) (-((1-t)*g t)) t :=
  ⟨integralRight (g := fun u => u * g u) (by fun_prop) 0 t,
    integralLeft (g := fun u => (1-u) * g u) (by fun_prop) 1 t⟩

theorem p131_l21 (regular : Continuous g) (scale t : ℝ) :
    HasDerivAt (GreenPosition scale g) (GreenSlope scale g t) t := by
  obtain ⟨left, right⟩ := moments regular t
  have derivative := ((((hasDerivAt_id' t).const_sub 1).const_mul (-scale)).mul left).sub
    (((hasDerivAt_id' t).const_mul scale).mul right)
  refine derivative.congr_deriv ?_
  unfold GreenSlope p131_l22
  ring
abbrev GreenPositionDerivative := @p131_l21

theorem p131_l05 (regular : Continuous g) (scale : ℝ) :
    GreenPosition scale g 0 = 0 ∧ GreenPosition scale g 1 = 0 ∧
      ∀ t, HasDerivAt (GreenSlope scale g) (scale*g t) t := by
  refine ⟨by simp [GreenPosition, p131_l02, leftMoment],
    by simp [GreenPosition, p131_l02, rightMoment], fun t => ?_⟩
  obtain ⟨left, right⟩ := moments regular t
  refine ((left.const_mul scale).sub (right.const_mul scale)).congr_deriv ?_
  ring
abbrev GreenBoundaryAndAcceleration := @p131_l05

theorem p132_l04 (left : Continuous g) (right : Continuous h) (scale t : ℝ) :
    GreenSlope scale g t - GreenSlope scale h t = GreenSlope scale (fun u => g u-h u) t := by
  have leftWeight {f : ℝ → ℝ} (hf : Continuous f) : Continuous (fun u => u * f u) := by fun_prop
  have rightWeight {f : ℝ → ℝ} (hf : Continuous f) : Continuous (fun u => (1-u) * f u) := by fun_prop
  simp only [GreenSlope, p131_l22, leftMoment, rightMoment, mul_sub]
  rw [intervalIntegral.integral_sub ((leftWeight left).intervalIntegrable 0 t)
        ((leftWeight right).intervalIntegrable 0 t),
      intervalIntegral.integral_sub ((rightWeight left).intervalIntegrable t 1)
        ((rightWeight right).intervalIntegrable t 1)]
  ring
abbrev GreenSlopeDifference := @p132_l04

theorem p131_l24 (scale : ℝ) (nonneg : 0 ≤ M) (bound : ∀ u ∈ unitSegment, |g u| ≤ M)
    {t : ℝ} (inside : t ∈ unitSegment) :
    |GreenSlope scale g t| ≤ |scale| * M/2*(1-2*t+2*t^2) ∧
      |scale| * M/2*(1-2*t+2*t^2) ≤ |scale| * M/2 := by
  have left : ‖leftMoment g t‖ ≤ ∫ u in (0 : ℝ)..t, M*u := by
    unfold leftMoment
    refine intervalIntegral.norm_integral_le_of_norm_le inside.1 ?_
      ((show Continuous (fun u : ℝ => M*u) by fun_prop).intervalIntegrable _ _)
    refine Eventually.of_forall fun u hu => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hu.1, mul_comm]
    exact mul_le_mul_of_nonneg_right (bound _ ⟨hu.1.le, hu.2.trans inside.2⟩) hu.1.le
  have right : ‖rightMoment g t‖ ≤ ∫ u in t..1, M*(1-u) := by
    unfold rightMoment
    refine intervalIntegral.norm_integral_le_of_norm_le inside.2 ?_
      ((show Continuous (fun u : ℝ => M*(1-u)) by fun_prop).intervalIntegrable _ _)
    refine Eventually.of_forall fun u hu => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu.2), mul_comm]
    exact mul_le_mul_of_nonneg_right (bound _ ⟨inside.1.trans hu.1.le, hu.2⟩) (sub_nonneg.mpr hu.2)
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_id] at left
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun u => u)
      (continuous_const.intervalIntegrable t 1) (continuous_id.intervalIntegrable t 1),
    intervalIntegral.integral_const, smul_eq_mul,
    integral_id] at right
  constructor
  · unfold GreenSlope p131_l22
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left left (abs_nonneg scale),
      mul_le_mul_of_nonneg_left right (abs_nonneg scale)]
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
  have trace_eq (t : ℝ) (ht : t ∈ unitSegment) : trace w t = v t := by
    simp [trace, w, projIcc_of_mem zero_le_one ht]
  refine ⟨w, fun t ht => ?_, fun z same => ?_⟩
  · have integral := primitiveDifference (x := x) (continuousTrace w).continuousOn
      (fun u hu => by rw [trace_eq u hu]; exact velocity u hu) ht
    simpa [Position, p131_l15, zero] using integral
  · apply ContinuousMap.ext
    intro t
    rw [← trace_at z t, ← trace_at w t, trace_eq t t.property]
    exact UniqueDiffWithinAt.eq_deriv unitSegment (uniqueDiffOn_Icc zero_lt_one _ t.property)
      (((p131_l16 z).2 t).hasDerivWithinAt.congr_of_mem (fun _ hu => (same hu).symm) t.property)
      (velocity _ t.property)
abbrev UniqueSlopeRepresentation := @p131_l07_b

theorem p130_l24 (regular : Continuous g) {x v : ℝ → ℝ}
    (velocity : ∀ t ∈ unitSegment, HasDerivWithinAt x (v t) unitSegment t)
    (acceleration : ∀ t ∈ unitSegment, HasDerivWithinAt v (scale*g t) unitSegment t)
    {t} (inside : t ∈ unitSegment) :
    v t = v 0 + scale*(∫ u in (0 : ℝ)..t, g u) ∧
    x t = v 0 * t + x 0 + scale*(∫ u in (0 : ℝ)..t, (t-u)*g u) := by
  have first := primitiveDifference (v := fun u => scale * g u) (by fun_prop) acceleration inside
  rw [intervalIntegral.integral_const_mul] at first
  have second := primitiveDifference
    (show ContinuousOn (fun u => scale*((t-u)*g u)) unitSegment by fun_prop)
    (x := fun u => x u + (t-u)*v u) (by
      intro u hu
      refine ((velocity u hu).add
        (((hasDerivAt_id' u).hasDerivWithinAt.const_sub t).mul (acceleration u hu))).congr_deriv ?_
      ring) inside
  rw [intervalIntegral.integral_const_mul] at second
  exact ⟨by linarith, by linarith⟩
abbrev TwoSuccessiveIntegrations := @p130_l24

theorem p130_l27 (regular : Continuous g) {x v : ℝ → ℝ}
    (velocity : ∀ t ∈ unitSegment, HasDerivWithinAt x (v t) unitSegment t)
    (acceleration : ∀ t ∈ unitSegment, HasDerivWithinAt v (scale*g t) unitSegment t)
    (left : x 0 = 0) (right : x 1 = 0) :
    v 0 + scale * rightMoment g 0 = 0 ∧ EqOn v (GreenSlope scale g) unitSegment := by
  have initial : v 0 + scale * rightMoment g 0 = 0 := by
    simpa [rightMoment, left, right, eq_comm] using
      (p130_l24 regular velocity acceleration (show (1 : ℝ) ∈ unitSegment by simp [unitSegment])).2
  refine ⟨initial, fun t ht => ?_⟩
  have constant := primitiveDifference (v := fun _ => 0) (x := fun u => v u-GreenSlope scale g u)
    continuousOn_const (fun u hu =>
      ((acceleration u hu).sub ((p131_l05 regular scale).2.2 u).hasDerivWithinAt).congr_deriv
        (sub_self _)) ht
  have start : GreenSlope scale g 0 = v 0 := by
    simp [GreenSlope, p131_l22, leftMoment]; linarith
  rw [intervalIntegral.integral_zero, start, sub_self, sub_zero] at constant
  exact sub_eq_zero.mp constant.symm
abbrev BoundaryDeterminesInitialSlope := @p130_l27

theorem p131_l02_formula (regular : Continuous g) {x v : ℝ → ℝ}
    (velocity : ∀ t ∈ unitSegment, HasDerivWithinAt x (v t) unitSegment t)
    (acceleration : ∀ t ∈ unitSegment, HasDerivWithinAt v (scale*g t) unitSegment t)
    (left : x 0 = 0) (right : x 1 = 0) :
    EqOn x (GreenPosition scale g) unitSegment := by
  have slopes := (p130_l27 regular velocity acceleration left right).2
  intro t ht
  have constant := primitiveDifference (v := fun _ => 0)
    (x := fun u => x u - GreenPosition scale g u)
    continuousOn_const (fun u hu =>
      ((velocity u hu).sub (p131_l21 regular scale u).hasDerivWithinAt).congr_deriv
        (sub_eq_zero.mpr (slopes hu))) ht
  rw [intervalIntegral.integral_zero, left, (p131_l05 regular scale).1, sub_self, sub_zero] at constant
  exact sub_eq_zero.mp constant.symm
abbrev GreenRepresentationOfPosition := @p131_l02_formula

end Copson.MetricSpaces.Chapter08
