import Vasudeva.MetricSpaces.Chapter01.Cauchy
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter01
open Filter Set Topology MeasureTheory

abbrev UnitCurve := C(UnitSegment, ℝ)
abbrev Jet := WithLp 1 (UnitCurve × UnitCurve)

def extendCurve (f : UnitCurve) (s : ℝ) := f (projIcc 0 1 zero_le_one s)

lemma continuousExtension (f : UnitCurve) : Continuous (extendCurve f) :=
  f.continuous.comp continuous_projIcc

def primitiveAt (t : UnitSegment) (f : UnitCurve) := ∫ s in (0 : ℝ)..(t : ℝ), extendCurve f s

theorem p069_l19 (t : UnitSegment) : Continuous (primitiveAt t) := by
  suffices LipschitzWith 1 (primitiveAt t) from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [dist_eq_norm, primitiveAt, primitiveAt, ← intervalIntegral.integral_sub
    ((continuousExtension f).intervalIntegrable _ _) ((continuousExtension g).intervalIntegrable _ _)]
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := (t : ℝ)) (f := fun s => extendCurve f s - extendCurve g s)
    (C := dist f g) (fun s _ => by
      rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist _)
  rw [sub_zero, abs_of_nonneg t.property.1] at bound
  simpa using bound.trans (mul_le_of_le_one_right dist_nonneg t.property.2)
abbrev PrimitiveEvaluationContinuous := p069_l19

def compatible : Set Jet := {pair | ∀ t : UnitSegment,
  pair.fst t - pair.fst ⟨0, by norm_num⟩ = primitiveAt t pair.snd}

theorem p069_l13 (pair : Jet) :
    pair ∈ compatible ↔ ∀ t ∈ UnitSegment,
      HasDerivWithinAt (extendCurve pair.fst) (extendCurve pair.snd t) UnitSegment t := by
  constructor
  · intro identity t inside
    have regular := continuousExtension pair.snd
    have derivative := intervalIntegral.integral_hasDerivAt_right
      (regular.intervalIntegrable 0 t) (regular.stronglyMeasurableAtFilter _ _) regular.continuousAt
    apply (derivative.add_const (pair.fst ⟨0, by norm_num⟩)).hasDerivWithinAt.congr_of_mem _ inside
    intro s member
    rw [extendCurve, projIcc_of_mem member]
    exact sub_eq_iff_eq_add.mp (identity ⟨s, member⟩)
  · intro derivative t
    have result := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1
      (continuousExtension pair.fst).continuousOn
      (f' := extendCurve pair.snd) (fun s inOpen =>
        (derivative s ⟨inOpen.1.le, inOpen.2.le.trans t.property.2⟩).hasDerivAt
          (Icc_mem_nhds inOpen.1 (inOpen.2.trans_le t.property.2)))
      ((continuousExtension pair.snd).intervalIntegrable _ _)
    simpa only [primitiveAt, extendCurve, projIcc_of_mem t.property,
      projIcc_of_mem (show (0 : ℝ) ∈ UnitSegment from ⟨le_rfl, zero_le_one⟩)] using result.symm
abbrev ContinuousDerivativeGraph := p069_l13

theorem p069_l30 {first second : Jet} (a : first ∈ compatible) (b : second ∈ compatible)
    (same : first.fst = second.fst) : first = second := by
  have slopes : first.snd = second.snd := by
    ext t
    have left := ((p069_l13 first).mp a t t.property).derivWithin
      (uniqueDiffOn_Icc_zero_one t t.property)
    have right := ((p069_l13 second).mp b t t.property).derivWithin
      (uniqueDiffOn_Icc_zero_one t t.property)
    rw [same] at left
    simpa [extendCurve] using left.symm.trans right
  exact (WithLp.equiv 1 _).injective (Prod.ext same slopes)
abbrev DerivativeDeterminedByCurve := @p069_l30

theorem exercise_1_6_11 :
    CompleteSpace compatible ∧
    (∀ f g : compatible, dist f g =
      (⨆ t, |f.val.fst t - g.val.fst t|) + ⨆ t, |f.val.snd t - g.val.snd t|) ∧
    definition_1_2_1 (dist : compatible → compatible → ℝ) := by
  have closed : IsClosed compatible := by
    unfold compatible
    rw [setOf_forall]
    apply isClosed_iInter
    intro t
    exact isClosed_eq (by fun_prop) ((p069_l19 t).comp (by fun_prop))
  have zeroPair : (0 : Jet) ∈ compatible := by
    intro t; simp [primitiveAt, extendCurve]
  letI : Nonempty compatible := ⟨⟨0, zeroPair⟩⟩
  refine ⟨closed.completeSpace_coe, fun f g => ?_, metricDist _⟩
  change dist f.val g.val = _
  simp only [WithLp.prod_dist_eq_of_L1, ContinuousMap.dist_eq_iSup, Real.dist_eq]
abbrev CompleteContinuouslyDifferentiableFunctions := exercise_1_6_11

end Vasudeva.MetricSpaces.Chapter01
