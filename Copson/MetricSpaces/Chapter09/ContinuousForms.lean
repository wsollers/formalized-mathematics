import Copson.MetricSpaces.Chapter09.BanachExamples
import Copson.MetricSpaces.Chapter09.InnerForms
import Copson.MetricSpaces.Chapter04.IntegralMetric

noncomputable section
open Set MeasureTheory
open scoped ComplexConjugate
namespace Copson.MetricSpaces.Chapter09

theorem p145_l15 : IsInnerForm (RingHom.id ℂ)
    (fun x y : EuclideanSpace ℂ (Fin 3) =>
      x 0 * conj (y 0) + x 1 * conj (y 1) + x 2 * conj (y 2)) := by
  have formula (x y : EuclideanSpace ℂ (Fin 3)) :
      inner ℂ y x = x 0 * conj (y 0) + x 1 * conj (y 1) + x 2 * conj (y 2) := by
    simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_succ, add_assoc]
  simpa only [formula] using standardComplexForm (EuclideanSpace ℂ (Fin 3))
abbrev HermitianTripleProduct := p145_l15

variable {a b : ℝ}

abbrev p145_l18 := @p144_l05 ℂ _
abbrev ComplexTraceOperations := @p145_l18

def p145_l20 (ordered : a ≤ b) (f g : C(Icc a b, ℂ)) : ℂ :=
  ∫ t in a..b, f (projIcc a b ordered t) * conj (g (projIcc a b ordered t))
abbrev TracePairing (ordered : a ≤ b) := p145_l20 ordered

private def traceClass (a b : ℝ) :=
  ContinuousMap.toLp 2 (Chapter04.intervalVolume a b) ℂ (E := ℂ)

private lemma traceRepresentation (ordered : a ≤ b) (f g : C(Icc a b, ℂ)) :
    TracePairing ordered f g = inner ℂ (traceClass a b g) (traceClass a b f) := by
  rw [TracePairing, p145_l20, intervalIntegral.integral_of_le ordered,
    ← integral_Icc_eq_integral_Ioc, ← integral_subtype_comap measurableSet_Icc,
    traceClass, ContinuousMap.inner_toLp]
  simp only [projIcc_val, Chapter04.intervalVolume]

theorem p145_l21_counterexample (a : ℝ) :
    ∃ f : C(Icc a a, ℂ), f ≠ 0 ∧ TracePairing le_rfl f f = 0 := by
  refine ⟨ContinuousMap.const _ 1, ?_, by simp [TracePairing, p145_l20]⟩
  intro vanishes
  have value := congrArg (fun f : C(Icc a a, ℂ) => f ⟨a, le_rfl, le_rfl⟩) vanishes
  exact (one_ne_zero : (1 : ℂ) ≠ 0) value
abbrev CollapsedTracePairingIsDegenerate := p145_l21_counterexample

-- `ordered` is strict because of Errata Copson-058.
theorem p145_l21_corrected (ordered : a < b) :
    IsInnerForm (RingHom.id ℂ) (TracePairing ordered.le) where
  addFirst f h g := by
    simp only [traceRepresentation, map_add, inner_add_right]
  scaleFirst scalar f g := by
    simp only [traceRepresentation, map_smul, inner_smul_right, RingHom.id_apply]
  swap f g := by simp only [traceRepresentation, inner_conj_symm]
  nonnegative f := by
    rw [traceRepresentation]
    exact (p144_l28 _).1
  definite f := by
    constructor
    · intro vanishes
      apply ContinuousMap.ext
      intro point
      change f point = 0
      by_contra nonzero
      have positive : 0 < ∫ t in a..b, ‖f (projIcc a b ordered.le t)‖ ^ 2 := by
        apply intervalIntegral.integral_pos ordered
          ((f.continuous.comp continuous_projIcc).norm.pow 2).continuousOn
          (fun _ _ => sq_nonneg _)
        refine ⟨point.val, point.property, ?_⟩
        change 0 < ‖f (projIcc a b ordered.le point.val)‖ ^ 2
        rw [projIcc_val]
        exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr nonzero)
      unfold TracePairing p145_l20 at vanishes
      simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, intervalIntegral.integral_ofReal,
        Complex.ofReal_eq_zero] at vanishes
      exact positive.ne' vanishes
    · rintro rfl
      rw [traceRepresentation, map_zero, inner_zero_left]
abbrev IntegralInnerFormOnContinuousTraces := @p145_l21_corrected

end Copson.MetricSpaces.Chapter09
