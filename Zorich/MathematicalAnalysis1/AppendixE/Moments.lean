import Zorich.MathematicalAnalysis1.AppendixE.Representation
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

namespace Zorich.MathematicalAnalysis1.AppendixE
noncomputable section
open Chapter06 ExaminationTopics Set Filter MeasureTheory ProbabilityTheory
variable {a b : ℝ}

def p603_l53 (m : ℝ → ℝ) (a b : ℝ) (n : ℕ) (J : ℝ) :=
  topic_2_1_9 (fun x => x^n) m a b J
abbrev StieltjesMoment := p603_l53

theorem p603_l57 (m : ℝ → ℝ) (hab : a < b) :
    p603_l53 m a b 0 (m b - m a) := by
  refine ⟨hab,tendsto_const_nhds.congr fun q => ?_⟩
  simpa [weightedSum] using (telescope q.p m).symm
abbrev ZerothMomentIsTotal := @p603_l57

theorem p603_l58 (m : ℝ → ℝ) {M J : ℝ} (pos : 0 < M)
    (z : p603_l53 m a b 0 M) (w : p603_l53 m a b 1 J) :
    p599_l70 m a b M (J/M) := by
  refine ⟨pos,by simpa [p603_l53] using z,?_⟩
  rw [mul_div_cancel₀ _ pos.ne']
  change topic_2_1_9 (fun x : ℝ => x) m a b J
  simpa [p603_l53] using w
abbrev CenterFromFirstTwoMoments := @p603_l58

private def expectationMap (μ : Measure (Icc a b)) [IsFiniteMeasure μ] :
    C(Icc a b,ℝ) →L[ℝ] ℝ := by
  have I (f : C(Icc a b,ℝ)) : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let A : C(Icc a b,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x, f x ∂μ
      map_add' := fun f g => integral_add (I f) (I g)
      map_smul' := fun c f => integral_smul c (⇑f) }
  refine A.mkContinuous (μ.real univ) fun f => ?_
  rw [mul_comm (μ.real univ)]
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall (fun x => f.norm_coe_le_norm x))

theorem p603_l59 (hab : a < b) (μ : Measure (Icc a b)) [IsFiniteMeasure μ] :
    ∀ n : ℕ, p603_l53 (cumulative μ) a b n (∫ x : Icc a b, (x : ℝ)^n ∂μ) :=
  fun n => p599_l78_measure hab μ (f := fun x => x^n) (continuousOn_id.pow n)
abbrev SimultaneousMomentRepresentation := @p603_l59

theorem p603_l60 (hab : a < b) (μ : Measure (Icc a b)) [IsProbabilityMeasure μ] :
    ∃ m, p603_l53 m a b 0 1 ∧
      p603_l53 m a b 1 (∫ x : Icc a b, (x : ℝ) ∂μ) ∧
      p603_l53 m a b 2 (∫ x : Icc a b, (x : ℝ)^2 ∂μ) ∧
      ((∫ x : Icc a b, (x : ℝ) ∂μ) = 0 →
        p603_l53 m a b 2 (variance (fun x : Icc a b => (x : ℝ)) μ)) := by
  have H := p603_l59 hab μ
  refine ⟨cumulative μ, by simpa using H 0, by simpa using H 1, H 2, fun e => ?_⟩
  rw [variance_eq_integral measurable_subtype_coe.aemeasurable,e]
  simpa using H 2
abbrev ProbabilityMeanAndCenteredVariance := @p603_l60

theorem p603_l60_inertia (m : ℝ → ℝ) (J : ℝ) :
    p603_l53 m a b 2 J ↔ topic_2_1_9 (fun x => |x|^2) m a b J := by
  simp only [p603_l53,sq_abs]
abbrev InertiaAtTheOrigin := @p603_l60_inertia

theorem p603_l62 (μ ν : Measure (Icc a b)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (moments : ∀ n : ℕ, (∫ x : Icc a b, (x : ℝ)^n ∂μ) = ∫ x : Icc a b, (x : ℝ)^n ∂ν) :
    μ = ν := by
  let A := expectationMap μ
  let B := expectationMap ν
  have eq (f : C(Icc a b, ℝ)) : A f = B f := by
    have s : (polynomialFunctions (Icc a b) : Set C(Icc a b,ℝ)) ⊆ {v | A v = B v} := by
      rw [polynomialFunctions_coe]
      rintro _ ⟨p,rfl⟩
      change A (Polynomial.toContinuousMapOnAlgHom (Icc a b) p) =
        B (Polynomial.toContinuousMapOnAlgHom (Icc a b) p)
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
      | monomial n c =>
        let v : C(Icc a b,ℝ) := ⟨fun x => (x : ℝ)^n,continuous_subtype_val.pow n⟩
        have H : Polynomial.toContinuousMapOnAlgHom (Icc a b) (Polynomial.monomial n c) =
            c • v := by
          ext x
          simp [v,Polynomial.eval_monomial]
        rw [H,map_smul,map_smul,show A v = B v from moments n]
    exact closure_minimal s (isClosed_eq A.continuous B.continuous)
      (continuousMap_mem_polynomialFunctions_closure a b f)
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  exact eq f.toContinuousMap
abbrev RecoverCompactMeasureFromMoments := @p603_l62

end
end Zorich.MathematicalAnalysis1.AppendixE
