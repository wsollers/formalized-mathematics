import Zoerich.MathematicalAnalysis1.AppendixE.Differentiation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.ErdosKaplansky

namespace Zoerich.MathematicalAnalysis1.AppendixE
noncomputable section
open ExaminationTopics Set MeasureTheory Cardinal

theorem p604_l62 (φ : Tests) :
    p603_l17 p601_l06 φ = (∫ t, p601_l06 t * φ t) ∧
    (∫ t, p601_l06 t * φ t) = ∫ t in Ioi (0 : ℝ), φ t := by
  have step : p601_l06 = (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) := by
    ext t; simp [p601_l06,ExaminationTopics.atomStep,Set.indicator]
  have I : LocallyIntegrable p601_l06 volume := by
    rw [step]
    exact continuous_const.locallyIntegrable.indicator measurableSet_Ici
  refine ⟨p603_l20 I φ,?_⟩
  rw [← integral_Ici_eq_integral_Ioi,← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards with t
  simp [step,Set.indicator,ite_mul]
abbrev StepAsRegularFunctional := p604_l62

theorem p604_l68_corrected (φ : Tests) :
    distD (p603_l17 p601_l06) φ = -(∫ t, p601_l06 t * deriv φ t) ∧
    -(∫ t, p601_l06 t * deriv φ t) = φ 0 := by
  have ⟨H,Q⟩ := p604_l62 (testD φ)
  rw [p604_l44] at Q
  rw [p604_l44] at H
  refine ⟨congrArg Neg.neg H,?_⟩
  rw [Q,HasCompactSupport.integral_Ioi_deriv_eq (oneSmooth φ) φ.hasCompactSupport,neg_neg]
abbrev DifferentiateStepAgainstTest := p604_l68_corrected

theorem p604_l76_obstruction :
    ∃ φ : Tests, distD (p603_l17 p601_l06) φ ≠ ∫ t, p601_l06 t * deriv φ t := by
  obtain ⟨φ,u⟩ := unitTest
  have ⟨d,v⟩ := p604_l68_corrected φ
  exact ⟨φ,by intro e; linarith⟩
abbrev UnsignedStepIntegralFails := p604_l76_obstruction

theorem p605_l04 : distD (p603_l17 p601_l06) = p603_l29 := by
  apply UniformConvergenceCLM.ext
  intro φ
  have ⟨d,v⟩ := p604_l68_corrected φ
  exact d.trans v
abbrev HeavisideDerivativeIsDelta := p605_l04

theorem p605_l08 (φ : Tests) : distD p603_l29 φ = -deriv φ 0 := by
  change -testD φ 0 = _
  rw [p604_l44]
abbrev FirstDeltaDerivative := p605_l08

theorem p605_l17 (φ : Tests) : distD (distD p603_l29) φ = deriv (deriv φ) 0 := by
  change -distD p603_l29 (testD φ) = _
  rw [p605_l08,p604_l44,neg_neg]
abbrev SecondDeltaDerivative := p605_l17

theorem p605_l24 (n : ℕ) (φ : Tests) :
    (distD^[n] p603_l29) φ = (-1 : ℝ)^n * iteratedDeriv n φ 0 := by
  have W : asForm (distD^[n] p603_l29) = equation_e_9^[n] (asForm p603_l29) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', p604_l47, ih,Function.iterate_succ_apply']
  change asForm (distD^[n] p603_l29) φ = _
  obtain ⟨d,t⟩ := p605_l25 (asForm p603_l29) n φ
  rw [W,d,← t] <;> rfl
abbrev AlternatingDeltaDerivatives := p605_l24

universe u
variable (K V : Type u) [Field K] [AddCommGroup V] [Module K V]

abbrev p605_l28 := Module.Dual K V
abbrev AlgebraicDualSpace := @p605_l28

theorem p605_l31 :
    (∀ (x : V) (l : Module.Dual K V), Module.Dual.eval K V x l = l x) ∧
      Function.Injective (Module.Dual.eval K V) :=
  ⟨fun _ _ => rfl, Module.eval_apply_injective K⟩
abbrev CanonicalBidualEmbedding := @p605_l31

theorem p605_l34 [FiniteDimensional K V] :
    Nonempty (V ≃ₗ[K] Module.Dual K V) ∧
    Nonempty (V ≃ₗ[K] Module.Dual K (Module.Dual K V)) ∧
    Function.Surjective (Module.Dual.eval K V) :=
  ⟨⟨(Module.finBasis K V).toDualEquiv⟩, ⟨Module.evalEquiv K V⟩, (Module.evalEquiv K V).surjective⟩
abbrev FiniteDimensionalReflexivity := @p605_l34

theorem p605_l35 (h : ℵ₀ ≤ Module.rank K V) :
    LinearMap.range (Module.Dual.eval K V) < ⊤ := by
  have d := rank_lt_rank_dual h
  have dd := rank_lt_rank_dual (h.trans d.le)
  apply lt_top_iff_ne_top.mpr
  intro e
  exact (d.trans dd).not_ge ((Module.Dual.eval K V).rank_le_of_surjective
    (LinearMap.range_eq_top.mp e))
abbrev InfiniteDimensionalBidualStrictness := @p605_l35

theorem p605_l36 : {A : p603_l33 | p603_l31 A} ⊂ Set.univ := by
  refine ⟨subset_univ _,fun h => ?_⟩
  exact p603_l25 (h (mem_univ (asForm p603_l29)))
abbrev RegularFormsAreAProperSubset := p605_l36

end
end Zoerich.MathematicalAnalysis1.AppendixE
