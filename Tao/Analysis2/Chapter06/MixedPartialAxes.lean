import Tao.Analysis2.Chapter06.MixedPartialCounterexample
import Tao.Analysis2.Chapter06.Clairaut

/-! Exercise 6.5.1 (PDF 146). On the vertical axis the first
partial in x reduces to y. On the horizontal axis the first
partial in y vanishes. Hence the two mixed values at zero
are one and zero, precluding continuous second partials. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set

theorem crossAxisValues :
    HasPartial univ (scalarMap crossFirst) 0 1 (oneRow 1) ∧
    HasPartial univ (scalarMap crossSecond) 0 0 (oneRow 0) := by
  constructor
  · apply scalarPartial
    have he : (fun t : ℝ => crossFirst (0+t • basisRow 1)) = fun t => t := by
      funext t
      by_cases ht : t = 0
      · simp [ht,crossFirst]
      simp [crossFirst,crossDenominator,basisRowValue]
      field_simp
    rw [he]
    exact hasDerivAt_id' _
  · apply scalarPartial
    simp [crossSecond,basisRowValue]
    exact hasDerivAt_const _ _

theorem exercise_6_5_1_mixed (z : RowVector 2) :
    (∃ a, HasPartial univ (scalarMap crossFirst) z 1 a) ∧
    (∃ b, HasPartial univ (scalarMap crossSecond) z 0 b) := by
  by_cases hz : z = 0
  · subst z
    exact ⟨⟨_,crossAxisValues.1⟩,⟨_,crossAxisValues.2⟩⟩
  have hd (j : Fin 2) : crossDenominator (z+(0:ℝ) • basisRow j)^2 ≠ 0 := by
    simpa using pow_ne_zero 2 (crossDenominatorPositive hz).ne'
  have hu : DifferentiableAt ℝ (fun t : ℝ => crossFirst (z+t • basisRow 1)) 0 := by
    unfold crossFirst
    exact DifferentiableAt.div (by fun_prop) (by unfold crossDenominator; fun_prop) (hd 1)
  have hv : DifferentiableAt ℝ (fun t : ℝ => crossSecond (z+t • basisRow 0)) 0 := by
    unfold crossSecond
    exact DifferentiableAt.div (by fun_prop) (by unfold crossDenominator; fun_prop) (hd 0)
  exact ⟨⟨_,scalarPartial hu.hasDerivAt⟩,⟨_,scalarPartial hv.hasDerivAt⟩⟩

abbrev CrossQuotientMixedExist := exercise_6_5_1_mixed

theorem p146_l32 :
    ∃ f g g' : RowVector 2 → RowVector 1, ContinuouslyDifferentiable univ f ∧
    (∀ z, HasPartial univ f z 0 (g z) ∧ HasPartial univ f z 1 (g' z)) ∧
    (∀ z, (∃ a, HasPartial univ g z 1 a) ∧ (∃ b, HasPartial univ g' z 0 b)) ∧
    ∃ a b, HasPartial univ g 0 1 a ∧ HasPartial univ g' 0 0 b ∧ a ≠ b := by
  exact ⟨scalarMap crossFunction,scalarMap crossFirst,scalarMap crossSecond,exercise_6_5_1_first,
    fun z => ⟨scalarPartial (crossPartialDerivative z 0),scalarPartial (crossPartialDerivative z 1)⟩,
    exercise_6_5_1_mixed,_,_,crossAxisValues.1,crossAxisValues.2,
    fun h => by simpa [oneRow] using congrArg (fun u : RowVector 1 => u 0) h⟩

abbrev UnequalMixedDerivatives := p146_l32

theorem exercise_6_5_1 :
    ContinuouslyDifferentiable univ (scalarMap crossFunction) ∧
    (∀ z, HasPartial univ (scalarMap crossFunction) z 0 (scalarMap crossFirst z) ∧
      HasPartial univ (scalarMap crossFunction) z 1 (scalarMap crossSecond z)) ∧
    (∀ z, (∃ a, HasPartial univ (scalarMap crossFirst) z 1 a) ∧
      (∃ b, HasPartial univ (scalarMap crossSecond) z 0 b)) ∧
    HasPartial univ (scalarMap crossFirst) 0 1 (oneRow 1) ∧
    HasPartial univ (scalarMap crossSecond) 0 0 (oneRow 0) ∧
    ¬ TwiceContinuouslyDifferentiable univ (scalarMap crossFunction) := by
  refine ⟨exercise_6_5_1_first,fun z =>
    ⟨scalarPartial (crossPartialDerivative z 0),scalarPartial (crossPartialDerivative z 1)⟩,
    exercise_6_5_1_mixed,crossAxisValues.1,crossAxisValues.2,fun h => ?_⟩
  have he := p146_l29 h (mem_univ 0) 0 1 (g := scalarMap crossFirst) (g' := scalarMap crossSecond)
    (fun y _ => scalarPartial (crossPartialDerivative y 0))
    (fun y _ => scalarPartial (crossPartialDerivative y 1)) crossAxisValues.1 crossAxisValues.2
  simpa [oneRow] using congrArg (fun u : RowVector 1 => u 0) he

abbrev MixedDerivativesRequireContinuity := exercise_6_5_1

end

end Tao.Analysis2.Chapter06
