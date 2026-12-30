import Tao.Analysis2.Chapter05.PeriodicApproximation
import Tao.Analysis2.Chapter05.FiniteFourierInversion
import Tao.Analysis2.Chapter05.FourierProjection

/-! Theorem 5.5.1 (PDF 120). The Fourier residual is orthogonal
to every character in the finite band, hence to every linear
combination of those characters. Compare with a uniformly close
polynomial using Pythagoras. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter01 Chapter03 Filter Topology
open scoped ComplexConjugate

variable {f g h : ℝ → ℂ} {N M : ℕ} {n : ℤ}

theorem innerDifferenceLeft (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g)
    (hh : ContinuousPeriodic h) :
    PeriodicInner (f-g) h = PeriodicInner f h - PeriodicInner g h := by
  have he := innerSumLeft (subPeriodic hf hg) hg hh
  rw [sub_add_cancel] at he
  exact eq_sub_of_add_eq he.symm

theorem innerDifferenceRight (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g)
    (hh : ContinuousPeriodic h) :
    PeriodicInner f (g-h) = PeriodicInner f g - PeriodicInner f h := by
  have he := innerSumRight hf (subPeriodic hg hh) hh
  rw [sub_add_cancel] at he
  exact eq_sub_of_add_eq he.symm

theorem partialSumPeriodic (N : ℕ) (f : ℝ → ℂ) : ContinuousPeriodic (fourierSum N f) :=
  periodicTrigSum ..

theorem extendedResidualAgainstCharacter (hf : ContinuousPeriodic f)
    (included : n ∈ frequencyBand N) :
    PeriodicInner (f - fourierSum N f) (character n) = 0 := by
  have agreement : FourierTransform f = ContinuousFourierTransform ⟨f, hf⟩ :=
    fourierTransformExtension ⟨f, hf⟩
  rw [fourierSum, agreement]
  exact (periodicInnerExtension (projectionResidual N ⟨f, hf⟩) (characterFunction n)).trans
    (p120_l36 ⟨f, hf⟩ included)

theorem residualAgainstSum (hf : ContinuousPeriodic f) (h : M ≤ N) (c : ℤ → ℂ) :
    PeriodicInner (f - fourierSum N f) (trigSum M c) = 0 := by
  have hr := subPeriodic hf (partialSumPeriodic N f)
  rw [extendedInnerHermitian (periodicTrigSum M c) hr,innerTrigSum M c hr]
  have he : (∑ n ∈ frequencyBand M, c n *
      PeriodicInner (character n) (f - fourierSum N f)) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    rw [extendedInnerHermitian hr (p113_l29 n),extendedResidualAgainstCharacter hf (bandMonotone h hn),map_zero,mul_zero]
  rw [he,map_zero]

theorem p120_l43 (hf : ContinuousPeriodic f) (h : M ≤ N) (c : ℤ → ℂ) :
    PeriodicInner (f - fourierSum N f) (fourierSum N f - trigSum M c) = 0 := by
  rw [innerDifferenceRight (subPeriodic hf (partialSumPeriodic ..))
    (partialSumPeriodic ..) (periodicTrigSum ..),
    residualAgainstSum hf h c]
  exact sub_zero _ |>.trans (residualAgainstSum hf le_rfl _)

abbrev FourierProjectionOrthogonal := @p120_l43

theorem p120_l46 (hf : ContinuousPeriodic f) (h : M ≤ N) (c : ℤ → ℂ) :
    PeriodicNorm (f-trigSum M c)^2 = PeriodicNorm (f-fourierSum N f)^2 +
      PeriodicNorm (fourierSum N f-trigSum M c)^2 := by
  have ht := extendedPythagoras (subPeriodic hf (partialSumPeriodic N f))
    (subPeriodic (partialSumPeriodic N f) (periodicTrigSum M c)) (p120_l43 hf h c)
  rwa [sub_add_sub_cancel] at ht

abbrev FourierProjectionPythagoras := @p120_l46

theorem p120_l51 (hf : ContinuousPeriodic f) (h : M ≤ N) (c : ℤ → ℂ) :
    PeriodicNorm (f-fourierSum N f) ≤ PeriodicNorm (f-trigSum M c) := by
  apply le_of_sq_le_sq _ (extendedNormNonneg _)
  rw [p120_l46 hf h c]
  exact le_add_of_nonneg_right (sq_nonneg _)

abbrev FourierProjectionBestApproximation := @p120_l51

theorem theorem_5_5_1 (hf : ContinuousPeriodic f) :
    ConvergesIn MeanSquareDistance 1 (partialFourierMap f) (asPeriodic hf) := by
  intro ε hε
  obtain ⟨P,⟨hp,M,c,rfl⟩,he⟩ := theorem_5_4_1 hf hε
  refine ⟨M+1,by omega,fun N hN => ?_⟩
  rw [exercise_5_2_4.symm,meanSquareDistanceExtension]
  exact (p120_l51 hf (show M ≤ N by omega) c).trans
    ((extendedNormLeSup (subPeriodic hf hp)).2.trans he)

abbrev FourierTheorem := @theorem_5_5_1

theorem p120_l17 (hf : ContinuousPeriodic f) :
    Tendsto (fun N => PeriodicNorm (f-fourierSum N f)) atTop (𝓝 0) := by
  have h := (p053_l03 exercise_5_2_4 ..).1.mp (theorem_5_5_1 hf)
  simp_rw [exercise_5_2_4.symm _ (asPeriodic hf),meanSquareDistanceExtension] at h
  exact h

abbrev FourierRootMeanSquareLimit := @p120_l17

end

end Tao.Analysis2.Chapter05
