import Bruckner.ElementaryRealAnalysis.Chapter08.ContinuousIntegral
import Bruckner.ElementaryRealAnalysis.Chapter08.DyadicStep
import Bruckner.ElementaryRealAnalysis.Chapter08.FiniteDiscontinuities
import Bruckner.ElementaryRealAnalysis.Chapter08.FiniteImproper
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannExamples
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannExamplesDirichlet

/-! §8.6, PDF 532–534. Riemann retains the tagged-limit conclusion of
the first method, not its continuity hypothesis. A convergent improper
limit at an unbounded singularity is a different assertion. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Set

variable {f : ℝ → ℝ} {a b I : ℝ}

theorem p532_l22 (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    ∃ I, HasCauchyIntegral f a b I := by
  obtain ⟨I, hI⟩ := theorem_8_1 hab hf
  exact ⟨I, hf, hI⟩

abbrev FirstMethodAppliesToEveryContinuousFunction := @p532_l22

abbrev p532_l24 := @exercise_8_2_15
abbrev FirstMethodSumsForBoundedFunctionsWithFinitelyManyDiscontinuities := @p532_l24

theorem p532_l25 :
    ∃ g : ℝ → ℝ, (∃ M : ℝ, ∀ z ∈ Icc (0 : ℝ) 1, |g z| ≤ M) ∧
      {z ∈ Icc (0 : ℝ) 1 | ¬ ContinuousWithinAt g (Icc 0 1) z}.Infinite ∧
      RiemannIntegrable g 0 1 :=
  ⟨DyadicStep, p534_l04 exercise_8_2_16, exercise_8_2_16_cardinality.2.1,
    2 / 3, exercise_8_2_16⟩

abbrev FirstMethodSumsCanConvergeWithInfinitelyManyJumps := p532_l25

theorem p532_l26 (hf : ContinuousOn f (Icc a b)) :
    HasCauchyIntegral f a b I ↔ HasRiemannIntegral f a b I :=
  ⟨fun h => h.2, fun h => ⟨hf, h⟩⟩

abbrev RiemannKeepsTheFirstMethodValueOnTheContinuousClass := @p532_l26

theorem p534_l05 (h : HasSingularLeftIntegral f a b I ∨
    HasSingularRightIntegral f a b I ∨ ∃ c ∈ Ioo a b, HasSingularInteriorIntegral f a c b I) :
    ¬ RiemannIntegrable f a b := by
  rintro ⟨J, hJ⟩
  obtain ⟨M, hM⟩ := p534_l04 hJ
  rcases h with hl | hr | ⟨c, hc, hi⟩
  · obtain ⟨z, hz, hz'⟩ := hl.1 (b - a) (sub_pos.mpr hJ.1) M
    rw [show a + (b - a) = b by linarith] at hz
    exact hz'.not_ge (hM z (Ioo_subset_Icc_self hz))
  · obtain ⟨z, hz, hz'⟩ := hr.1 (b - a) (sub_pos.mpr hJ.1) M
    rw [sub_sub_cancel] at hz
    exact hz'.not_ge (hM z (Ioo_subset_Icc_self hz))
  · obtain ⟨z, _, hz, _, hz'⟩ := hi.1 a b hc.1 hc.2 M
    exact hz'.not_ge (hM z hz)

abbrev SingularSecondMethodIntegralCannotBeAnOrdinaryIntegral := @p534_l05

theorem p534_l16 :
    {g : ℝ → ℝ | ContinuousOn g (Icc 0 1)} ⊂ {g | RiemannIntegrable g 0 1} ∧
    {g : ℝ → ℝ | RiemannIntegrable g 0 1} ⊂
      {g | ∃ M : ℝ, ∀ z ∈ Icc (0 : ℝ) 1, |g z| ≤ M} := by
  refine ⟨⟨fun _ hg => p533_l42 zero_lt_one hg, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hsub
    have hi : RiemannIntegrable Chapter05.DirichletOnUnitInterval 0 1 := ⟨0, example_8_14⟩
    obtain ⟨z, hz, hd⟩ := p536_l15 0 1 le_rfl zero_lt_one le_rfl
    exact hd (hsub hi z (Ioo_subset_Icc_self hz))
  · rintro g ⟨J, hJ⟩
    exact p534_l04 hJ
  · intro hsub
    exact example_8_13.2 (hsub ⟨1, example_8_13.1⟩)

abbrev ContinuousProperlyInsideRiemannProperlyInsideBounded := p534_l16

end Bruckner.ElementaryRealAnalysis.Chapter08
