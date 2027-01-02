import Zorich.MathematicalAnalysis2.Chapter11.IntegrableFunctionsBounded
import Zorich.MathematicalAnalysis2.Chapter11.MeasureZeroCovers
import Zorich.MathematicalAnalysis2.Chapter11.UniformOscillation

namespace Zorich.MathematicalAnalysis2.Chapter11
open Set Chapter09
open scoped ENNReal

variable {n : ℕ}

-- PDF 128:43–45. A property is defined only on M. Measure its
-- exceptional set in the ambient coordinate space.
def p128_l43 (M : Set (Fin n → ℝ)) (property : M → Prop) : Prop :=
  MeasureZero (Subtype.val '' {x : M | ¬ property x})

abbrev AlmostEverywhereOn := @p128_l43

-- PDF 128:46–47 and 129:3–4. The first implication of the
-- criterion uses Proposition 1, whose flat counterexample applies
-- here too. Even the boundedness conjunct alone would fail.
theorem theorem_11_1_obstruction :
    ∃ I : CoordinateInterval 2, ∃ f : I.points → ℝ,
      ¬ (f ∈ RiemannIntegrableFunctions I ↔
        (∃ M : ℝ, ∀ x, |f x| ≤ M) ∧ AlmostEverywhereOn I.points (ContinuousAt f)) := by
  obtain ⟨I, f, integrable, unbounded⟩ := proposition_11_1_1_obstruction
  exact ⟨I, f, fun criterion => unbounded (criterion.mp integrable).1⟩

abbrev LebesgueCriterionFailsOnFlatRectangle := theorem_11_1_obstruction

variable {M : Set (Fin n → ℝ)}

/-- The set Eε of points of M where oscillation relative to M is at least ε. -/
def oscillationLevel {Y : Type*} [MetricSpace Y] (f : M → Y) (ε : ℝ) : Set (Fin n → ℝ) :=
  Subtype.val '' {x : M | ENNReal.ofReal ε ≤ oscillation f x}

theorem oscillationLevelSubsetDiscontinuities {Y : Type*} [MetricSpace Y] (f : M → Y) {ε : ℝ} (positive : 0 < ε) :
    oscillationLevel f ε ⊆ Subtype.val '' {x : M | ¬ ContinuousAt f x} := by
  rintro _ ⟨x, large, rfl⟩
  refine ⟨x, fun continuous => ?_, rfl⟩
  have nonzero := (ENNReal.ofReal_pos.mpr positive).trans_le large
  exact nonzero.ne' ((proposition_9_6_5 f x).mp continuous)

-- PDF 129:5–13. Index the positive integers by m + 1. The
-- intermediate real δ also covers the case of infinite oscillation.
theorem discontinuitiesAsUnion (f : M → ℝ) :
    Subtype.val '' {x : M | ¬ ContinuousAt f x} =
      ⋃ m : ℕ, oscillationLevel f (1 / (m + 1 : ℝ)) := by
  apply Subset.antisymm
  · rintro _ ⟨x, discontinuous, rfl⟩
    have nonzero : oscillation f x ≠ 0 := mt (proposition_9_6_5 f x).mpr discontinuous
    obtain ⟨δ, _, positive, smaller⟩ :=
      ENNReal.lt_iff_exists_real_btwn.mp (pos_iff_ne_zero.mpr nonzero)
    obtain ⟨m, reciprocal⟩ := exists_nat_one_div_lt (ENNReal.ofReal_pos.mp positive)
    exact mem_iUnion.mpr ⟨m, x, (ENNReal.ofReal_le_ofReal reciprocal.le).trans smaller.le, rfl⟩
  · exact iUnion_subset fun m => oscillationLevelSubsetDiscontinuities f (by positivity)

theorem p129_l05 (f : M → ℝ) (exceptional : ¬ AlmostEverywhereOn M (ContinuousAt f)) :
    ∃ m : ℕ, ¬ MeasureZero (oscillationLevel f (1 / (m + 1 : ℝ))) := by
  by_contra! allNull
  apply exceptional
  unfold AlmostEverywhereOn p128_l43
  rw [discontinuitiesAsUnion]
  exact lemma_11_1_2_b _ allNull

abbrev NonNullDiscontinuitiesGiveNonNullOscillationLevel := @p129_l05

end Zorich.MathematicalAnalysis2.Chapter11
