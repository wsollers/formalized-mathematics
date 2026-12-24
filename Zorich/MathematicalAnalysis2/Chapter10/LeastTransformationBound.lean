import Zorich.MathematicalAnalysis2.Chapter10.TransformationBound
import Mathlib.Analysis.Normed.Group.Constructions

namespace Zorich.MathematicalAnalysis2.Chapter10
open scoped ENNReal

variable {K : Type*} [NormedField K] {n : ℕ} {X : Fin n → Type*} {Y : Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
  [NormedAddCommGroup Y] [NormedSpace K Y]
  (A : multilinearTransformations K X Y)

-- PDF 69:54–59. Keep the printed estimate for arbitrary real M.
def formula_10_29 (M : ℝ) : Prop :=
  ∀ x : ∀ i, X i, ‖A x‖ ≤ M * ∏ i, ‖x i‖

-- Each admissible ratio in (10.24) is at most M, so their
-- supremum is at most its image in the extended nonnegative reals.
theorem transformationNorm_le_of_bound {M : ℝ} (bound : formula_10_29 A M) :
    definition_10_2_3 A ≤ ENNReal.ofReal M := by
  apply (formula_10_24 A).2
  rintro _ ⟨x, nonzero, rfl⟩
  have positive : 0 < ∏ i, ‖x i‖ :=
    Finset.prod_pos fun i _ => norm_pos_iff.mpr (nonzero i)
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ positive).mpr (bound x))

-- For nonnegative constants, (10.27) gives the least admissible
-- constant even when there are no tuples of nonzero vectors.
theorem leastNonnegativeBound (finite : definition_10_2_3 A < ∞) :
    IsLeast {M : ℝ | 0 ≤ M ∧ formula_10_29 A M} (definition_10_2_3 A).toReal := by
  refine ⟨⟨ENNReal.toReal_nonneg, formula_10_27 A finite⟩, ?_⟩
  rintro M ⟨nonnegative, bound⟩
  exact ENNReal.toReal_le_of_le_ofReal nonnegative (transformationNorm_le_of_bound A bound)

-- With no admissible tuple every input has a zero coordinate.
private theorem everyConstantBound (empty : ¬∃ x : ∀ i, X i, ∀ i, x i ≠ 0)
    (M : ℝ) : formula_10_29 A M := by
  intro x
  obtain ⟨i, zero⟩ := not_forall.mp (fun nonzero => empty ⟨x,nonzero⟩)
  have vanishes : x i = 0 := not_not.mp zero
  have productZero : (∏ j, ‖x j‖) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (norm_eq_zero.mpr vanishes)
  rw [A.map_coord_zero i vanishes, norm_zero, productZero, mul_zero]

-- The text ranges over all real constants. A single tuple of
-- nonzero vectors suffices to force every such constant to be nonnegative.
theorem p069_l54_corrected (finite : definition_10_2_3 A < ∞) :
    IsGLB {M : ℝ | formula_10_29 A M} (definition_10_2_3 A).toReal ↔
      ∃ x : ∀ i, X i, ∀ i, x i ≠ 0 := by
  constructor
  · intro greatest
    by_contra empty
    exact (not_le.mpr (neg_one_lt_zero : (-1 : ℝ) < 0))
      (ENNReal.toReal_nonneg.trans (greatest.1 (everyConstantBound A empty (-1))))
  rintro ⟨x, nonzero⟩
  apply IsLeast.isGLB
  refine ⟨formula_10_27 A finite, ?_⟩
  intro M bound
  have positive : 0 < ∏ i, ‖x i‖ :=
    Finset.prod_pos fun i _ => norm_pos_iff.mpr (nonzero i)
  have nonnegative := (mul_nonneg_iff_of_pos_right positive).mp
    ((norm_nonneg (A x)).trans (bound x))
  exact (leastNonnegativeBound A finite).2 ⟨nonnegative, bound⟩

-- A concrete one-variable example: the real vector space with
-- no coordinates has only its zero vector.
theorem p069_l54_obstruction :
    ∃ L : multilinearTransformations ℝ (fun _ : Fin 1 => Fin 0 → ℝ) ℝ,
      definition_10_2_3 L < ∞ ∧
      ¬∃ lower : ℝ, IsGLB {M : ℝ | formula_10_29 L M} lower := by
  let L : multilinearTransformations ℝ (fun _ : Fin 1 => Fin 0 → ℝ) ℝ := 0
  have finite : definition_10_2_3 L < ∞ := by simp [definition_10_2_3, L]
  refine ⟨L, finite, ?_⟩
  have empty : ¬∃ x : Fin 1 → Fin 0 → ℝ, ∀ i, x i ≠ 0 := by
    rintro ⟨x, nonzero⟩
    exact nonzero 0 (Subsingleton.elim _ _)
  rintro ⟨lower, greatest⟩
  exact (not_le.mpr (sub_lt_self lower zero_lt_one))
    (greatest.1 (everyConstantBound L empty (lower - 1)))

abbrev TransformationBoundCondition := @formula_10_29
abbrev LeastBoundCriterion := @p069_l54_corrected
abbrev ZeroFactorObstruction := p069_l54_obstruction

end Zorich.MathematicalAnalysis2.Chapter10
