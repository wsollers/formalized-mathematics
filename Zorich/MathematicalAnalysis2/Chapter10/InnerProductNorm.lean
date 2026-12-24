import Zorich.MathematicalAnalysis2.Chapter10.BilinearInnerProduct
import Zorich.MathematicalAnalysis2.Chapter10.CauchyBunyakovskii
import Zorich.MathematicalAnalysis2.Chapter10.FunctionalsAndOperators
import Zorich.MathematicalAnalysis2.Chapter10.TransformationNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Fin

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open scoped InnerProductSpace

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- Interpret the natural norm and the inner product of a real Euclidean
-- space in the conventions of §10.1.3.
private theorem realInnerProductLaws :
    definition_10_1_6 (fun x y : E => ⟪x, y⟫_ℝ) := by
  constructor
  · constructor
    · intro x y
      rw [RCLike.conj_to_real, real_inner_comm]
    · exact fun c x y => real_inner_smul_left x y c
    · exact fun x y z => inner_add_left x y z
  · intro x
    change 0 ≤ ⟪x, x⟫_ℝ
    rw [real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  · intro x
    change ⟪x, x⟫_ℝ = 0 ↔ x = 0
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero]

-- Use the bilinear transformation from Example 6.
def realInnerProductMap : multilinearFunctionals ℝ (fun _ : Fin 2 => E) :=
  ((p066_l27 ℝ (fun v : Fin 2 → E => ⟪v 0, v 1⟫_ℝ)
    (fun _ : Fin 3 → E => (0 : ℝ))).1.mpr
      (example_10_2_6 (realInnerProductLaws E))).toMultilinearMap

-- PDF 71:32–35. The diagonal gives equality, but a pair of zeros
-- does not occur among the ratios of Definition 3.
private theorem innerProductNormOfZeroSpace [Subsingleton E] :
    definition_10_2_3 (realInnerProductMap E) = 0 := by
  apply le_antisymm _ bot_le
  unfold definition_10_2_3
  exact iSup₂_le fun v nonzero => (nonzero 0 (Subsingleton.elim _ _)).elim

theorem example_10_2_6_prime_obstruction :
    definition_10_2_3 (realInnerProductMap (EuclideanSpace ℝ (Fin 0))) = 0 :=
  innerProductNormOfZeroSpace _

theorem example_10_2_6_prime_corrected :
    definition_10_2_3 (realInnerProductMap E) = 1 ↔ Nontrivial E := by
  constructor
  · intro one
    by_contra trivial
    letI : Subsingleton E := not_nontrivial_iff_subsingleton.mp trivial
    exact zero_ne_one ((innerProductNormOfZeroSpace E).symm.trans one)
  intro nontrivial
  unfold definition_10_2_3
  apply le_antisymm
  · apply iSup₂_le
    intro v nonzero
    -- Take square roots in (10.16), using the natural norm.
    have squared := formula_10_16 (realInnerProductLaws E) (v 0) (v 1)
    change ‖⟪v 0, v 1⟫_ℝ‖ ^ 2 ≤ ⟪v 0, v 0⟫_ℝ * ⟪v 1, v 1⟫_ℝ at squared
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← mul_pow] at squared
    have bound := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp squared
    have positive := mul_pos (norm_pos_iff.mpr (nonzero 0)) (norm_pos_iff.mpr (nonzero 1))
    rw [Fin.prod_univ_two]
    exact (ENNReal.ofReal_le_ofReal ((div_le_one positive).mpr bound)).trans_eq ENNReal.ofReal_one
  -- A nonzero vector paired with itself attains the upper bound.
  obtain ⟨x, nonzero⟩ := exists_ne (0 : E)
  refine le_iSup₂_of_le (fun _ => x) (fun _ => nonzero) ?_
  rw [Fin.prod_univ_two]
  change 1 ≤ ENNReal.ofReal (‖⟪x, x⟫_ℝ‖ / (‖x‖ * ‖x‖))
  have positive := mul_pos (norm_pos_iff.mpr nonzero) (norm_pos_iff.mpr nonzero)
  rw [real_inner_self_eq_norm_mul_norm, Real.norm_eq_abs, abs_of_pos positive,
    div_self positive.ne', ENNReal.ofReal_one]

abbrev ZeroSpaceInnerProductNorm := example_10_2_6_prime_obstruction
abbrev InnerProductNormCriterion := @example_10_2_6_prime_corrected

end
end Zorich.MathematicalAnalysis2.Chapter10
