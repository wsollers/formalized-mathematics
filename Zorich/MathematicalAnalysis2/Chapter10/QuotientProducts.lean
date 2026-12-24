import Zorich.MathematicalAnalysis2.Chapter10.RiemannProducts
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Filter MeasureTheory
open scoped ComplexConjugate

variable {a b : ℝ} {K : Type} [RCLike K]

-- PDF 65:33–34. The null functions for (10.15) are exactly
-- those for the integral norm in Problem 4 with p = 2.
theorem riemannDiagonalZero (ab : a < b) (f : RiemannScalar K a b) :
    riemannProduct f f = 0 ↔ f ∈ nullFunctions K a b := by
  rw [riemannDiagonal ab, RCLike.ofReal_eq_zero, sq_eq_zero_iff,
    riemannNormZero ab (by norm_num : (1 : ℝ) ≤ 2)]

-- Necessity. Apply nondegeneracy to the image of f − g under
-- any linear identification that preserves the integral product.
theorem requiredProductIdentification {V : Type*} [AddCommGroup V] [Module K V]
    (ab : a < b) (projection : RiemannScalar K a b →ₗ[K] V)
    {B : V → V → K} (laws : definition_10_1_6 B)
    (preserves : ∀ f g, B (projection f) (projection g) = riemannProduct f g)
    (f g : RiemannScalar K a b) :
    projection f = projection g ↔ f.val =ᵐ[volume.restrict (Icc a b)] g.val := by
  rw [← sub_eq_zero, ← map_sub, ← laws.nondegenerate, preserves,
    riemannDiagonalZero ab, ← Submodule.Quotient.eq, sameClass_iff_aeEq]

-- Sufficiency. Replacing both representatives changes the integrand
-- only on the union of their two exceptional sets.
def classProduct (ab : a < b) : RiemannQuotient K a b → RiemannQuotient K a b → K :=
  Quotient.lift₂ riemannProduct (by
    intro f g f' g' first second
    have left := (sameClass_iff_aeEq f f').mp (Quotient.sound first)
    have right := (sameClass_iff_aeEq g g').mp (Quotient.sound second)
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ab.le]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self left,
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self right] with t hf hg
    simp only [hf,hg])

private theorem classProductAxioms (K : Type) [RCLike K] (ab : a < b) :
    definition_10_1_6 (classProduct (K := K) ab) := by
  refine ⟨⟨fun X Y => ?_, fun c X Y => ?_, fun X Y Z => ?_⟩, fun X => ?_, fun X => ?_⟩
  · refine Submodule.Quotient.induction_on _ X fun f =>
      Submodule.Quotient.induction_on _ Y fun g => ?_
    change riemannProduct f g = conj (riemannProduct g f)
    unfold riemannProduct
    rw [intervalIntegral.integral_of_le ab.le, intervalIntegral.integral_of_le ab.le,
      ← integral_conj]
    simp only [map_mul, starRingEnd_self_apply, mul_comm]
  · refine Submodule.Quotient.induction_on _ X fun f =>
      Submodule.Quotient.induction_on _ Y fun g => ?_
    change (∫ t in a..b, c * f.val t * conj (g.val t)) = c * riemannProduct f g
    simp only [riemannProduct, mul_assoc, intervalIntegral.integral_const_mul]
  · refine Submodule.Quotient.induction_on _ X fun f =>
      Submodule.Quotient.induction_on _ Y fun g =>
      Submodule.Quotient.induction_on _ Z fun h => ?_
    change (∫ t in a..b, (f.val t + g.val t) * conj (h.val t)) =
      riemannProduct f h + riemannProduct g h
    unfold riemannProduct
    rw [← intervalIntegral.integral_add (productIntervalIntegrable ab f h)
      (productIntervalIntegrable ab g h)]
    simp only [add_mul]
  · refine Submodule.Quotient.induction_on _ X fun f => ?_
    change 0 ≤ RCLike.re (riemannProduct f f)
    rw [riemannDiagonal ab, RCLike.ofReal_re]
    exact sq_nonneg _
  refine Submodule.Quotient.induction_on _ X fun f => ?_
  rw [Submodule.Quotient.mk_eq_zero]
  exact riemannDiagonalZero ab f

theorem exercise_10_1_5_c (K : Type) [RCLike K] (ab : a < b) :
    (∀ f g : RiemannScalar K a b,
      (Submodule.Quotient.mk f : RiemannQuotient K a b) = Submodule.Quotient.mk g ↔
        f.val =ᵐ[volume.restrict (Icc a b)] g.val) ∧
    definition_10_1_6 (classProduct (K := K) ab) :=
  ⟨sameClass_iff_aeEq, classProductAxioms K ab⟩

abbrev QuotientRiemannProduct := @exercise_10_1_5_c

end
end Zorich.MathematicalAnalysis2.Chapter10
