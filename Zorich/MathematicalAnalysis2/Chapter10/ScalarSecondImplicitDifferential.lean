import Zorich.MathematicalAnalysis2.Chapter10.CompactImplicitDifferential
import Mathlib.Tactic.FieldSimp

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology

-- A linear map on the real line acts by multiplication by its entry.
theorem scalarOperatorValue (B : ℝ →L[ℝ] ℝ) (u : ℝ) : B u = B 1 * u := by
  simpa only [smul_eq_mul, mul_one, mul_comm] using B.map_smul u (1 : ℝ)

theorem scalarOperatorInverse {B : ℝ →L[ℝ] ℝ}
    (regular : B ∈ invertibleOperators ℝ ℝ ℝ) :
    B 1 ≠ 0 ∧ ∀ t, operatorInverse B t = t / B 1 := by
  obtain ⟨left, right⟩ := operatorInverse_spec regular
  have nonzero : B 1 ≠ 0 := by
    intro zero
    exact one_ne_zero (left.injective (zero.trans (map_zero B).symm))
  refine ⟨nonzero, ?_⟩
  intro t
  rw [eq_div_iff nonzero, mul_comm, ← scalarOperatorValue]
  exact right t

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

-- PDF 121:30–37. In (10.102) the second partial is now a number b.
-- Keep h₁ fixed in the first partial while the graph moves along h₂.
-- Both occurrences of the inverse divide by b, so the common
-- denominator is b².
theorem formula_10_106 {f : X → ℝ} {x : X} {D : X × ℝ → (X × ℝ) →L[ℝ] ℝ}
    (first : ∀ᶠ t in 𝓝 x, HasFDerivAt f (implicitDifferential (D (t,f t))) t)
    (second : DifferentiableAt ℝ D (x,f x))
    (regular : secondPartialOperator (D (x,f x)) ∈ invertibleOperators ℝ ℝ ℝ) :
    let A := D (x,f x)
    let b := secondPartialOperator A 1
    let L := fderiv ℝ f x
    let H := fderiv ℝ D (x,f x)
    let xx := firstPartialOperator (variationOfFirstPartial H)
    let xy := secondPartialOperator (variationOfFirstPartial H)
    let yx := firstPartialOperator (variationOfSecondPartial H)
    let yy := secondPartialOperator (variationOfSecondPartial H)
    ∀ h₁ h₂ : X, fderiv ℝ (fderiv ℝ f) x h₂ h₁ =
      -(((xx + xy.comp L).flip h₁ h₂ * b -
        (yx + yy.comp L) h₂ 1 * firstPartialOperator A h₁) / b ^ 2) := by
  intro A b L H xx xy yx yy h₁ h₂
  obtain ⟨nonzero, inverse⟩ := scalarOperatorInverse regular
  have compact := formula_10_102_corrected first second regular h₁ h₂
  rw [compact, inverse, inverse, scalarOperatorValue ((yx + yy.comp L) h₂)]
  change ((yx + yy.comp L) h₂ 1 * (firstPartialOperator A h₁ / b) -
    (xx + xy.comp L).flip h₁ h₂) / b = _
  have valid : b ≠ 0 := nonzero
  field_simp
  ring

abbrev ScalarImplicitSecondDifferential := @formula_10_106

end
end Zorich.MathematicalAnalysis2.Chapter10
