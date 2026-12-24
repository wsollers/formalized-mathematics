import Zorich.MathematicalAnalysis2.Chapter10.ContinuousTransformations
import Mathlib.Data.ENNReal.Inv

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open scoped ENNReal

variable {K : Type*} [RCLike K] {n : ℕ} {X : Fin n → Type*} {Y : Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
  [NormedAddCommGroup Y] [NormedSpace K Y]

-- PDF 74:35–37. Proposition 1 makes the extended norm finite
-- on the continuous maps, so its real value loses no information.
theorem continuousNormFinite (A : p074_l22 K X Y) :
    definition_10_2_3 A.val < ∞ :=
  ((proposition_10_2_1 A.val).out 2 0).mp A.property

def continuousTransformationNorm (A : p074_l22 K X Y) : ℝ :=
  (definition_10_2_3 A.val).toReal

-- Multiplying the transformation by c multiplies every ratio
-- by ‖c‖. Take the common nonnegative factor outside the supremum.
private theorem scaledTransformationNorm (c : K) (A : multilinearTransformations K X Y) :
    definition_10_2_3 (c • A) = ENNReal.ofReal ‖c‖ * definition_10_2_3 A := by
  have scale (x : ∀ i, X i) : (c • A) x = c • A x := (p074_l14 A A c x).2
  unfold definition_10_2_3
  simp only [scale, norm_smul, mul_div_assoc,
    ENNReal.ofReal_mul (norm_nonneg _), ENNReal.mul_iSup]

-- Bound the ratio of the sum by the sum of two ratios, each
-- of which is bounded by its own supremum.
private theorem transformationNormTriangle (A B : multilinearTransformations K X Y) :
    definition_10_2_3 (A + B) ≤ definition_10_2_3 A + definition_10_2_3 B := by
  apply (formula_10_24 (A + B)).2
  rintro _ ⟨x, nonzero, rfl⟩
  have positive : 0 < ∏ i, ‖x i‖ :=
    Finset.prod_pos fun i _ => norm_pos_iff.mpr (nonzero i)
  rw [(p074_l14 A B 1 x).1]
  refine (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (norm_add_le (A x) (B x)) positive.le)).trans ?_
  rw [add_div, ENNReal.ofReal_add (div_nonneg (norm_nonneg _) positive.le)
    (div_nonneg (norm_nonneg _) positive.le)]
  exact add_le_add ((formula_10_24 A).1 ⟨x, nonzero, rfl⟩)
    ((formula_10_24 B).1 ⟨x, nonzero, rfl⟩)

-- PDF 74:31–78, Proposition 2. Use exactly the three norm axioms
-- from §10.1.2 on the vector space of continuous transformations.
theorem proposition_10_2_2 :
    definition_10_1_1 K (continuousTransformationNorm (X := X) (Y := Y) (K := K)) := by
  constructor
  · intro A
    constructor
    · intro zero
      apply Subtype.ext
      apply MultilinearMap.ext
      intro x
      have estimate := formula_10_27 A.val (continuousNormFinite A) x
      change ‖A.val x‖ ≤ continuousTransformationNorm A * ∏ i, ‖x i‖ at estimate
      rw [zero, zero_mul] at estimate
      exact norm_eq_zero.mp (le_antisymm estimate (norm_nonneg _))
    rintro rfl
    change (definition_10_2_3 (0 : multilinearTransformations K X Y)).toReal = 0
    simp [definition_10_2_3]
  · intro c A
    change (definition_10_2_3 (c • A.val)).toReal = ‖c‖ * (definition_10_2_3 A.val).toReal
    rw [scaledTransformationNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)]
  intro A B
  have first := (continuousNormFinite A).ne
  have second := (continuousNormFinite B).ne
  have triangle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨first, second⟩)
    (transformationNormTriangle A.val B.val)
  rw [ENNReal.toReal_add first second] at triangle
  exact triangle

abbrev NormOnContinuousTransformations := @proposition_10_2_2

end
end Zorich.MathematicalAnalysis2.Chapter10
