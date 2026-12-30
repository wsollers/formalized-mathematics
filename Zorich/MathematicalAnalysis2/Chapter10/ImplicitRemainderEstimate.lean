import Zorich.MathematicalAnalysis2.Chapter10.ImplicitFunctionTheorem

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Metric Topology

variable {K : Type*} [RCLike K] {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  [NormedAddCommGroup Z] [NormedSpace K Z]

-- Formula (10.100) uses the restrictions of the total differential
-- to the two coordinate axes.
def firstPartialOperator (A : (X × Y) →L[K] Z) : X →L[K] Z :=
  A.comp (ContinuousLinearMap.inl K X Y)

def implicitDifferential (A : (X × Y) →L[K] Z) : X →L[K] Y :=
  -((operatorInverse (secondPartialOperator A)).comp (firstPartialOperator A))

-- PDF 117:9–23. On the zero graph the increment of F is zero.
-- Applying the inverse of the second partial to the expansion
-- gives the error in the proposed differential, up to sign.
theorem implicitRemainderBound {A : (X × Y) →L[K] Z}
    (regular : secondPartialOperator A ∈ invertibleOperators K Y Z)
    (h : X) (k : Y) (R : Z) (expansion : 0 = A (h,k) + R)
    {η : ℝ} (error : ‖R‖ ≤ η * (‖h‖ + ‖k‖)) :
    ‖k - implicitDifferential A h‖ ≤
      ‖operatorInverse (secondPartialOperator A)‖ * η * (‖h‖ + ‖k‖) := by
  let B := operatorInverse (secondPartialOperator A)
  have split : A (h,k) = firstPartialOperator A h + secondPartialOperator A k := by
    change A (h,k) = A (h,0) + A (0,k)
    rw [← map_add]
    simp
  have sum : firstPartialOperator A h + secondPartialOperator A k = -R := by
    rw [← split]
    exact eq_neg_of_add_eq_zero_left expansion.symm
  have residual : k - implicitDifferential A h = B (-R) := by
    change k - -B (firstPartialOperator A h) = B (-R)
    rw [← sum, map_add, show B (secondPartialOperator A k) = k from
      (operatorInverse_spec regular).1 k, sub_neg_eq_add, add_comm]
  rw [residual, mul_assoc]
  exact (B.le_opNorm (-R)).trans (mul_le_mul_of_nonneg_left
    (by simpa only [norm_neg] using error) (norm_nonneg B))

-- PDF 117:24–31. Write a = ‖L‖, b = ‖F′ᵧ⁻¹‖. Estimate k by
-- the sum of the error and the norm of Lh, then move the
-- error term on the right to the left before dividing.
theorem absorbImplicitRemainder (L : X →L[K] Y) (h : X) (k : Y) {b η : ℝ}
    (nonnegative : 0 ≤ b * η) (small : b * η < 1)
    (estimate : ‖k - L h‖ ≤ b * η * (‖h‖ + ‖k‖)) :
    ‖k - L h‖ ≤ (‖L‖ + 1) * b / (1 - b * η) * η * ‖h‖ := by
  have triangle : ‖k‖ ≤ ‖k - L h‖ + ‖L‖ * ‖h‖ := by
    have bound := (norm_add_le (k - L h) (L h)).trans
      (add_le_add le_rfl (L.le_opNorm h))
    rwa [sub_add_cancel] at bound
  have combined := estimate.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl triangle) nonnegative)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply (le_div_iff₀ (sub_pos.mpr small)).mpr
  linarith only [combined]

end
end Zorich.MathematicalAnalysis2.Chapter10
