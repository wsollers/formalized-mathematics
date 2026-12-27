import Zorich.MathematicalAnalysis2.Chapter10.AttachedVectors
import Zorich.MathematicalAnalysis2.Chapter10.VariationalFunctional
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

variable {a b A B : ℝ}

-- PDF 108:12–14. At each endpoint the difference of two admissible
-- functions is zero. Adding a multiple of that difference to a
-- third admissible function therefore preserves both conditions.
def fixedEndpointCurves (ordered : a ≤ b) (A B : ℝ) :
    AffineSubspace ℝ (differentiableCurves a b) where
  carrier := {f | f.val.1 ⟨a, left_mem_Icc.mpr ordered⟩ = A ∧
    f.val.1 ⟨b, right_mem_Icc.mpr ordered⟩ = B}
  smul_vsub_vadd_mem' c := by
    intro f g k hf hg hk
    have preserve (x : Icc a b) (C : ℝ)
        (first : f.val.1 x = C) (second : g.val.1 x = C) (third : k.val.1 x = C) :
        (c • (f - g) + k).val.1 x = C := by
      change c * (f.val.1 x - g.val.1 x) + k.val.1 x = C
      rw [first, second, third, sub_self, mul_zero, zero_add]
    exact ⟨preserve _ A hf.1 hg.1 hk.1, preserve _ B hf.2 hg.2 hk.2⟩

-- PDF 108:15–17. Translate the affine space to the origin at f.
-- A displacement h belongs to its direction exactly when h + f
-- has the same two endpoint values as f.
theorem p108_l12 {ordered : a ≤ b} {f : differentiableCurves a b}
    (fixed : f ∈ fixedEndpointCurves ordered A B) (h : differentiableCurves a b) :
    h ∈ (fixedEndpointCurves ordered A B).direction ↔
      curveIntegrand h.val.1 a = 0 ∧ curveIntegrand h.val.1 b = 0 := by
  rw [← AffineSubspace.vadd_mem_iff_mem_direction h fixed,
    curveIntegrandAt _ (left_mem_Icc.mpr ordered),
    curveIntegrandAt _ (right_mem_Icc.mpr ordered)]
  let left : Icc a b := ⟨a, left_mem_Icc.mpr ordered⟩
  let right : Icc a b := ⟨b, right_mem_Icc.mpr ordered⟩
  change (h.val.1 left + f.val.1 left = A ∧ h.val.1 right + f.val.1 right = B) ↔ _
  rw [fixed.1, fixed.2, add_eq_right, add_eq_right]

-- Attaching these displacements at f gives the tangent space
-- used in the restriction of (10.72).
theorem attachedVariationEndpoints {ordered : a ≤ b}
    (f : fixedEndpointCurves ordered A B)
    (v : attachedVectors (fixedEndpointCurves ordered A B).direction f) :
    let h := ((attachVector ℝ (fixedEndpointCurves ordered A B).direction f).symm v).val
    curveIntegrand h.val.1 a = 0 ∧ curveIntegrand h.val.1 b = 0 := by
  exact (p108_l12 f.property _).mp
    ((attachVector ℝ (fixedEndpointCurves ordered A B).direction f).symm v).property

abbrev FixedEndpointTangentCriterion := @p108_l12

end
end Zorich.MathematicalAnalysis2.Chapter10
