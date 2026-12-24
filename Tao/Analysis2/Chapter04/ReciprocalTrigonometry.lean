import Tao.Analysis2.Chapter04.Tangent

/-! PDF 104, lines 23–25. Complete the four quotient definitions.
The two supplied identities follow by dividing the unit circle
identity by a nonzero squared cosine or sine. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

def secant (x : ℝ) := (Real.cos x)⁻¹
def cosecant (x : ℝ) := (Real.sin x)⁻¹

theorem p104_l23 (x : ℝ) :
    (Real.cos x ≠ 0 →
      tangent x = Real.sin x / Real.cos x ∧ secant x * Real.cos x = 1 ∧
      1 + tangent x ^ 2 = secant x ^ 2) ∧
    (Real.sin x ≠ 0 →
      cotangent x = Real.cos x / Real.sin x ∧ cosecant x * Real.sin x = 1 ∧
      1 + cotangent x ^ 2 = cosecant x ^ 2) := by
  have unitCircle := (theorem_4_7_2_a x).1
  constructor
  · intro cosineNonzero
    refine ⟨rfl,inv_mul_cancel₀ cosineNonzero,?_⟩
    unfold tangent exercise_4_7_8_tan secant
    field_simp
    linarith only [unitCircle]
  intro sineNonzero
  refine ⟨rfl,inv_mul_cancel₀ sineNonzero,?_⟩
  unfold cotangent cosecant
  field_simp
  linarith only [unitCircle]

abbrev ReciprocalTrigonometricIdentities := p104_l23

end

end Tao.Analysis2.Chapter04
