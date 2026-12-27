import Zorich.MathematicalAnalysis2.Chapter10.DirectionalIncrementBound
import Zorich.MathematicalAnalysis2.Chapter10.InteriorExtrema
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace Zorich.MathematicalAnalysis2.Chapter10.Quartic
noncomputable section
open DifferentialTarget Set

-- PDF 106:8–11. Use the polynomial x⁴+y⁴−2x² from the earlier
-- example on the plane. Derive both differentials here with
-- the chain rule of §10.3, first for f and then for f′.
def polynomial (z : ℝ × ℝ) := z.1 ^ 4 + z.2 ^ 4 - 2 * z.1 ^ 2

def first : continuousLinearSubspace ℝ (ℝ × ℝ) ℝ := ⟨LinearMap.fst ℝ ℝ ℝ, continuous_fst⟩
def second : continuousLinearSubspace ℝ (ℝ × ℝ) ℝ := ⟨LinearMap.snd ℝ ℝ ℝ, continuous_snd⟩

def gradient (z : ℝ × ℝ) : continuousLinearSubspace ℝ (ℝ × ℝ) ℝ :=
  (4 * z.1 ^ 3 - 4 * z.1) • first + (4 * z.2 ^ 3) • second

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem alongCoordinate (p : continuousLinearSubspace ℝ (ℝ × ℝ) ℝ)
    {g : ℝ → Y} {z : ℝ × ℝ} {v : Y} (slope : HasDerivAt g v (p.val z)) :
    ∃ d : definition_10_3_1 univ (g ∘ p.val) z ℝ,
      differentialAt d = composeContinuousLinear (velocityOperator v) p := by
  let s := p.val z
  have expansion : formula_10_31 univ g s (velocityOperator v)
      (fun t => g (s + t) - g s - t • v) :=
    ⟨fun _ _ => (add_sub_cancel _ _).symm,
      (hasDerivAt_iff_isLittleO_nhds_zero.mp slope).mono nhdsWithin_le_nhds⟩
  obtain ⟨outer, value⟩ := differentialOfExpansion (by simp) expansion
  obtain ⟨inner, linear⟩ := example_10_3_2 p z
  obtain ⟨d, chain⟩ := p080_l10 isOpen_univ isOpen_univ (fun _ _ => mem_univ _)
    (mem_univ z) inner outer
  exact ⟨d, by rw [chain, value, linear]⟩

private theorem separateVariables {f : ℝ × ℝ → Y} {g h : ℝ → Y} {z : ℝ × ℝ} {a b : Y}
    (separate : ∀ w, f w = g w.1 + h w.2) (left : HasDerivAt g a z.1)
    (right : HasDerivAt h b z.2) :
    ∃ d : definition_10_3_1 univ f z ℝ,
      ∀ v : ℝ × ℝ, (differentialAt d).val v = v.1 • a + v.2 • b := by
  obtain ⟨dx, vx⟩ := alongCoordinate first (z := z) left
  obtain ⟨dy, vy⟩ := alongCoordinate second (z := z) right
  have split : f = (1 : ℝ) • (g ∘ first.val) + (1 : ℝ) • (h ∘ second.val) := by
    rw [one_smul, one_smul]
    exact funext separate
  rw [split]
  obtain ⟨d, formula⟩ := p080_l03 isOpen_univ (mem_univ z) dx dy 1 1
  refine ⟨d, fun v => ?_⟩
  rw [formula, one_smul ℝ (differentialAt dx), one_smul ℝ (differentialAt dy), vx, vy]
  rfl

theorem polynomialDerivative (z : ℝ × ℝ) :
    ∃ d : definition_10_3_1 univ polynomial z ℝ, differentialAt d = gradient z := by
  have left : HasDerivAt (fun t : ℝ => t ^ 4 - 2 * t ^ 2) (4 * z.1 ^ 3 - 4 * z.1) z.1 := by
    have derivative := HasDerivAt.sub (hasDerivAt_pow 4 z.1) ((hasDerivAt_pow 2 z.1).const_mul 2)
    norm_num at derivative
    rw [show 4 * z.1 = 2 * (2 * z.1) by ring]
    exact derivative
  have right : HasDerivAt (fun t : ℝ => t ^ 4) (4 * z.2 ^ 3) z.2 := by
    simpa using hasDerivAt_pow 4 z.2
  obtain ⟨d, value⟩ := separateVariables (f := polynomial) (z := z)
    (fun w => by unfold polynomial; ring) left right
  refine ⟨d, Subtype.ext (LinearMap.ext fun v => ?_)⟩
  rw [value]
  change v.1 * _ + v.2 * _ =
    (4 * z.1 ^ 3 - 4 * z.1) * v.1 + (4 * z.2 ^ 3) * v.2
  ring

theorem gradientDerivative :
    ∃ d : definition_10_3_1 univ gradient 0 ℝ,
      ∀ v : ℝ × ℝ, ((differentialAt d).val v).val v = -4 * v.1 ^ 2 := by
  have left : HasDerivAt (fun t : ℝ => 4 * t ^ 3 - 4 * t) (-4) 0 := by
    have derivative := HasDerivAt.sub ((hasDerivAt_pow 3 (0 : ℝ)).const_mul 4)
      ((hasDerivAt_id' (0 : ℝ)).const_mul 4)
    norm_num at derivative
    exact derivative
  have right : HasDerivAt (fun t : ℝ => 4 * t ^ 3) 0 0 := by
    simpa using (hasDerivAt_pow 3 (0 : ℝ)).const_mul 4
  obtain ⟨d, value⟩ := separateVariables (f := gradient) (z := 0) (fun _ => rfl)
    (left.smul_const first) (right.smul_const second)
  refine ⟨d, fun v => ?_⟩
  rw [value]
  change v.1 * (-4 * v.1) + v.2 * (0 * v.2) = _
  ring

end
end Zorich.MathematicalAnalysis2.Chapter10.Quartic
