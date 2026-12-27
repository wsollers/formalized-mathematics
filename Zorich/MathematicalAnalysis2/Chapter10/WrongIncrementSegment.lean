import Zorich.MathematicalAnalysis2.Chapter10.LagrangianRemainder
import Zorich.MathematicalAnalysis2.Chapter10.DirectionalIncrementBound
import Zorich.MathematicalAnalysis2.Chapter10.SecondDifferential
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set DifferentialTarget

-- PDF 107:43–47. Test the last maximum with L(u) = (u¹)².
-- Its derivative is a continuous scalar multiple of projection.
private def timeProjection : continuousLinearSubspace ℝ LagrangianPoint ℝ :=
  ⟨{ toFun := fun u => u 0
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl }, PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0⟩

private def timeSquare (u : LagrangianPoint) := (u 0) ^ 2

private theorem timeSquareDerivative (u : LagrangianPoint) :
    ∃ d : definition_10_3_1 univ timeSquare u ℝ,
      differentialAt d = (2 * u 0) • timeProjection := by
  let s := timeProjection.val u
  have slope : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
  have expansion : formula_10_31 univ (fun t : ℝ => t ^ 2) s (velocityOperator (2 * s))
      (fun t => (s + t) ^ 2 - s ^ 2 - t • (2 * s)) :=
    ⟨fun _ _ => (add_sub_cancel _ _).symm,
      (hasDerivAt_iff_isLittleO_nhds_zero.mp slope).mono nhdsWithin_le_nhds⟩
  obtain ⟨second, derivative⟩ := differentialOfExpansion (by simp) expansion
  obtain ⟨first, linear⟩ := example_10_3_2 timeProjection u
  have maps : MapsTo timeProjection.val univ univ := fun _ _ => mem_univ _
  obtain ⟨d, chain⟩ := p080_l10 isOpen_univ isOpen_univ maps (mem_univ u) first second
  refine ⟨d, chain.trans ?_⟩
  rw [derivative, linear]
  exact Subtype.ext (LinearMap.ext fun v => mul_comm (v 0) (2 * s))

private theorem timeSquareSmooth : definition_10_4_1 ℝ univ timeSquare := by
  let d : differentiableOnOpenSet ℝ univ timeSquare :=
    ⟨isOpen_univ, fun u _ => (timeSquareDerivative u).choose⟩
  have value : formula_10_51 d = fun u => (2 * u.val 0) • timeProjection := by
    funext u
    obtain ⟨existsDerivative, result⟩ := timeSquareDerivative u
    exact ((proposition_10_3_1 existsDerivative).unique (derivativeMapping_at d u)
      (differentialAt_spec existsDerivative)).trans result
  refine ⟨d, ?_⟩
  rw [value]
  exact (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp
    continuous_subtype_val)).smul continuous_const

-- At u = 0 the printed u+θu stays at the origin regardless of
-- the increment. All its partial changes vanish, even though
-- the actual Taylor remainder on the first unit vector is one.
theorem formula_10_77_obstruction :
    ∃ L : LagrangianPoint → ℝ, definition_10_4_1 ℝ univ L ∧
      ∃ u Δ : LagrangianPoint,
        |L (u + Δ) - L u - ∑ i, lagrangianPartial L u i * Δ i| = 1 ∧
        ∀ θ ∈ Icc (0 : ℝ) 1, ∀ i, 3 * partialChange L u u θ i * ‖Δ.ofLp‖ = 0 ∧
          ¬ gradientChangeSup L u Δ * ENNReal.ofReal ‖Δ‖ ≤
            ENNReal.ofReal (3 * partialChange L u u θ i * ‖Δ.ofLp‖) := by
  let Δ : LagrangianPoint := WithLp.toLp 2 ![1, 0, 0]
  have remainder : |timeSquare (0 + Δ) - timeSquare 0 -
      ∑ i, lagrangianPartial timeSquare 0 i * Δ i| = 1 := by
    obtain ⟨d, _⟩ := timeSquareSmooth
    obtain ⟨_, derivative⟩ := timeSquareDerivative 0
    rw [← lagrangianDerivative_apply d, derivative]
    norm_num [timeSquare, Δ]
  have estimate := (formula_10_77_corrected timeSquareSmooth 0 Δ).1
  rw [remainder] at estimate
  refine ⟨timeSquare, timeSquareSmooth, 0, Δ, remainder, fun θ _ i => ?_⟩
  have vanishes : 3 * partialChange timeSquare 0 0 θ i * ‖Δ.ofLp‖ = 0 := by
    simp [partialChange]
  refine ⟨vanishes, fun incorrect => ?_⟩
  rw [vanishes] at incorrect
  have impossible := estimate.trans incorrect
  norm_num at impossible

abbrev IncorrectSegmentCounterexample := formula_10_77_obstruction

end
end Zorich.MathematicalAnalysis2.Chapter10
