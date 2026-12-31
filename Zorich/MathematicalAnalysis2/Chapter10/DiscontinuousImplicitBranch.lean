import Zorich.MathematicalAnalysis2.Chapter10.ImplicitBranchUniqueness
import Mathlib.Analysis.Calculus.FDeriv.Mul

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Filter Topology Metric

-- Both horizontal lines y = 0 and y = 1 solve the equation.
def twoRootEquation (q : ℝ × ℝ) : ℝ := q.2 - q.2 * q.2

def twoRootDifferential (q : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  let projection := ContinuousLinearMap.snd ℝ ℝ ℝ
  projection - (q.2 • projection + q.2 • projection)

-- The rectangle of radius 2 contains both branches, and the second
-- partial at the origin is the identity on the dependent variable.
theorem twoRootHypotheses :
    ImplicitHypotheses (0,0) 2 2 twoRootEquation twoRootDifferential := by
  refine ⟨by norm_num, by norm_num, by simp [twoRootEquation],
    by unfold twoRootEquation; fun_prop, ?_, ?_, ?_⟩
  · intro q hq
    have projection : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
      hasFDerivAt_snd
    have differential : HasFDerivAt twoRootEquation (twoRootDifferential q) q :=
      projection.sub (projection.mul projection)
    have rectangle : IsOpen (implicitRectangle ((0 : ℝ),(0 : ℝ)) 2 2) :=
      isOpen_ball.prod isOpen_ball
    exact ⟨rectangle.interior_eq.symm ▸ hq,
      fun h => twoRootEquation (q+h) - twoRootEquation q - twoRootDifferential q h,
      fun _ _ => (add_sub_cancel _ _).symm,
      (hasFDerivAt_iff_isLittleO_nhds_zero.mp differential).mono nhdsWithin_le_nhds⟩
  · unfold twoRootDifferential
    fun_prop
  · have identity : secondPartialOperator (twoRootDifferential (0,0)) =
        ContinuousLinearMap.id ℝ ℝ := by
      simp only [twoRootDifferential, zero_smul, add_zero, sub_zero]
      rfl
    rw [identity]
    exact ⟨ContinuousLinearMap.id ℝ ℝ, fun _ => rfl, fun _ => rfl⟩

-- PDF 121:70–71. Jump to the other root at every nonzero parameter.
-- Apply the theorem itself so that the comparison uses its actual branch.
theorem exercise_10_7_1_b :
    let g := fun x : ℝ => if x = 0 then (0 : ℝ) else 1
    ∃ U ∈ 𝓝 (0 : ℝ), ∃ V ∈ 𝓝 (0 : ℝ), ∃ f : ℝ → ℝ,
      MapsTo f U V ∧ U ×ˢ V ⊆ implicitRectangle (0,0) 2 2 ∧
      (∀ x ∈ U, ∀ y ∈ V, twoRootEquation (x,y) = 0 ↔ y = f x) ∧
      0 = f 0 ∧ ContinuousAt f 0 ∧
      0 = g 0 ∧ (∀ x, twoRootEquation (x,g x) = 0) ∧
      ¬ContinuousAt g 0 ∧ ∀ N ∈ 𝓝 (0 : ℝ), ¬EqOn f g N := by
  intro g
  obtain ⟨U, parameters, V, values, f, maps, subset, graph, center, continuous⟩ :=
    theorem_10_7 twoRootHypotheses
  have through : 0 = g 0 := by simp [g]
  have solution (x : ℝ) : twoRootEquation (x,g x) = 0 := by
    unfold g twoRootEquation
    split <;> norm_num
  have different (N : Set ℝ) (near : N ∈ 𝓝 (0 : ℝ)) : ¬EqOn f g N := by
    intro equal
    obtain ⟨r, positive, inside⟩ := Metric.mem_nhds_iff.mp (inter_mem near parameters)
    have member : r / 2 ∈ N ∩ U := by
      apply inside
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos positive)]
      exact half_lt_self positive
    have localRoot : 0 = f (r / 2) :=
      (graph _ member.2 0 (mem_of_mem_nhds values)).mp (by simp [twoRootEquation])
    have other : g (r / 2) = 1 := if_neg (half_pos positive).ne'
    exact zero_ne_one (localRoot.trans ((equal member.1).trans other))
  refine ⟨U, parameters, V, values, f, maps, subset, graph, center, continuous,
    through, solution, ?_, different⟩
  intro atCenter
  obtain ⟨N, near, _, equal⟩ := exercise_10_7_1_a parameters values graph
    univ_mem through (fun x _ => solution x) atCenter.continuousWithinAt
  exact different N near equal

abbrev DiscontinuousBranchNeedNotAgreeLocally := exercise_10_7_1_b

end
end Zorich.MathematicalAnalysis2.Chapter10
