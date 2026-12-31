import Zorich.MathematicalAnalysis2.Chapter10.RegularLevelMultipliers
import Zorich.MathematicalAnalysis2.Chapter10.KernelFactorizationObstruction

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace SquaredCoordinate

abbrev Plane := ℝ × ℝ
def objective (p : Plane) : ℝ := p.1 + p.2 * p.2
def equation (p : Plane) : ℝ := p.1 * p.1
def axis : ℝ →L[ℝ] Plane := ContinuousLinearMap.inr ℝ ℝ ℝ
def first : Plane →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
def second : Plane →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ

-- The zero set is a smooth line. It is the graph t ↦ (0,t),
-- with a smooth inverse coordinate given by projection.
theorem level (p : Plane) : equation p = 0 ↔ p = axis (second p) := by
  change p.1 * p.1 = 0 ↔ p = (0,p.2)
  simp [Prod.ext_iff]

theorem minimum : IsMinOn objective {p | equation p = 0} 0 := by
  intro p hp
  rw [(level p).mp hp]
  change (0 : ℝ) + 0*0 ≤ 0 + second p * second p
  simpa using mul_self_nonneg (second p)

theorem derivatives :
    fderiv ℝ objective 0 = first ∧ fderiv ℝ equation 0 = 0 := by
  have square (L : Plane →L[ℝ] ℝ) : HasFDerivAt (fun p => L p * L p) (0 : Plane →L[ℝ] ℝ) 0 := by
    simpa [Pi.mul_def] using (L.hasFDerivAt (x := 0)).mul L.hasFDerivAt
  have tangent : HasFDerivAt objective (first + 0) 0 := first.hasFDerivAt.add (square second)
  exact ⟨by rw [tangent.fderiv, add_zero], (square first).fderiv⟩

end SquaredCoordinate

open SquaredCoordinate

-- PDF 123:11–15. Smoothness of the level set alone does not
-- guarantee the multiplier identity for every defining equation.
theorem exercise_10_7_6_c_obstruction :
    ContDiff ℝ ∞ objective ∧ ContDiff ℝ ∞ equation ∧ equation 0 = 0 ∧
      (∀ p, equation p = 0 ↔ p = axis (second p)) ∧
      (∀ t, second (axis t) = t) ∧
      IsLocalExtrOn objective {p | equation p = 0} 0 ∧
      ¬ ∃ L : ℝ →L[ℝ] ℝ, fderiv ℝ objective 0 = L.comp (fderiv ℝ equation 0) := by
  refine ⟨by unfold objective; fun_prop, by unfold equation; fun_prop, by simp [equation],
    level, fun _ => rfl, Or.inl minimum.localize, ?_⟩
  rintro ⟨L, factor⟩
  rw [derivatives.1, derivatives.2] at factor
  have impossible := DFunLike.congr_fun factor ((1,0) : Plane)
  change (1 : ℝ) = L 0 at impossible
  exact one_ne_zero (impossible.trans (map_zero L))

-- There is a distinct continuity issue from part (a). For these
-- linear maps every vector of the kernel is a tangent vector.
-- Nevertheless a continuous multiplier still need not exist.
theorem linearLevelWithoutContinuousMultiplier :
    ∃ (g : EndpointFactor.Curves →L[ℝ] EndpointFactor.Curves)
      (f : EndpointFactor.Curves →L[ℝ] ℝ),
      (∀ h, g h = 0 → surfaceTangent {z | g z = 0} 0 h) ∧
      IsLocalExtrOn f {z | g z = 0} 0 ∧
      ¬ ∃ L : EndpointFactor.Curves →L[ℝ] ℝ,
        fderiv ℝ f 0 = L.comp (fderiv ℝ g 0) := by
  obtain ⟨g, f, inclusion, obstruction⟩ := exercise_10_7_6_a_obstruction
  refine ⟨g, f, ?_, ?_, ?_⟩
  · intro h kernel
    refine ⟨fun t : ℝ => t • h, zero_smul _ _, ?_, ?_⟩
    · filter_upwards with t
      rw [map_smul, kernel, smul_zero]
    · simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const h
  · have minimum : IsMinOn f {z | g z = 0} 0 := by
      intro z hz
      have zero : f z = 0 := inclusion.le hz
      exact (map_zero f).le.trans zero.ge
    exact Or.inl minimum.localize
  · rw [f.hasFDerivAt.fderiv, g.hasFDerivAt.fderiv]
    exact obstruction

abbrev SingularConstraintCanPreventMultiplier := exercise_10_7_6_c_obstruction

end
end Zorich.MathematicalAnalysis2.Chapter10
