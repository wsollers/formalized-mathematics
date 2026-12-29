import Zorich.MathematicalAnalysis2.Chapter10.BrachistochroneBeyondMaximum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real

-- PDF 113:10–14. At the deepest point of the unit cycloid
-- the depth still determines a unique point on the initial arc.
def deepestPointGraph (x : ℝ) : ℝ :=
  arccos (1 - x) - sin (arccos (1 - x))

theorem unitCycloidDeepest : descentCycloid 1 π = (2,π) := by
  norm_num [descentCycloid]

theorem deepestPointImage :
    descentCycloid 1 '' Icc 0 π = (fun x => (x, deepestPointGraph x)) '' Icc 0 2 := by
  ext point
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨1 - cos t, ⟨sub_nonneg.mpr (cos_le_one t), by linarith [neg_one_le_cos t]⟩, ?_⟩
    simp [descentCycloid, deepestPointGraph, arccos_cos ht.1 ht.2]
  rintro ⟨x, hx, rfl⟩
  refine ⟨arccos (1 - x), ⟨arccos_nonneg _, arccos_le_pi _⟩, ?_⟩
  simp [descentCycloid, deepestPointGraph,
    cos_arccos (by linarith [hx.2] : -1 ≤ 1 - x) (by linarith [hx.1] : 1 - x ≤ 1)]

-- Differentiating y = f(x) from the left at t = π would give
-- 2 = f′(2) · 0. This excludes even a finite one-sided derivative.
theorem deepestPointNoDerivative :
    ¬ DifferentiableWithinAt ℝ deepestPointGraph (Icc 0 2) 2 := by
  intro finite
  let x := fun t : ℝ => 1 - cos t
  have maps : MapsTo x (Icc 0 π) (Icc 0 2) := by
    intro t _
    exact ⟨sub_nonneg.mpr (cos_le_one t), by unfold x; linarith [neg_one_le_cos t]⟩
  have last := right_mem_Icc.mpr pi_pos.le
  have depth : HasDerivAt x 0 π := by
    simpa [x] using (hasDerivAt_cos π).const_sub (1 : ℝ)
  have across : HasDerivAt (fun t : ℝ => t - sin t) 2 π := by
    have tangent := (hasDerivAt_id' π).sub (hasDerivAt_sin π)
    rw [show 1 - cos π = 2 by norm_num] at tangent
    exact tangent
  have atDepth : DifferentiableWithinAt ℝ deepestPointGraph (Icc 0 2) (x π) := by
    rw [show x π = 2 by norm_num [x]]
    exact finite
  have chain := atDepth.hasDerivWithinAt.comp π depth.hasDerivWithinAt maps
  have same : HasDerivWithinAt (fun t : ℝ => t - sin t) 0 (Icc 0 π) π := by
    rw [mul_zero] at chain
    exact chain.congr_of_mem (fun t ht => by
      simp [deepestPointGraph, x, arccos_cos ht.1 ht.2]) last
  have unique := uniqueDiffOn_Icc pi_pos π last
  have impossible := (same.derivWithin unique).symm.trans
    (across.hasDerivWithinAt.derivWithin unique)
  norm_num at impossible

end
end Zorich.MathematicalAnalysis2.Chapter10
