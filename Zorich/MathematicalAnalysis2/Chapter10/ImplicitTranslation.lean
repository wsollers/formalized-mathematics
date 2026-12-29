import Zorich.MathematicalAnalysis2.Chapter10.ImplicitFunctionData

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Metric Filter Topology

variable {K : Type*} [RCLike K] {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  [NormedAddCommGroup Z] [NormedSpace K Z]

variable {p : X × Y} {α β : ℝ} {F : X × Y → Z} {D : X × Y → (X × Y) →L[K] Z}

-- PDF 114:25–30. Use translated neighborhoods of the two
-- coordinates. Subtract q₂ from the dependent variable only
-- after evaluating f at the old argument q₁ + x.
theorem ImplicitGraph.translated (graph : ImplicitGraph p α β F) (q : X × Y) :
    ImplicitGraph (p - q) α β (translateImplicit q F) := by
  obtain ⟨U, first, V, second, f, maps, subset, zeros, value, continuous⟩ := graph
  let addX := fun x => q.1 + x
  let addY := fun y => q.2 + y
  have xCenter : addX (p - q).1 = p.1 := by simp [addX]
  have yCenter : addY (p - q).2 = p.2 := by simp [addY]
  have cx : ContinuousAt addX (p - q).1 := continuousAt_const.add continuousAt_id
  have cy : ContinuousAt addY (p - q).2 := continuousAt_const.add continuousAt_id
  have translatedX : addX ⁻¹' U ∈ 𝓝 (p - q).1 :=
    cx.preimage_mem_nhds (by rw [xCenter]; exact first)
  have translatedY : addY ⁻¹' V ∈ 𝓝 (p - q).2 :=
    cy.preimage_mem_nhds (by rw [yCenter]; exact second)
  refine ⟨_, translatedX, _, translatedY, fun x => f (addX x) - q.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    change q.2 + (f (addX x) - q.2) ∈ V
    simpa using (show f (addX x) ∈ V from maps hx)
  · intro z hz
    apply (implicitRectangleTranslated q z).mpr
    exact subset ⟨hz.1, hz.2⟩
  · intro x hx y hy
    change F (addX x, addY y) = 0 ↔ y = f (addX x) - q.2
    rw [zeros (addX x) hx (addY y) hy, eq_sub_iff_add_eq, add_comm y]
  · dsimp only
    rw [xCenter, ← value]
    rfl
  · have regular : ContinuousAt f (addX (p - q).1) := by rw [xCenter]; exact continuous
    exact (regular.comp cx).sub continuousAt_const

-- Step 1° of the general implicit function theorem. The
-- reduction does not yet use completeness of Y, which enters
-- when the closed ball is used for the fixed-point argument.
theorem p114_l25 (data : ImplicitHypotheses p α β F D) :
    ImplicitHypotheses 0 α β (translateImplicit p F) (translateImplicit p D) ∧
    (ImplicitGraph 0 α β (translateImplicit p F) ↔ ImplicitGraph p α β F) := by
  refine ⟨by simpa only [sub_self] using data.translated p, ?_⟩
  constructor
  · intro centered
    have restore : translateImplicit (-p) (translateImplicit p F) = F := by
      funext z
      simp [translateImplicit]
    simpa only [restore, zero_sub, neg_neg] using centered.translated (-p)
  intro graph
  simpa only [sub_self] using graph.translated p

abbrev ImplicitFunctionReductionToTheOrigin := @p114_l25

end
end Zorich.MathematicalAnalysis2.Chapter10
