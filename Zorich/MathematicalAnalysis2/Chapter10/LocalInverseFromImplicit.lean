import Zorich.MathematicalAnalysis2.Chapter10.ImplicitFunctionSmoothness

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Metric Filter Topology

universe u
variable {K : Type*} [RCLike K] {X Y : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {G : Set Y} {g : Y → X} {D : Y → Y →L[K] X} {y₀ : Y}

-- For F(x,y) = g(y) − x the two partials are −I and g′(y).
def inverseEquationDerivative (D : Y → Y →L[K] X) (p : X × Y) : X × Y →L[K] X :=
  (D p.2).comp (ContinuousLinearMap.snd K X Y) - ContinuousLinearMap.fst K X Y

theorem verticalInverseEquation (D : Y → Y →L[K] X) (p : X × Y) :
    secondPartialOperator (inverseEquationDerivative D p) = D p.2 := by
  apply ContinuousLinearMap.ext
  intro k
  change D p.2 k - 0 = _
  exact sub_zero _

theorem implicitDerivativeOfInverseEquation (D : Y → Y →L[K] X) (p : X × Y) :
    implicitDifferential (inverseEquationDerivative D p) = operatorInverse (D p.2) := by
  unfold implicitDifferential
  rw [verticalInverseEquation]
  apply ContinuousLinearMap.ext
  intro h
  change -(operatorInverse (D p.2) (D p.2 0 - h)) = _
  rw [map_zero, zero_sub, map_neg, neg_neg]

-- Only the y radius has to be chosen to stay in the domain of g.
theorem inverseEquationData {r : ℝ} (radius : 0 < r) (inside : ball y₀ r ⊆ G)
    (derivatives : ∀ y ∈ G, definition_10_3_2 G g y (textbookOperator (D y)))
    (continuous : ContinuousAt D y₀) (regular : D y₀ ∈ invertibleOperators K Y X) :
    ImplicitHypotheses (g y₀,y₀) 1 r (fun z => g z.2 - z.1) (inverseEquationDerivative D) := by
  let W := implicitRectangle (g y₀,y₀) 1 r
  have domain : IsOpen W := isOpen_ball.prod isOpen_ball
  have tangent (z : X × Y) (member : z ∈ W) :
      HasFDerivAt (fun q => g q.2 - q.1) (inverseEquationDerivative D z) z :=
    ((operatorDerivativeOfExpansion (derivatives z.2 (inside member.2))).comp z
      (ContinuousLinearMap.snd K X Y).hasFDerivAt).sub (ContinuousLinearMap.fst K X Y).hasFDerivAt
  refine ⟨zero_lt_one, radius, sub_self _,
    (tangent _ ⟨mem_ball_self zero_lt_one, mem_ball_self radius⟩).continuousAt,
    ?_, ?_, ?_⟩
  · intro z hz
    exact ⟨domain.interior_eq.symm ▸ hz,
      fun h => g (z+h).2 - (z+h).1 - (g z.2 - z.1) - inverseEquationDerivative D z h,
      fun _ _ => (add_sub_cancel _ _).symm,
      (hasFDerivAt_iff_isLittleO_nhds_zero.mp (tangent z hz)).mono nhdsWithin_le_nhds⟩
  · exact ((continuous.comp (f := Prod.snd) continuousAt_snd).clm_comp
      continuousAt_const).sub continuousAt_const
  · rw [verticalInverseEquation]
    exact regular

variable [CompleteSpace Y]

-- PDF 122:22–35. The implicit graph gives a local right inverse.
-- To get a bijection cut its y neighborhood down to the preimage
-- of a small x ball. Uniqueness on the graph gives the left inverse.
theorem exercise_10_7_5_a (around : G ∈ 𝓝 y₀)
    (derivatives : ∀ y ∈ G, definition_10_3_2 G g y (textbookOperator (D y)))
    (continuous : ContinuousAt D y₀) (regular : D y₀ ∈ invertibleOperators K Y X) :
    ∃ V ∈ 𝓝 y₀, IsOpen V ∧ V ⊆ G ∧ ∃ U ∈ 𝓝 (g y₀), IsOpen U ∧
      ∃ f : X → Y, BijOn g V U ∧ MapsTo f U V ∧ InvOn f g V U ∧ ContinuousOn f U ∧
        definition_10_3_2 U f (g y₀) (textbookOperator (operatorInverse (D y₀))) := by
  obtain ⟨r, positive, inside⟩ := Metric.mem_nhds_iff.mp around
  let p := (g y₀,y₀)
  let W := implicitRectangle p 1 r
  let F := fun z : X × Y => g z.2 - z.1
  have data := inverseEquationData positive inside derivatives continuous regular
  obtain ⟨A, first, B, second, f, maps, subset, graph, value, atCenter⟩ := theorem_10_7 data
  have onBox : ContinuousOn F W := fun z hz =>
    (operatorDerivativeOfExpansion (data.derivative z hz)).continuousAt.continuousWithinAt
  -- Continuity near x₀ uses the fixed point estimate. We have
  -- continuity of g′ at y₀ alone, so Extension 1 would ask too much.
  obtain ⟨s, radius, smaller, branch⟩ :=
    implicitContinuousOnSmallBall data first maps subset graph value atCenter onBox
  have into : B ∈ 𝓝 (f (g y₀)) := by rw [← show y₀ = f (g y₀) from value]; exact second
  obtain ⟨d, width, range⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds (g y₀) radius)
      (atCenter.preimage_mem_nhds (interior_mem_nhds.mpr into)))
  let U := ball (g y₀) d
  let V := interior B ∩ g ⁻¹' U
  have near : U ∈ 𝓝 (g y₀) := ball_mem_nhds _ width
  have included : V ⊆ G := by
    intro y hy
    have h : (g y₀,y) ∈ W := subset ⟨mem_of_mem_nhds first, interior_subset hy.1⟩
    exact inside h.2
  have atPoint := (operatorDerivativeOfExpansion (derivatives _ (mem_of_mem_nhds around))).continuousAt
  have nearV : V ∈ 𝓝 y₀ :=
    inter_mem (interior_mem_nhds.mpr second) (atPoint.preimage_mem_nhds near)
  have openV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have localContinuity := (operatorDerivativeOfExpansion (derivatives _ (included hy))).continuousAt
    exact inter_mem (isOpen_interior.mem_nhds hy.1)
      (localContinuity.preimage_mem_nhds (isOpen_ball.mem_nhds hy.2))
  have right (x : X) (hx : x ∈ U) : g (f x) = x := by
    have member := smaller (range hx).1
    exact sub_eq_zero.mp ((graph x member (f x) (maps member)).mpr rfl)
  have inverse : InvOn f g V U := by
    refine ⟨?_, fun x hx => right x hx⟩
    intro y hy
    exact ((graph (g y) (smaller (range hy.2).1) y (interior_subset hy.1)).mp
      (sub_self (g y))).symm
  have forward : MapsTo g V U := fun _ hy => hy.2
  have backward : MapsTo f U V := fun x hx => ⟨(range hx).2, by
    change g (f x) ∈ U
    rwa [right x hx]⟩
  refine ⟨V, nearV, openV, included, U, near, isOpen_ball, f,
    inverse.bijOn forward backward, backward, inverse, branch.mono (fun _ hx => (range hx).1), ?_⟩
  have tangent : HasFDerivAt f (implicitDifferential (inverseEquationDerivative D p)) (g y₀) :=
    operatorDerivativeOfExpansion (extension_10_7_2 data first maps subset graph value atCenter)
  rw [implicitDerivativeOfInverseEquation] at tangent
  exact ⟨mem_interior_iff_mem_nhds.mpr near,
    fun h => f (g y₀+h) - f (g y₀) - operatorInverse (D y₀) h,
    fun _ _ => (add_sub_cancel _ _).symm,
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp tangent).mono nhdsWithin_le_nhds⟩

abbrev InverseFunctionFromImplicitTheorem := @exercise_10_7_5_a

end
end Zorich.MathematicalAnalysis2.Chapter10
