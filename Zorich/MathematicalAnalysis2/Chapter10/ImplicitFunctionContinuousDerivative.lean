import Zorich.MathematicalAnalysis2.Chapter10.ImplicitFunctionDerivative
import Zorich.MathematicalAnalysis2.Chapter10.ImplicitFunctionContinuity
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

namespace Zorich.MathematicalAnalysis2.Chapter10
open Set Metric Filter Topology

variable {K : Type*} [RCLike K] {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  [NormedAddCommGroup Z] [NormedSpace K Z]
variable {U : Set X} {f : X → Y}

-- A continuous field of differentials gives Definition 1 of
-- §10.4. The field agrees with (10.51) by uniqueness and the
-- operator distances agree by the one-input norm formula.
theorem continuouslyDifferentiableOfOperatorField {L : X → X →L[K] Y}
    (domain : IsOpen U)
    (field : ∀ x ∈ U, definition_10_3_2 U f x (textbookOperator (L x)))
    (continuous : ContinuousOn L U) : definition_10_4_1 K U f := by
  letI := p093_l09 K X Y
  have differentiable : differentiableOnOpenSet K U f :=
    ⟨domain, fun x hx => ⟨(field x hx).1, _, (field x hx).2⟩⟩
  refine ⟨differentiable, ?_⟩
  have agrees : formula_10_51 differentiable =
      textbookOperator ∘ U.restrict L := by
    funext x
    exact (proposition_10_3_1 (differentiable.2 x x.property)).unique
      (derivativeMapping_at differentiable x) (field x x.property)
  have preserves : Isometry (textbookOperator : (X →L[K] Y) → continuousLinearSubspace K X Y) :=
    Isometry.of_dist_eq fun A B => by
      rw [dist_eq_norm, dist_eq_norm]
      exact textbookOperatorNorm (A - B)
  rw [agrees]
  exact preserves.continuous.comp (continuousOn_iff_continuous_restrict.mp continuous)

variable [CompleteSpace Y] {p : X × Y} {α β : ℝ}
  {F : X × Y → Z} {D : X × Y → (X × Y) →L[K] Z}

-- PDF 117:36–118:18. On a sufficiently small ball the graph
-- lies where both partials are continuous and F′ᵧ is invertible.
-- Apply the calculation of (10.100) at each point of that ball.
theorem extension_10_7_3 (data : ImplicitHypotheses p α β F D)
    {W : Set (X × Y)} (around : W ∈ 𝓝 p)
    (firstPartial : ContinuousOn (fun q => firstPartialOperator (D q)) W)
    (secondPartial : ContinuousOn (fun q => secondPartialOperator (D q)) W)
    {V : Set Y} (first : U ∈ 𝓝 p.1) (second : V ∈ 𝓝 p.2) (maps : MapsTo f U V)
    (subset : U ×ˢ V ⊆ implicitRectangle p α β)
    (graph : ∀ x ∈ U, ∀ y ∈ V, F (x,y) = 0 ↔ y = f x)
    (value : p.2 = f p.1) (atCenter : ContinuousAt f p.1) :
    ∃ r > 0, ball p.1 r ⊆ U ∧ definition_10_4_1 K (ball p.1 r) f ∧
      ∀ x ∈ ball p.1 r, definition_10_3_2 (ball p.1 r) f x (textbookOperator
        (-((operatorInverse (secondPartialOperator (D (x,f x)))).comp
          (firstPartialOperator (D (x,f x)))))) := by
  have box : implicitRectangle p α β ∈ 𝓝 p :=
    (isOpen_ball.prod isOpen_ball).mem_nhds
      ⟨mem_ball_self data.firstRadius, mem_ball_self data.secondRadius⟩
  have continuous : ContinuousOn F (implicitRectangle p α β) := by
    intro q hq
    obtain ⟨interiorPoint, rest⟩ := data.derivative q hq
    exact (p079_l24 (K := K) ⟨interiorPoint, textbookOperator (D q), rest⟩).continuousWithinAt
  have near := extension_10_7_1 data (inter_mem box around) (continuous.mono inter_subset_left)
    (secondPartial.mono inter_subset_right) first second subset graph value atCenter
  have into : Tendsto f (𝓝 p.1) (𝓝 p.2) := by rw [value]; exact atCenter
  have along : Tendsto (fun x => (x,f x)) (𝓝 p.1) (𝓝 p) := tendsto_id.prodMk_nhds into
  have regular := data.secondPartialContinuous.preimage_mem_nhds
    (mem_interior_iff_mem_nhds.mp (interiorOfInvertibleOperators data.invertible))
  have good : ∀ᶠ x in 𝓝 p.1, x ∈ U ∧ ContinuousAt f x ∧ W ∈ 𝓝 (x,f x) ∧
      secondPartialOperator (D (x,f x)) ∈ invertibleOperators K Y Z := by
    filter_upwards [first, near, along (interior_mem_nhds.mpr around), along regular]
      with x member smooth inside invertible
    exact ⟨member, smooth, mem_interior_iff_mem_nhds.mp inside, invertible⟩
  obtain ⟨r, positive, points⟩ := Metric.mem_nhds_iff.mp good
  let L := fun x => implicitDifferential (D (x,f x))
  have zeros (x : X) (hx : x ∈ ball p.1 r) :
      (x,f x) ∈ implicitRectangle p α β ∧ F (x,f x) = 0 := by
    have member := (points hx).1
    exact ⟨subset ⟨member, maps member⟩, (graph x member _ (maps member)).mpr rfl⟩
  have field (x : X) (hx : x ∈ ball p.1 r) :
      definition_10_3_2 (ball p.1 r) f x (textbookOperator (L x)) := by
    obtain ⟨_, smooth, _, invertible⟩ := points hx
    exact implicitDerivativeOfExpansion (isOpen_ball.mem_nhds hx) smooth zeros
      (data.derivative _ (zeros x hx).1) invertible
  refine ⟨r, positive, fun _ hx => (points hx).1,
    continuouslyDifferentiableOfOperatorField isOpen_ball field ?_, field⟩
  -- Inversion is continuous by §10.3 Example 6. Composition
  -- of operators is continuous bilinear, giving continuity of L.
  intro x hx
  obtain ⟨_, smooth, within, invertible⟩ := points hx
  have path : ContinuousAt (fun t => (t,f t)) x := continuousAt_id.prodMk smooth
  have left := (firstPartial.continuousAt within).comp (f := fun t => (t,f t)) path
  have right := (secondPartial.continuousAt within).comp (f := fun t => (t,f t)) path
  obtain ⟨inverse, _⟩ := p085_l16 invertible
  have inverted := (p079_l24 inverse).comp (f := fun t => secondPartialOperator (D (t,f t))) right
  exact (inverted.clm_comp left).neg.continuousWithinAt

abbrev ContinuouslyDifferentiableImplicitFunction := @extension_10_7_3
abbrev formula_10_101 := @extension_10_7_3
abbrev ImplicitDifferentialInNeighborhood := @formula_10_101

end Zorich.MathematicalAnalysis2.Chapter10
