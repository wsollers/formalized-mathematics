import Zorich.MathematicalAnalysis2.Chapter10.ImplicitDifferentialProduct

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology Set Metric

universe u
variable {K : Type*} [RCLike K] {X Y Z : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  [NormedAddCommGroup Z] [NormedSpace K Z] [CompleteSpace Y]

-- Fix h₁ and differentiate f′(x)h₁ in direction h₂. In H the
-- first argument varies the base point and the second is the
-- argument of the operator being differentiated.
def implicitSecondDifferentialFormula (f : X → Y) (x : X)
    (D : X × Y → (X × Y) →L[K] Z) : Prop :=
  let A := D (x,f x)
  let B := operatorInverse (secondPartialOperator A)
  let L := implicitDifferential A
  let H := fderiv K D (x,f x)
  DifferentiableAt K (fderiv K f) x ∧
    ∀ h₁ h₂ : X, let v := B (firstPartialOperator A h₁)
      fderiv K (fderiv K f) x h₂ h₁ =
        B (H (h₂,0) (0,v) + H (0,L h₂) (0,v)) -
        B (H (h₂,0) (h₁,0) + H (0,L h₂) (h₁,0))

-- PDF 118:37–56. Expand each derivative along the graph in
-- its two coordinate directions. The last term varies the first
-- partial along the second axis, so the inner argument is (h₁,0).
theorem p118_l37_corrected {f : X → Y} {x : X} {D : X × Y → (X × Y) →L[K] Z}
    (first : ∀ᶠ t in 𝓝 x, HasFDerivAt f (implicitDifferential (D (t,f t))) t)
    (second : DifferentiableAt K D (x,f x))
    (regular : secondPartialOperator (D (x,f x)) ∈ invertibleOperators K Y Z) :
    implicitSecondDifferentialFormula f x D := by
  obtain ⟨twice, product⟩ := implicitDifferentialProduct first second.hasFDerivAt regular
  refine ⟨twice, ?_⟩
  intro h₁ h₂
  dsimp only
  have split (k : Y) : (h₂,k) = (h₂,(0 : Y)) + ((0 : X),k) := by simp
  rw [product, split (implicitDifferential (D (x,f x)) h₂), map_add]
  rfl

abbrev CorrectedSecondImplicitDifferential := @p118_l37_corrected

-- The hypotheses of the smoothness proposition at order two
-- supply the pointwise hypotheses above on a common ball.
theorem implicitSecondDifferentialOnBall {p : X × Y} {α β : ℝ}
    {F : X × Y → Z} {D : X × Y → (X × Y) →L[K] Z}
    {U : Set X} {V : Set Y} {f : X → Y}
    (data : ImplicitHypotheses p α β F D)
    (first : U ∈ 𝓝 p.1) (maps : MapsTo f U V)
    (subset : U ×ˢ V ⊆ implicitRectangle p α β)
    (graph : ∀ x ∈ U, ∀ y ∈ V, F (x,y) = 0 ↔ y = f x)
    (value : p.2 = f p.1) (atCenter : ContinuousAt f p.1)
    (smooth : continuousOrder K (implicitRectangle p α β) F 2) :
    ∃ r > 0, ball p.1 r ⊆ U ∧ ∀ x ∈ ball p.1 r, implicitSecondDifferentialFormula f x D := by
  have rectangle : IsOpen (implicitRectangle p α β) := isOpen_ball.prod isOpen_ball
  have stages := (continuousOrder_iff_stages rectangle 2).mp smooth
  have higher := smoothOfStages rectangle 2 stages
  rw [show ((2 : ℕ) : WithTop ℕ∞) = 1 + 1 by norm_num,
    contDiffOn_succ_iff_fderiv_of_isOpen rectangle] at higher
  have field : ContDiffOn K 1 D (implicitRectangle p α β) :=
    higher.2.2.congr fun q hq => (operatorDerivativeOfExpansion (data.derivative q hq)).fderiv.symm
  obtain ⟨s, radius, inside, continuous⟩ :=
    implicitContinuousOnSmallBall data first maps subset graph value atCenter stages.continuous
  have into : Tendsto f (𝓝 p.1) (𝓝 p.2) := by rw [value]; exact atCenter
  have along : Tendsto (fun x => (x,f x)) (𝓝 p.1) (𝓝 p) := tendsto_id.prodMk_nhds into
  have invertible := data.secondPartialContinuous.preimage_mem_nhds
    (mem_interior_iff_mem_nhds.mp (interiorOfInvertibleOperators data.invertible))
  obtain ⟨r, positive, points⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds p.1 radius) (along invertible))
  have smaller : ball p.1 r ⊆ ball p.1 s := fun _ hx => (points hx).1
  have zeros (x : X) (hx : x ∈ ball p.1 s) :
      (x,f x) ∈ implicitRectangle p α β ∧ F (x,f x) = 0 :=
    ⟨subset ⟨inside hx, maps (inside hx)⟩, (graph x (inside hx) _ (maps (inside hx))).mpr rfl⟩
  refine ⟨r, positive, smaller.trans inside, ?_⟩
  intro x hx
  have member := (zeros x (smaller hx)).1
  have second := (field.differentiableOn one_ne_zero _ member).differentiableAt
    (rectangle.mem_nhds member)
  apply p118_l37_corrected _ second (points hx).2
  filter_upwards [isOpen_ball.mem_nhds hx] with t ht
  have near := isOpen_ball.mem_nhds (smaller ht)
  exact operatorDerivativeOfExpansion (implicitDerivativeOfExpansion near
    (continuous.continuousAt near) zeros (data.derivative _ (zeros t (smaller ht)).1) (points ht).2)

end
end Zorich.MathematicalAnalysis2.Chapter10
