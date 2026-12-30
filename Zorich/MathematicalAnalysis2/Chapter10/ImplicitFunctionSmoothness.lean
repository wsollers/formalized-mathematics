import Zorich.MathematicalAnalysis2.Chapter10.ImplicitContinuityBase
import Zorich.MathematicalAnalysis2.Chapter10.ImplicitFunctionContinuousDerivative
import Zorich.MathematicalAnalysis2.Chapter10.SmoothnessFromStages

namespace Zorich.MathematicalAnalysis2.Chapter10
open Set Metric Filter Topology

universe u
variable {K : Type*} [RCLike K] {X Y Z : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  [NormedAddCommGroup Z] [NormedSpace K Z] [CompleteSpace Y]
variable {p : X × Y} {α β : ℝ} {F : X × Y → Z} {D : X × Y → (X × Y) →L[K] Z}
  {U : Set X} {V : Set Y} {f : X → Y}

-- PDF 118:26–36. Keep the neighborhood fixed. In order n+1
-- the derivative of F has order n, and by induction the graph
-- map has order n. Thus both partials along the graph have order
-- n, as does the right side of (10.101) by smooth inversion.
private theorem implicitSmoothInduction (data : ImplicitHypotheses p α β F D)
    (domain : IsOpen U) (continuous : ContinuousOn f U)
    (zeros : ∀ x ∈ U, (x, f x) ∈ implicitRectangle p α β ∧ F (x, f x) = 0)
    (regular : ∀ x ∈ U, secondPartialOperator (D (x,f x)) ∈ invertibleOperators K Y Z)
    (n : ℕ) (smooth : ContDiffOn K n F (implicitRectangle p α β)) :
    ContDiffOn K n f U := by
  have rectangle : IsOpen (implicitRectangle p α β) := isOpen_ball.prod isOpen_ball
  induction n with
  | zero => rwa [Nat.cast_zero, contDiffOn_zero]
  | succ n previous =>
    have lower : ContDiffOn K n f U := previous (smooth.of_le (by exact_mod_cast Nat.le_succ n))
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen rectangle] at smooth
    have field : ContDiffOn K n D (implicitRectangle p α β) := by
      apply smooth.2.2.congr
      intro q member
      exact (operatorDerivativeOfExpansion (data.derivative q member)).fderiv.symm
    have path : ContDiffOn K n (fun x => (x,f x)) U := contDiffOn_id.prodMk lower
    have along : ContDiffOn K n (fun x => D (x,f x)) U :=
      field.comp path (fun x member => (zeros x member).1)
    have left : ContDiffOn K n (fun x => firstPartialOperator (D (x,f x))) U :=
      along.clm_comp (contDiffOn_const (c := ContinuousLinearMap.inl K X Y))
    have right : ContDiffOn K n (fun x => secondPartialOperator (D (x,f x))) U :=
      along.clm_comp (contDiffOn_const (c := ContinuousLinearMap.inr K X Y))
    have openRange : IsOpen (invertibleOperators K Y Z) :=
      isOpen_iff_mem_nhds.mpr fun _ member =>
        mem_interior_iff_mem_nhds.mp (interiorOfInvertibleOperators member)
    have inverse := smoothOfStages openRange n
      ((continuousOrder_iff_stages openRange n).mp (inverseContinuousOrder openRange Subset.rfl n))
    have inverted := inverse.comp right (fun x member => regular x member)
    have derivative (x : X) (member : x ∈ U) :
        HasFDerivAt f (implicitDifferential (D (x,f x))) x :=
      operatorDerivativeOfExpansion (implicitDerivativeOfExpansion (domain.mem_nhds member)
        (continuous.continuousAt (domain.mem_nhds member)) zeros
        (data.derivative _ (zeros x member).1) (regular x member))
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen domain]
    refine ⟨fun x hx => (derivative x hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact (inverted.clm_comp left).neg.congr (fun x hx => (derivative x hx).fderiv)

-- PDF 118:19–36. Pass between the operator formulation and the
-- classes C⁽ᵏ⁾ of §10.5 on the original rectangle and the chosen ball.
theorem implicitContinuousOrder (data : ImplicitHypotheses p α β F D)
    (first : U ∈ 𝓝 p.1) (maps : MapsTo f U V)
    (subset : U ×ˢ V ⊆ implicitRectangle p α β)
    (graph : ∀ x ∈ U, ∀ y ∈ V, F (x,y) = 0 ↔ y = f x)
    (value : p.2 = f p.1) (atCenter : ContinuousAt f p.1) (k : ℕ)
    (regular : continuousOrder K (implicitRectangle p α β) F k) :
    ∃ r > 0, ball p.1 r ⊆ U ∧ continuousOrder K (ball p.1 r) f k := by
  have rectangle : IsOpen (implicitRectangle p α β) := isOpen_ball.prod isOpen_ball
  have stages := (continuousOrder_iff_stages rectangle k).mp regular
  obtain ⟨s, radius, inside, continuous⟩ :=
    implicitContinuousOnSmallBall data first maps subset graph value atCenter stages.continuous
  have into : Tendsto f (𝓝 p.1) (𝓝 p.2) := by rw [value]; exact atCenter
  have along : Tendsto (fun x => (x,f x)) (𝓝 p.1) (𝓝 p) := tendsto_id.prodMk_nhds into
  have invertible := data.secondPartialContinuous.preimage_mem_nhds
    (mem_interior_iff_mem_nhds.mp (interiorOfInvertibleOperators data.invertible))
  obtain ⟨r, positive, points⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds p.1 radius) (along invertible))
  have smaller : ball p.1 r ⊆ ball p.1 s := fun _ hx => (points hx).1
  refine ⟨r, positive, smaller.trans inside, (continuousOrder_iff_stages isOpen_ball k).mpr
    (stagesOfSmooth isOpen_ball k ?_)⟩
  apply implicitSmoothInduction data isOpen_ball (continuous.mono smaller) _
    (fun _ hx => (points hx).2) k (smoothOfStages rectangle k stages)
  intro x hx
  have member := inside (smaller hx)
  exact ⟨subset ⟨member, maps member⟩, (graph x member _ (maps member)).mpr rfl⟩

-- The statement in terms of the classes C⁽ᵏ⁾(W,Z) and C⁽ᵏ⁾(U,Y).
theorem proposition_10_7 (data : ImplicitHypotheses p α β F D)
    (first : U ∈ 𝓝 p.1) (maps : MapsTo f U V)
    (subset : U ×ˢ V ⊆ implicitRectangle p α β)
    (graph : ∀ x ∈ U, ∀ y ∈ V, F (x,y) = 0 ↔ y = f x)
    (value : p.2 = f p.1) (atCenter : ContinuousAt f p.1) (k : ℕ)
    (regular : formula_10_58 (U := implicitRectangle p α β) (isOpen_ball.prod isOpen_ball) F ∈
      p102_l59 K (isOpen_ball.prod isOpen_ball) k) :
    ∃ r > 0, ball p.1 r ⊆ U ∧
      formula_10_58 (U := ball p.1 r) isOpen_ball f ∈ p102_l59 K isOpen_ball k := by
  rw [memHigherDerivativeClass] at regular
  obtain ⟨r, positive, smaller, order⟩ :=
    implicitContinuousOrder data first maps subset graph value atCenter k regular
  exact ⟨r, positive, smaller, (memHigherDerivativeClass isOpen_ball f k).mpr order⟩

abbrev ImplicitFunctionPreservesSmoothness := @proposition_10_7

end Zorich.MathematicalAnalysis2.Chapter10
