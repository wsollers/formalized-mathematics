import Zorich.MathematicalAnalysis2.Chapter10.ImplicitFunctionContinuousDerivative
import Zorich.MathematicalAnalysis2.Chapter10.SmoothnessFromStages

namespace Zorich.MathematicalAnalysis2.Chapter10
open Set Filter Topology Metric

-- On the complex line the second partial is multiplication by its
-- value at 1. The inverse is complex linear as well.
private theorem invertibleComplexPartial (B : ℂ →L[ℂ] ℂ) (nonzero : B 1 ≠ 0) :
    B ∈ invertibleOperators ℂ ℂ ℂ := by
  have action (z : ℂ) : B z = B 1 * z := by
    simpa only [smul_eq_mul, mul_one, mul_comm] using B.map_smul z (1 : ℂ)
  let C := (B 1)⁻¹ • ContinuousLinearMap.id ℂ ℂ
  refine ⟨C, ?_, ?_⟩
  · intro z
    change (B 1)⁻¹ * B z = z
    rw [action z, inv_mul_cancel_left₀ nonzero]
  · intro z
    change B ((B 1)⁻¹ * z) = z
    rw [action, mul_inv_cancel_left₀ nonzero]

-- PDF 121:72–77. Use the general theorem and Extension 3
-- over ℂ throughout. The linear part is then the differential
-- with respect to the complex variable, evaluated at 1.
theorem exercise_10_7_2_a {F : ℂ × ℂ → ℂ} {p : ℂ × ℂ} {W : Set (ℂ × ℂ)}
    (domain : IsOpen W) (base : p ∈ W) (regular : definition_10_4_1 ℂ W F)
    (zero : F p = 0) (nonzero : deriv (fun y => F (p.1,y)) p.2 ≠ 0) :
    ∃ U ∈ 𝓝 p.1, ∃ V ∈ 𝓝 p.2, ∃ f : ℂ → ℂ,
      MapsTo f U V ∧ U ×ˢ V ⊆ W ∧
      (∀ x ∈ U, ∀ y ∈ V, F (x,y) = 0 ↔ y = f x) ∧
      p.2 = f p.1 ∧ definition_10_4_1 ℂ U f ∧
      ∀ x ∈ U, HasDerivAt f (implicitDifferential (fderiv ℂ F (x,f x)) 1) x := by
  obtain ⟨s, radius, inside⟩ := Metric.mem_nhds_iff.mp (domain.mem_nhds base)
  have subset : implicitRectangle p s s ⊆ W := by
    intro q hq
    apply inside
    rw [mem_ball, Prod.dist_eq]
    exact max_lt hq.1 hq.2
  have rectangle : IsOpen (implicitRectangle p s s) := isOpen_ball.prod isOpen_ball
  have smooth := smoothOfStages domain 1 ((firstContinuousStage domain).mpr regular)
  rw [show ((1 : ℕ) : WithTop ℕ∞) = 0 + 1 by simp,
    contDiffOn_succ_iff_fderiv_of_isOpen domain] at smooth
  have derivative (q : ℂ × ℂ) (hq : q ∈ W) : HasFDerivAt F (fderiv ℂ F q) q :=
    ((smooth.1 q hq).differentiableAt (domain.mem_nhds hq)).hasFDerivAt
  have field : ContinuousOn (fderiv ℂ F) W := smooth.2.2.continuousOn
  have second : HasFDerivAt (fun y => F (p.1,y)) (secondPartialOperator (fderiv ℂ F p)) p.2 :=
    (derivative p base).comp p.2 ((hasFDerivAt_const (𝕜 := ℂ) p.1 p.2).prodMk
      (hasFDerivAt_id (𝕜 := ℂ) p.2))
  rw [second.hasDerivAt.deriv] at nonzero
  have data : ImplicitHypotheses p s s F (fderiv ℂ F) := by
    refine ⟨radius, radius, zero, (derivative p base).continuousAt, ?_,
      field.continuousAt (domain.mem_nhds base), invertibleComplexPartial _ nonzero⟩
    intro q hq
    exact ⟨rectangle.interior_eq.symm ▸ hq, fun h => F (q+h) - F q - fderiv ℂ F q h,
      fun _ _ => (add_sub_cancel _ _).symm,
      (hasFDerivAt_iff_isLittleO_nhds_zero.mp (derivative q (subset hq))).mono
        nhdsWithin_le_nhds⟩
  obtain ⟨U, parameters, V, values, f, maps, box, graph, value, atCenter⟩ := theorem_10_7 data
  have horizontal : ContinuousOn (fun q => firstPartialOperator (fderiv ℂ F q)) W :=
    field.clm_comp (continuousOn_const (c := ContinuousLinearMap.inl ℂ ℂ ℂ))
  have vertical : ContinuousOn (fun q => secondPartialOperator (fderiv ℂ F q)) W :=
    field.clm_comp (continuousOn_const (c := ContinuousLinearMap.inr ℂ ℂ ℂ))
  obtain ⟨r, positive, smaller, smoothBranch, differential⟩ :=
    extension_10_7_3 data (domain.mem_nhds base) horizontal vertical
      parameters values maps box graph value atCenter
  refine ⟨ball p.1 r, ball_mem_nhds _ positive, V, values, f, fun _ hx => maps (smaller hx),
    fun _ hq => subset (box ⟨smaller hq.1, hq.2⟩), fun x hx => graph x (smaller hx),
    value, smoothBranch, ?_⟩
  intro x hx
  exact (operatorDerivativeOfExpansion (differential x hx)).hasDerivAt

abbrev ComplexDifferentiabilityOfImplicitBranch := @exercise_10_7_2_a

end Zorich.MathematicalAnalysis2.Chapter10
