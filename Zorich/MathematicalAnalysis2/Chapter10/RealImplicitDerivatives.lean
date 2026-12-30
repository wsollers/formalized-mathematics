import Zorich.MathematicalAnalysis2.Chapter10.RealImplicitPartials
import Zorich.MathematicalAnalysis2.Chapter10.ScalarImplicitJacobian

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology Set

variable {F : ℝ × ℝ → ℝ} {x : ℝ} {f : ℝ → ℝ}

-- A nonzero y partial at the point gives an invertible operator
-- nearby by continuity of the total derivative at p.
private theorem realImplicitRegularity {p : ℝ × ℝ}
    (first : DifferentiableAt ℝ F p) (second : DifferentiableAt ℝ (fderiv ℝ F) p)
    (nonzero : realPartialY F p ≠ 0) :
    ∀ᶠ q in 𝓝 p, secondPartialOperator (fderiv ℝ F q) ∈ invertibleOperators ℝ ℝ ℝ := by
  let B := secondPartialOperator (fderiv ℝ F p)
  have valid : B 1 ≠ 0 := fun zero =>
    nonzero ((realPartialValues first.hasFDerivAt).2.trans zero)
  let C := (B 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have invertible : B ∈ invertibleOperators ℝ ℝ ℝ := by
    refine ⟨C, ?_, ?_⟩
    · intro t
      change (B 1)⁻¹ * B t = t
      rw [scalarOperatorValue B t, inv_mul_cancel_left₀ valid]
    · intro t
      change B ((B 1)⁻¹ * t) = t
      rw [scalarOperatorValue, mul_inv_cancel_left₀ valid]
  have field : ContinuousAt (fun q => secondPartialOperator (fderiv ℝ F q)) p :=
    second.continuousAt.clm_comp (continuousAt_const (y := ContinuousLinearMap.inr ℝ ℝ ℝ))
  exact field.preimage_mem_nhds
    (mem_interior_iff_mem_nhds.mp (interiorOfInvertibleOperators invertible))

-- PDF 121:38–62. Use (10.105) and (10.106) with both directions
-- equal to 1. Each partial below is an ordinary derivative of a slice.
theorem p121_l38
    (branch : ∀ᶠ t in 𝓝 x, ContinuousAt f t ∧ F (t,f t) = 0)
    (first : ∀ᶠ q in 𝓝 (x,f x), DifferentiableAt ℝ F q)
    (second : DifferentiableAt ℝ (fderiv ℝ F) (x,f x))
    (nonzero : realPartialY F (x,f x) ≠ 0) :
    let p := (x,f x)
    let a := realPartialX F p
    let b := realPartialY F p
    let xx := realPartialX (realPartialX F) p
    let xy := realPartialY (realPartialX F) p
    let yx := realPartialX (realPartialY F) p
    let yy := realPartialY (realPartialY F) p
    deriv f x = -(a / b) ∧
    deriv (deriv f) x = -(((xx + xy * deriv f x) * b - (yx + yy * deriv f x) * a) / b^2) := by
  intro p a b xx xy yx yy
  let D := fderiv ℝ F
  have regular := realImplicitRegularity first.self_of_nhds second nonzero
  have along : Tendsto (fun t => (t,f t)) (𝓝 x) (𝓝 p) :=
    tendsto_id.prodMk_nhds branch.self_of_nhds.1
  have solution : ∀ᶠ t in 𝓝 x, HasFDerivAt f (implicitDifferential (D (t,f t))) t := by
    filter_upwards [branch, branch.eventually_nhds, along first, along regular]
      with t point near differentiable invertible
    have expansion : definition_10_3_2 univ F (t,f t) (textbookOperator (D (t,f t))) :=
      ⟨by simp, fun h => F ((t,f t) + h) - F (t,f t) - D (t,f t) h,
        fun _ _ => (add_sub_cancel _ _).symm,
        (hasFDerivAt_iff_isLittleO_nhds_zero.mp differentiable.hasFDerivAt).mono
          nhdsWithin_le_nhds⟩
    exact operatorDerivativeOfExpansion (implicitDerivativeOfExpansion
      (U := {s | ContinuousAt f s ∧ F (s,f s) = 0}) near point.1
      (fun _ h => ⟨mem_univ _, h.2⟩) expansion invertible)
  obtain ⟨horizontal, vertical⟩ := realPartialValues first.self_of_nhds.hasFDerivAt
  constructor
  · rw [solution.self_of_nhds.hasDerivAt.deriv]
    change -(operatorInverse (secondPartialOperator (D p)) (firstPartialOperator (D p) 1)) = _
    rw [(scalarOperatorInverse regular.self_of_nhds).2]
    unfold a b p
    rw [horizontal, vertical]
    rfl
  · have twice := (p118_l37_corrected solution second regular.self_of_nhds).1
    let evaluate := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
    have ordinary : deriv (deriv f) x = fderiv ℝ (fderiv ℝ f) x 1 1 :=
      (evaluate.hasFDerivAt.comp x twice.hasFDerivAt).hasDerivAt.deriv
    obtain ⟨firstFirst, firstSecond, secondFirst, secondSecond⟩ :=
      realSecondPartialValues first second
    rw [ordinary, formula_10_106 solution second regular.self_of_nhds]
    unfold xx xy yx yy a b p
    rw [horizontal, vertical, firstFirst, firstSecond, secondFirst, secondSecond]
    let H := fderiv ℝ D p
    have scale (v : ℝ × ℝ) : H (0,deriv f x) v = H (0,1) v * deriv f x := by
      have vector : ((0 : ℝ), deriv f x) = deriv f x • ((0 : ℝ), (1 : ℝ)) := by simp
      rw [vector, map_smul, smul_apply, smul_eq_mul, mul_comm]
    rw [← scale (1,0), ← scale (0,1)]
    rfl

abbrev FirstAndSecondRealImplicitDerivatives := @p121_l38

end
end Zorich.MathematicalAnalysis2.Chapter10
