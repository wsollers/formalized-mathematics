import Zorich.MathematicalAnalysis2.Chapter10.ImplicitJacobian

namespace Zorich.MathematicalAnalysis2.Chapter10
open Filter Topology Set Metric

variable {m n : ℕ}
local notation:max "E" d:arg => EuclideanSpace ℝ (Fin d)

-- PDF 120:49–121:8. In every positive order the preceding assertion
-- gives a continuous branch on an open ball. Apply (10.101) in coordinates
-- throughout a smaller neighborhood where the second matrix stays invertible.
theorem p120_l49 {p : E m × E n} {F : E m × E n → E n}
    {J : E m × E n → Matrix (Fin n) (Fin n) ℝ}
    {W : Set (E m × E n)} (domain : IsOpen W) (base : p ∈ W)
    (derivatives : ∀ᶠ q in 𝓝 p, ∀ i j, HasDerivAt (fun t : ℝ => implicitComponent F i
      (q.1, q.2 + t • EuclideanSpace.basisFun (Fin n) ℝ j)) (J q i j) 0)
    (entries : ∀ i j, ContinuousAt (fun q => J q i j) p)
    (nonsingular : (J p).det ≠ 0)
    {U : Set (E m)} {V : Set (E n)} {f : E m → E n}
    (first : U ∈ 𝓝 p.1) (maps : MapsTo f U V)
    (graph : ∀ x ∈ U, ∀ y ∈ V, (∀ i, implicitComponent F i (x,y) = 0) ↔
      ∀ i, y i = formula_10_104 f i x)
    (through : ∀ i, p.2 i = formula_10_104 f i p.1) (atCenter : ContinuousAt f p.1)
    (k : ℕ) (regular : formula_10_58 domain F ∈ p102_l59 ℝ domain (k+1)) :
    ∀ᶠ x in 𝓝 p.1, x ∈ U ∧ (x,f x) ∈ W ∧
      DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ F (x,f x) ∧
      (coordinateJacobian (fun v => F (x,v)) (f x)).det ≠ 0 ∧
      coordinateJacobian f x =
        -((coordinateJacobian (fun v => F (x,v)) (f x))⁻¹ *
          coordinateJacobian (fun u => F (u,f x)) x) := by
  obtain ⟨r, radius, subset, branch⟩ := p120_l45 domain base derivatives entries nonsingular
    first maps graph through atCenter (k+1) regular
  rw [memHigherDerivativeClass] at branch regular
  have solution := smoothOfStages isOpen_ball (k+1)
    ((continuousOrder_iff_stages isOpen_ball (k+1)).mp branch)
  rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball] at solution
  have smooth := smoothOfStages domain (k+1) ((continuousOrder_iff_stages domain (k+1)).mp regular)
  rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen domain] at smooth
  have differentiable (q : E m × E n) (hq : q ∈ W) : HasFDerivAt F (fderiv ℝ F q) q :=
    ((smooth.1 q hq).differentiableAt (domain.mem_nhds hq)).hasFDerivAt
  let B := fun q => secondPartialOperator (fderiv ℝ F q)
  have second (q : E m × E n) (hq : q ∈ W) :
      HasFDerivAt (fun v => F (q.1,v)) (B q) q.2 :=
    (differentiable q hq).comp q.2 ((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) q.2))
  have matrix : euclideanOperatorMatrix (B p) = J p := by
    ext i j
    exact (scalarPartialFromDifferential (second p base) i j).unique (derivatives.self_of_nhds i j)
  have invertible : B p ∈ invertibleOperators ℝ (E n) (E n) := by
    rw [p119_l51, matrix]
    exact nonsingular
  have field : ContinuousAt B p :=
    (smooth.2.2.continuousOn.continuousAt (domain.mem_nhds base)).clm_comp
      (continuousAt_const (y := ContinuousLinearMap.inr ℝ (E m) (E n)))
  have near := field.preimage_mem_nhds
    (mem_interior_iff_mem_nhds.mp (interiorOfInvertibleOperators invertible))
  have throughPoint : p.2 = f p.1 := PiLp.ext through
  have into : Tendsto f (𝓝 p.1) (𝓝 p.2) := by rw [throughPoint]; exact atCenter
  have along : Tendsto (fun x => (x,f x)) (𝓝 p.1) (𝓝 p) := tendsto_id.prodMk_nhds into
  filter_upwards [ball_mem_nhds _ radius, along (domain.mem_nhds base), along near]
    with x hx inside valid
  have zeros : ∀ᶠ t in 𝓝 x, F (t, f t) = 0 := by
    filter_upwards [isOpen_ball.mem_nhds hx] with t ht
    exact PiLp.ext ((graph t (subset ht) _ (maps (subset ht))).mpr (fun _ => rfl))
  have nonzero : (coordinateJacobian (fun v => F (x,v)) (f x)).det ≠ 0 := by
    rw [coordinateJacobianOfDifferential (second (x,f x) inside)]
    exact (p119_l51 _).mp valid
  have df := (solution.1 x hx).differentiableAt (isOpen_ball.mem_nhds hx)
  have dF := differentiable (x,f x) inside
  exact ⟨subset hx, inside, df, dF.differentiableAt, nonzero,
    implicitJacobianAt df.continuousAt zeros dF valid⟩

abbrev JacobianOfCoordinateImplicitFunction := @p120_l49

end Zorich.MathematicalAnalysis2.Chapter10
