import Zorich.MathematicalAnalysis2.Chapter10.TaylorRemainderBound

namespace Zorich.MathematicalAnalysis2.Chapter10
open DifferentialTarget Asymptotics Filter Topology Set

universe u
variable {K : Type*} [RCLike K] {X Y : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {U : Set X} {f : X → Y} {x : X}

-- PDF 104:3–5. At order one the Taylor remainder is exactly
-- the error of the tangent map in the definition of f′(x).
private theorem firstOrderTaylor (d : definition_10_3_1 U f x K) :
    (fun h => f (x + h) - taylorPolynomial K U f x 1 h) =o[𝓝 0] (fun h => ‖h‖ ^ 1) := by
  obtain ⟨inside, α, expansion⟩ := tangentRepresentativeAt d
  have shift : Tendsto (fun h => x + h) (𝓝 0) (𝓝 x) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := x)).add
      (show Tendsto (fun h : X => h) (𝓝 0) (𝓝 0) from tendsto_id)
  apply IsLittleO.of_bound
  intro ε positive
  filter_upwards [shift.eventually (mem_interior_iff_mem_nhds.mp inside),
    (remainderLittleONhds inside expansion).bound positive] with h member bound
  have linear : TaylorShift.power K U f x 1 h = (tangentRepresentative K U f x).val h := rfl
  rw [taylorPolynomial_succ, taylorPolynomial_zeroOrder, Nat.factorial_one, Nat.cast_one, inv_one,
    one_smul, linear, ← sub_sub, expansion.1 h member, add_sub_cancel_left,
    pow_one, Real.norm_of_nonneg (norm_nonneg _)]
  exact bound

-- PDF 103:32–104:24. The index n+1 covers all positive orders.
-- Membership in the iterated domain gives all the lower derivatives
-- on a neighborhood, with the highest needed only at x itself.
theorem theorem_10_6_1 (n : ℕ) (member : x ∈ (definition_10_5_1 K U f (n + 1)).domain) :
    (fun h => f (x + h) - taylorPolynomial K U f x (n + 1) h) =o[𝓝 0]
      (fun h => ‖h‖ ^ (n + 1)) := by
  induction n generalizing Y U with
  | zero => exact firstOrderTaylor member
  | succ n previous =>
    let D : DifferentialMapping X (continuousLinearSubspace K X Y) := definition_10_5_1 K U f 1
    have top : x ∈ (definition_10_5_1 K D.domain D.representative (n + 1)).domain := by
      rw [TaylorShift.domain K U f (n + 1)] at member
      exact member
    have small := previous top
    have neighborhood : D.domain ∈ 𝓝 x :=
      Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp
        (derivativeDomainInterior K D.domain D.representative n top))
        (derivativeDomainSubset K D.domain D.representative n)
    have shift : Tendsto (fun h => x + h) (𝓝 0) (𝓝 x) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := x)).add
        (show Tendsto (fun h : X => h) (𝓝 0) (𝓝 0) from tendsto_id)
    -- Subtract the Taylor polynomial. Its derivative is the
    -- polynomial subtracted in the induction hypothesis for f′.
    apply taylorRemainderBound (U := {h | x + h ∈ U}) _ _ small
    · rw [add_zero, taylorPolynomial_atZero, sub_self]
    filter_upwards [shift.eventually neighborhood] with v existsDerivative
    obtain ⟨d, derivative⟩ := taylorPolynomial_derivative (n + 1) member v
    have polynomial := differentialAt_spec d
    rw [derivative] at polynomial
    exact translatedDifference (tangentRepresentativeAt (K := K) (U := U) (f := f)
      existsDerivative) polynomial

abbrev formula_10_70 := @theorem_10_6_1
abbrev TaylorExpansionWithLittleORemainder := @formula_10_70
abbrev TaylorFormulaForMappings := @theorem_10_6_1

end Zorich.MathematicalAnalysis2.Chapter10
