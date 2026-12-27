import Zorich.MathematicalAnalysis2.Chapter10.QuarticDifferentials

namespace Zorich.MathematicalAnalysis2.Chapter10
open DifferentialTarget Set Filter Topology

namespace Quartic

private theorem firstDerivative :
    let F := definition_10_5_1 ℝ univ polynomial 1
    F.domain = univ ∧ F.representative = gradient := by
  refine ⟨eq_univ_of_forall (fun z => (polynomialDerivative z).choose), ?_⟩
  funext z
  obtain ⟨d, value⟩ := polynomialDerivative z
  exact (firstDifferentialOperator d).trans value

private theorem secondDerivative :
    ∃ member : (0 : ℝ × ℝ) ∈ (definition_10_5_1 ℝ univ polynomial 2).domain,
      ∀ h, formula_10_68 1 member h = -4 * h.1 ^ 2 := by
  obtain ⟨d, value⟩ := gradientDerivative
  let F := definition_10_5_1 ℝ univ polynomial 1
  have tangent : definition_10_3_2 F.domain F.representative 0 (differentialAt d) := by
    dsimp only [F]
    rw [firstDerivative.1, firstDerivative.2]
    exact differentialAt_spec d
  have member : (0 : ℝ × ℝ) ∈ (definition_10_5_1 ℝ univ polynomial 2).domain :=
    ⟨tangent.1, _, tangent.2⟩
  refine ⟨member, fun h => ?_⟩
  rw [← TaylorShift.diagonal ℝ univ polynomial 1 member, TaylorShift.power,
    ← (formula_10_60 ℝ univ polynomial 1 member).2 _ tangent]
  exact value h

-- The form is nonzero on the first axis and zero on the second.
theorem critical : InteriorCriticalPoint univ polynomial 0 1 := by
  obtain ⟨member, form⟩ := secondDerivative
  refine ⟨isOpen_univ, mem_univ _, le_rfl, ⟨univ, univ_mem, isOpen_univ, Subset.rfl, ?_⟩,
    member, ?_, ?_⟩
  · intro j order
    interval_cases j
    · change univ ⊆ univ ∧ ContinuousOn polynomial univ
      refine ⟨Subset.rfl, Continuous.continuousOn ?_⟩
      unfold polynomial
      fun_prop
    refine ⟨by rw [firstDerivative.1], ?_⟩
    rw [firstDerivative.2]
    apply Continuous.continuousOn
    unfold gradient
    fun_prop
  · intro j positive order
    rw [show j = 1 by omega, firstDerivative.2]
    change gradient 0 = (0 : continuousLinearSubspace ℝ (ℝ × ℝ) ℝ)
    simp [gradient]
  intro zero
  have horizontal := form (1, 0)
  rw [← TaylorShift.diagonal ℝ univ polynomial 1 member, TaylorShift.power, zero, map_zero]
    at horizontal
  norm_num at horizontal

-- PDF 106:8–11. The sign on the axes distinguishes a saddle
-- from an extremum even in an arbitrarily small neighborhood.
theorem oppositeSigns : ¬ IsLocalExtr polynomial 0 := by
  rintro (minimum | maximum)
  · obtain ⟨δ, radius, lower⟩ := Metric.eventually_nhds_iff.mp minimum
    obtain ⟨t, positive, small⟩ := exists_between (lt_min radius (by norm_num : (0 : ℝ) < 1))
    have near : dist (t, (0 : ℝ)) 0 < δ := by
      simpa [dist_zero_right, Prod.norm_def, abs_of_pos positive, positive.le] using
        (lt_min_iff.mp small).1
    have below := lower near
    change polynomial 0 ≤ polynomial (t, 0) at below
    have unit := (lt_min_iff.mp small).2
    have negative : t ^ 2 - 2 < 0 := by nlinarith
    norm_num [polynomial] at below
    nlinarith [mul_neg_of_pos_of_neg (pow_pos positive 2) negative]
  obtain ⟨δ, radius, upper⟩ := Metric.eventually_nhds_iff.mp maximum
  obtain ⟨t, positive, small⟩ := exists_between radius
  have near : dist ((0 : ℝ), t) 0 < δ := by
    simpa [dist_zero_right, Prod.norm_def, abs_of_pos positive, positive.le] using small
  have above := upper near
  change polynomial (0, t) ≤ polynomial 0 at above
  norm_num [polynomial] at above
  exact (pow_pos positive 4).not_ge above

end Quartic

-- Semidefiniteness alone does not suffice, even for a nonzero
-- second differential of a polynomial on the plane.
theorem remark_10_6_2 :
    ∃ point : InteriorCriticalPoint univ Quartic.polynomial 0 1,
      (∀ h, point.form h = -4 * h.1 ^ 2) ∧ semidefiniteForm point.form ∧
      ¬ IsLocalExtr Quartic.polynomial 0 := by
  obtain ⟨_, form⟩ := Quartic.secondDerivative
  refine ⟨Quartic.critical, form, Or.inr (fun h => ?_), Quartic.oppositeSigns⟩
  change formula_10_68 1 Quartic.critical.top h ≤ 0
  rw [form]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)

abbrev SemidefiniteFormAtSaddle := remark_10_6_2

end Zorich.MathematicalAnalysis2.Chapter10
