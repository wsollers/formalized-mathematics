import Zorich.MathematicalAnalysis2.Chapter10.StationaryCandidates
import Zorich.MathematicalAnalysis2.Chapter10.FixedEndpointVariations
import Zorich.MathematicalAnalysis2.Chapter10.FunctionalVariation

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Filter Topology

-- The neighborhood is relative to the admissible affine space,
-- using the norm of the original space of curves.
abbrev affineExtremum {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X → ℝ) (S : AffineSubspace ℝ X) (f : X) : Prop := IsLocalExtrOn F S f

-- PDF 108:26–29. Use the displacements from f as coordinates
-- on the affine space. The expansion for F restricts to these
-- displacements, with their original norm and the same error.
theorem stationaryOnAffineSubspace {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → ℝ} {f : X} {S : AffineSubspace ℝ X}
    (fixed : f ∈ S) (extremum : affineExtremum F S f)
    (d : definition_10_3_1 univ F f ℝ) :
    ∀ h ∈ S.direction, (differentialAt d).val h = 0 := by
  let translate := fun h : S.direction => f + h.val
  have base : translate 0 = f := add_zero f
  have admissible : univ ⊆ translate ⁻¹' (S : Set X) := by
    intro h _
    change f + h.val ∈ S
    rw [add_comm]
    exact AffineSubspace.vadd_mem_of_mem_direction h.property fixed
  have localExtremum : IsLocalExtr (F ∘ translate) 0 := by
    have atZero : IsLocalExtrOn F S (translate 0) := by rwa [base]
    exact isLocalExtrOn_univ_iff.mp (atZero.comp_continuousOn translate admissible
      (continuous_const.add continuous_subtype_val).continuousOn (mem_univ _))
  let restricted : continuousLinearSubspace ℝ S.direction ℝ :=
    ⟨(differentialAt d).val.comp S.direction.subtype,
      (show Continuous (differentialAt d).val from (differentialAt d).property).comp
        continuous_subtype_val⟩
  obtain ⟨inside, α, expansion⟩ := differentialAt_spec d
  have inclusion : Tendsto (fun h : S.direction => h.val) (𝓝 0) (𝓝 (0 : X)) :=
    continuous_subtype_val.tendsto 0
  have restrictedExpansion : formula_10_31 univ (F ∘ translate) 0 restricted
      (fun h => α h.val) := by
    refine ⟨?_, ?_⟩
    · intro h _
      rw [zero_add, Function.comp_apply, Function.comp_apply, base]
      exact expansion.1 h.val (mem_univ _)
    apply Asymptotics.IsLittleO.of_bound
    intro ε positive
    have estimate := (remainderLittleONhds inside expansion).bound positive
    exact (inclusion.eventually estimate).filter_mono nhdsWithin_le_nhds
  obtain ⟨differentiable, derivative⟩ :=
    differentialOfExpansion (by simp) restrictedExpansion
  -- The first-order case of the sign argument in Theorem 2
  -- applies at the interior point zero of the whole direction space.
  have vanishes := derivative.symm.trans (stationaryAtExtremum differentiable localExtremum)
  intro h tangent
  exact congrArg (fun D : continuousLinearSubspace ℝ S.direction ℝ => D.val ⟨h, tangent⟩)
    vanishes

theorem p108_l26 {a b A B : ℝ} {ordered : a ≤ b} {L : LagrangianPoint → ℝ}
    (smooth : definition_10_4_1 ℝ univ L) {f : differentiableCurves a b}
    (fixed : f ∈ fixedEndpointCurves ordered A B)
    (extremum : affineExtremum (formula_10_71 a b L) (fixedEndpointCurves ordered A B) f) :
    ∃ d : definition_10_3_1 univ (formula_10_71 a b L) f ℝ,
      ∀ h : differentiableCurves a b, curveIntegrand h.val.1 a = 0 →
        curveIntegrand h.val.1 b = 0 → (differentialAt d).val h = 0 := by
  obtain ⟨d, _⟩ := formula_10_78_corrected ordered smooth f
  exact ⟨d, fun h left right =>
    stationaryOnAffineSubspace fixed extremum d h ((p108_l12 fixed h).mpr ⟨left, right⟩)⟩

abbrev StationaryAtFixedEndpointExtremum := @p108_l26

end
end Zorich.MathematicalAnalysis2.Chapter10
