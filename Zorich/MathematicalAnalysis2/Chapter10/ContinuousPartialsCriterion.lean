import Zorich.MathematicalAnalysis2.Chapter10.ContinuousPartialDerivatives
import Zorich.MathematicalAnalysis2.Chapter10.SufficientDifferentiability

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open scoped ENNReal

variable {K : Type*} [RCLike K] {m : ℕ} {X : Fin m → Type*} {Y : Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
  [NormedAddCommGroup Y] [NormedSpace K Y] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {U : Set (PiLp p X)} {f : PiLp p X → Y}

-- PDF 96:9–24. Unlike Example 2, the corollary does not assume
-- total differentiability. Theorem 2 gives it from the partials.
theorem corollary_10_4_2 (domain : IsOpen U) :
    definition_10_4_1 K U f ↔
      ∃ D : ∀ i, PiLp p X → continuousLinearSubspace K (X i) Y,
        hasPartialDerivativesOn U f D ∧
        ∀ i, letI := p093_l09 K (X i) Y; ContinuousOn (D i) U := by
  classical
  constructor
  · rintro ⟨d, continuous⟩
    have each := (example_10_4_2 d).mp ((p093_l20 d).mpr continuous)
    -- Values outside U have no role in either hypothesis on D.
    let D := fun i (x : PiLp p X) =>
      if member : x ∈ U then partialDerivativeMapping d i ⟨x, member⟩ else 0
    refine ⟨D, ?_, ?_⟩
    · intro i x member
      simp only [D, dif_pos member]
      exact differentialAt_spec (proposition_10_3_3 (d.2 x member) i).choose
    intro i
    letI := p093_l09 K (X i) Y
    have agrees : U.restrict (D i) = partialDerivativeMapping d i := by
      funext x
      simp only [Set.restrict_apply, D, dif_pos x.property]
    rw [continuousOn_iff_continuous_restrict, agrees]
    exact each i
  rintro ⟨D, partials, continuous⟩
  have d : differentiableOnOpenSet K U f :=
    ⟨domain, fun _ member => (theorem_10_4_2 (domain.mem_nhds member) partials
      (fun i => continuous i _ member)).1⟩
  refine ⟨d, (p093_l20 d).mp ((example_10_4_2 d).mpr ?_)⟩
  intro i
  letI := p093_l09 K (X i) Y
  -- Use uniqueness on each slice to identify the prescribed field.
  have agrees : partialDerivativeMapping d i = U.restrict (D i) := by
    funext x
    have part := (proposition_10_3_3 (d.2 x x.property) i).choose
    exact (proposition_10_3_1 part).unique (differentialAt_spec part) (partials i x x.property)
  rw [agrees]
  exact continuousOn_iff_continuous_restrict.mp (continuous i)

abbrev ContinuouslyDifferentiableIffContinuousPartials := @corollary_10_4_2

end
end Zorich.MathematicalAnalysis2.Chapter10
