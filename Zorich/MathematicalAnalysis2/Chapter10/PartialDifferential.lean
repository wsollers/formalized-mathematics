import Zorich.MathematicalAnalysis2.Chapter10.PartialMapping
import Zorich.MathematicalAnalysis2.Chapter10.AttachedVectors

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open scoped ENNReal

variable {K : Type*} [RCLike K] {m : ℕ} {X : Fin m → Type*} {Y : Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
  [NormedAddCommGroup Y] [NormedSpace K Y] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {U : Set (PiLp p X)} {f : PiLp p X → Y} {a : PiLp p X} {i : Fin m}

-- PDF 87:42–49. Only the ith partial mapping needs to be differentiable.
def definition_10_3_4
    (d : definition_10_3_1 (partialDomain U a i) (definition_10_3_3 f a i) (a i) K) :
    continuousLinearSubspace K (X i) Y := differentialAt d

-- PDF 88:3–6. Attach the input at aᵢ and the output at f(a).
-- The partial mapping takes aᵢ to f(a) because the displacement vanishes.
omit [Fact (1 ≤ p)] in
theorem p088_l03
    (d : definition_10_3_1 (partialDomain U a i) (definition_10_3_3 f a i) (a i) K) :
    definition_10_3_2 (partialDomain U a i) (definition_10_3_3 f a i) (a i)
      (definition_10_3_4 d) ∧
    ∃! tangent : continuousLinearSubspace K (attachedVectors (X i) (a i))
        (attachedVectors Y (f a)),
      ∀ h : X i, tangent.val (attachVector K (X i) (a i) h) =
        attachVector K Y (f a) ((definition_10_3_4 d).val h) := by
  refine ⟨differentialAt_spec d, ?_⟩
  have base : definition_10_3_3 f a i (a i) = f a := by
    rw [definition_10_3_3, coordinateSliceAtBase]
  have action (h : X i) := p081_l07 d h
  rw [base] at action
  refine ⟨attachedLinearMap (a i) (f a) (definition_10_3_4 d), action, ?_⟩
  intro other agrees
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  obtain ⟨h, rfl⟩ := (attachVector K (X i) (a i)).surjective v
  exact (agrees h).trans (action h).symm

-- PDF 88:7–11. The total differential acts on the full product.
def p088_l07 (d : definition_10_3_1 U f a K) :
    continuousLinearSubspace K (PiLp p X) Y := differentialAt d

abbrev PartialDifferential := @definition_10_3_4
abbrev PartialDifferentialOnTangentSpaces := @p088_l03
abbrev TotalDifferential := @p088_l07

end
end Zorich.MathematicalAnalysis2.Chapter10
