import Zorich.MathematicalAnalysis2.Chapter10.StationaryCandidates
import Zorich.MathematicalAnalysis2.Chapter10.OperatorInversion
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace Zorich.MathematicalAnalysis2.Chapter10
open Set Filter Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

-- A tangent vector is the velocity of an arc in S through x.
-- The arc only has to stay in S for parameters close to zero.
def surfaceTangent (S : Set X) (x h : X) : Prop :=
  ∃ γ : ℝ → X, γ 0 = x ∧ (∀ᶠ t in 𝓝 0, γ t ∈ S) ∧ HasDerivAt γ h 0

-- In local parameters any image of a parameter vector is such
-- a velocity. Take the image of the line u + t k under the chart.
theorem surfaceTangentOfParameter {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {S : Set X} {u : P} {chart : P → X} {L : P →L[ℝ] X}
    (into : ∀ᶠ v in 𝓝 u, chart v ∈ S)
    (derivative : HasFDerivAt chart L u) (k : P) :
    surfaceTangent S (chart u) (L k) := by
  let line := fun t : ℝ => u + t • k
  have through : line 0 = u := by simp [line]
  have velocity : HasDerivAt line k 0 := by
    simpa only [zero_add, one_smul, Pi.add_def] using
      (hasDerivAt_const (x := (0 : ℝ)) u).add ((hasDerivAt_id' 0).smul_const k)
  have close : Tendsto line (𝓝 0) (𝓝 u) := through ▸ velocity.continuousAt
  exact ⟨chart ∘ line, congrArg chart through, close.eventually into,
    derivative.comp_hasDerivAt_of_eq 0 velocity through.symm⟩

-- Read the first-order condition of §10.6 on a real parameter.
-- A linear map on the line is determined by its value at 1.
private theorem stationaryOnArc {u : ℝ → ℝ} {v : ℝ} (derivative : HasDerivAt u v 0)
    (extremum : IsLocalExtr u 0) : v = 0 := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ v
  have expansion : formula_10_31 univ u 0 (textbookOperator L)
      (fun h => u (0+h) - u 0 - L h) :=
    ⟨fun _ _ => (add_sub_cancel _ _).symm,
      (hasFDerivAt_iff_isLittleO_nhds_zero.mp derivative.hasFDerivAt).mono nhdsWithin_le_nhds⟩
  obtain ⟨d, value⟩ := differentialOfExpansion (by simp) expansion
  have zero := value.symm.trans (stationaryAtExtremum d extremum)
  have atOne : L 1 = 0 := congrArg (fun A : continuousLinearSubspace ℝ ℝ ℝ => A.val 1) zero
  simpa [L] using atOne

-- The argument applies to any level set, at a single point of
-- differentiability. It does not identify all kernel vectors with arcs.
theorem differentialsOnLevelArc {f : X → ℝ} {g : X → Y} {x h : X} {y₀ : Y}
    {B : X →L[ℝ] ℝ} {A : X →L[ℝ] Y}
    (df : HasFDerivAt f B x) (dg : HasFDerivAt g A x)
    (point : g x = y₀) (extremum : IsLocalExtrOn f {z | g z = y₀} x)
    (tangent : surfaceTangent {z | g z = y₀} x h) : B h = 0 ∧ A h = 0 := by
  obtain ⟨γ, through, stays, velocity⟩ := tangent
  subst x
  have along : Tendsto γ (𝓝 0) (𝓝[{z | g z = y₀}] γ 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨velocity.continuousAt, stays⟩
  have restricted : IsLocalExtr (f ∘ γ) 0 :=
    IsExtrFilter.comp_tendsto extremum along
  have constant : g ∘ γ =ᶠ[𝓝 0] fun _ => g (γ 0) :=
    stays.mono fun _ member => (show g _ = y₀ from member).trans point.symm
  have zero : HasDerivAt (g ∘ γ) 0 0 :=
    (hasDerivAt_const _ _).congr_of_eventuallyEq constant
  exact ⟨stationaryOnArc (df.comp_hasDerivAt 0 velocity) restricted,
    (dg.comp_hasDerivAt 0 velocity).unique zero⟩

-- PDF 123:3–10. Compose both functions with the same arc. The
-- objective has an extremum there and the constraint is constant.
theorem exercise_10_7_6_b {f : X → ℝ} {g : X → Y} {x₀ : X} {y₀ : Y}
    (objective : ContDiff ℝ 1 f) (constraint : ContDiff ℝ 1 g)
    (point : g x₀ = y₀) (extremum : IsLocalExtrOn f {x | g x = y₀} x₀) :
    ∀ h, surfaceTangent {x | g x = y₀} x₀ h →
      fderiv ℝ f x₀ h = 0 ∧ fderiv ℝ g x₀ h = 0 :=
  fun _ tangent => differentialsOnLevelArc
    ((objective.differentiable (by simp) x₀).hasFDerivAt)
    ((constraint.differentiable (by simp) x₀).hasFDerivAt) point extremum tangent

abbrev TangentConditionsAtConstrainedExtremum := @exercise_10_7_6_b

end Zorich.MathematicalAnalysis2.Chapter10
