import Zorich.MathematicalAnalysis2.Chapter10.ExtremumSign
import Zorich.MathematicalAnalysis2.Chapter10.ContinuousDifferentialsByOrder

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open DifferentialTarget Filter Topology Set

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : X → ℝ} {x : X} {U : Set X} {n : ℕ}

-- PDF 104:35–43. Put k = n+1. Keep the continuity hypothesis
-- for the first n derivatives even though the Taylor argument
-- uses only their existence near x.
structure InteriorCriticalPoint (U : Set X) (f : X → ℝ) (x : X) (n : ℕ) : Prop where
  openDomain : IsOpen U
  point : x ∈ U
  positive : 1 ≤ n
  regular : ∃ V ∈ 𝓝 x, IsOpen V ∧ V ⊆ U ∧ ∀ j ≤ n, continuousOrder ℝ V f j
  top : x ∈ (definition_10_5_1 ℝ U f (n + 1)).domain
  lower : ∀ j : ℕ, 0 < j → j ≤ n → (definition_10_5_1 ℝ U f j).representative x = 0
  nonzero : (definition_10_5_1 ℝ U f (n + 1)).representative x ≠ 0

-- Footnote 4 allows a form to vanish in some directions.
def semidefiniteForm (P : X → ℝ) : Prop := (∀ h, 0 ≤ P h) ∨ (∀ h, P h ≤ 0)

def InteriorCriticalPoint.form (point : InteriorCriticalPoint U f x n) : X → ℝ :=
  formula_10_68 n point.top

-- PDF 104:44–105:44. The two displayed signed bounds give
-- strict extrema. A bound on absolute values suffices provided
-- the form has the one-sign property in the necessary condition.
theorem theorem_10_6_2_corrected (point : InteriorCriticalPoint U f x n) :
    let P := point.form
    (IsLocalExtr f x → Even (n + 1) ∧ semidefiniteForm P) ∧
    (∀ δ : ℝ, 0 < δ → (∀ h, ‖h‖ = 1 → δ ≤ P h) →
      IsLocalMin f x ∧ ∀ᶠ z in 𝓝[≠] x, f x < f z) ∧
    (∀ δ : ℝ, δ < 0 → (∀ h, ‖h‖ = 1 → P h ≤ δ) →
      IsLocalMax f x ∧ ∀ᶠ z in 𝓝[≠] x, f z < f x) ∧
    (semidefiniteForm P → (∃ δ : ℝ, 0 < δ ∧ ∀ h, ‖h‖ = 1 → δ ≤ |P h|) →
      IsLocalExtr f x) := by
  let term := leadingDifferential n point.top point.lower
  obtain ⟨h, _, nonzero⟩ := nonzeroDiagonal n point.top point.nonzero
  have maximum (δ : ℝ) (negative : δ < 0) (upper : ∀ v, ‖v‖ = 1 → point.form v ≤ δ) :
      IsLocalMax f x ∧ ∀ᶠ z in 𝓝[≠] x, f z < f x := by
    obtain ⟨minimum, strict⟩ := term.neg.sufficientForMinimum (neg_pos.mpr negative)
      (fun v unit => neg_le_neg (upper v unit))
    exact ⟨minimum.mono (fun _ le => neg_le_neg_iff.mp le),
      strict.mono (fun _ lt => neg_lt_neg_iff.mp lt)⟩
  refine ⟨?_, fun _ positive lower => term.sufficientForMinimum positive lower, maximum, ?_⟩
  · rintro (minimum | maximum)
    · obtain ⟨even, sign⟩ := term.necessaryForMinimum minimum ⟨h, nonzero⟩
      exact ⟨even, Or.inl sign⟩
    obtain ⟨even, sign⟩ := term.neg.necessaryForMinimum maximum.neg ⟨h, neg_ne_zero.mpr nonzero⟩
    exact ⟨even, Or.inr (fun v => neg_nonneg.mp (sign v))⟩
  rintro sign ⟨δ, positive, bound⟩
  rcases sign with above | below
  · left
    apply (term.sufficientForMinimum positive _).1
    intro v unit
    have estimate := bound v unit
    rw [abs_of_nonneg (above v)] at estimate
    exact estimate
  right
  apply (maximum (-δ) (neg_lt_zero.mpr positive) _).1
  intro v unit
  have estimate := bound v unit
  rw [abs_of_nonpos (below v)] at estimate
  exact le_neg.mpr estimate

abbrev InteriorExtremumTests := @theorem_10_6_2_corrected

end
end Zorich.MathematicalAnalysis2.Chapter10
