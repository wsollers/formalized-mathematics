import Tao.Analysis2.Chapter08.MinorantArithmetic
import Tao.Analysis2.Chapter08.NullChanges
import Tao.Analysis2.Chapter08.ThresholdBounds

/-! The five conclusions of Proposition 8.2.6, PDF 186. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped ENNReal

variable {n : ℕ} {Ω : Set (Coordinates n)} {f : Coordinates n → ℝ≥0∞}

theorem exercise_8_2_1 (hf : NonnegativeMeasurable Ω f) (g : Coordinates n → ℝ≥0∞) :
    (0 ≤ nonnegativeIntegral Ω f ∧ nonnegativeIntegral Ω f ≤ ∞ ∧
      (nonnegativeIntegral Ω f = 0 ↔ AlmostEvery Ω (fun x => f x = 0))) ∧
    (∀ c : ℝ, 0 < c → nonnegativeIntegral Ω (fun x => ENNReal.ofReal c * f x) =
      ENNReal.ofReal c * nonnegativeIntegral Ω f) ∧
    ((∀ x ∈ Ω, f x ≤ g x) → nonnegativeIntegral Ω f ≤ nonnegativeIntegral Ω g) ∧
    (AlmostEvery Ω (fun x => f x = g x) → nonnegativeIntegral Ω f = nonnegativeIntegral Ω g) ∧
    ∀ E : Set (Coordinates n), Lebesgue E → E ⊆ Ω → nonnegativeIntegral E f =
      nonnegativeIntegral Ω (E.indicator f) ∧ nonnegativeIntegral E f ≤ nonnegativeIntegral Ω f :=
  ⟨proposition_8_2_6_a hf,fun _ => proposition_8_2_6_b Ω f,
    proposition_8_2_6_c,proposition_8_2_6_d (nonnegativeDomain hf),
    fun _ he hs => proposition_8_2_6_e (nonnegativeDomain hf) he hs f⟩

abbrev VerifyNonnegativeIntegralProperties := @exercise_8_2_1

theorem castSimpleMeasurable {s : Coordinates n → ℝ} (hs : SimpleOn Ω s)
    (hn : ∀ x ∈ Ω, 0 ≤ s x) : NonnegativeMeasurable Ω (fun x => ENNReal.ofReal (s x)) := by
  intro a
  have he : Ω ∩ (fun x => (ENNReal.ofReal (s x):EReal)) ⁻¹' Ioi (a:EReal) =
      Ω ∩ s ⁻¹' Ioi a := by
    ext x
    by_cases hx : x ∈ Ω
    · simp [hx,EReal.coe_ennreal_ofReal,max_eq_left (hn x hx)]
    · simp [hx]
  rw [he]
  exact hs.1 _ isOpen_Ioi

end

end Tao.Analysis2.Chapter08
