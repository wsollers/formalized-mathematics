import Tao.Analysis2.Chapter08.RealScaling
import Tao.Analysis2.Chapter08.RealAddition

/-! Exercises 8.3.2–3, PDF 196. In the equality case integrate
the nonnegative difference and use the null-support test. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped ENNReal

variable {n : ℕ} [NeZero n] {Ω : Set (Coordinates n)} {f g : Coordinates n → ℝ}

theorem exercise_8_3_2 (hf : RealIntegrable Ω f) (hg : RealIntegrable Ω g) :
    (∀ c : ℝ, RealIntegrable Ω (fun x => c * f x) ∧
      realIntegral Ω (fun x => c * f x) = c * realIntegral Ω f) ∧
    (RealIntegrable Ω (f+g) ∧ realIntegral Ω (f+g) = realIntegral Ω f + realIntegral Ω g) ∧
    ((∀ x ∈ Ω, f x ≤ g x) → realIntegral Ω f ≤ realIntegral Ω g) ∧
    (AlmostEvery Ω (fun x => f x = g x) → realIntegral Ω f = realIntegral Ω g) :=
  ⟨proposition_8_3_3_a hf,proposition_8_3_3_b hf hg,proposition_8_3_3_c hf hg,
    proposition_8_3_3_d hf.domain⟩

abbrev VerifySignedIntegralProperties := @exercise_8_3_2

theorem exercise_8_3_3 (hf : RealIntegrable Ω f) (hg : RealIntegrable Ω g)
    (hle : ∀ x ∈ Ω, f x ≤ g x) (he : realIntegral Ω f = realIntegral Ω g) :
    AlmostEvery Ω (fun x => f x = g x) := by
  obtain ⟨ht,h⟩ := realIntegralSub hg hf
  have hn : ∀ x ∈ Ω, 0 ≤ (g-f) x := fun x hx => sub_nonneg.mpr (hle x hx)
  rw [he,sub_self,realIntegralOfNonnegative hf.domain hn] at h
  obtain ⟨hm,hfin⟩ := clampFacts ht
  have hz := ((ENNReal.toReal_eq_zero_iff _).mp h).resolve_right hfin.ne
  have ha := (proposition_8_2_6_a hm).2.2.mp hz
  have hs : {x ∈ Ω | f x ≠ g x} ⊆ {x ∈ Ω | clamp (g-f) x ≠ 0} := by
    rintro x ⟨hx,hx'⟩
    exact ⟨hx,(ENNReal.ofReal_pos.mpr (sub_pos.mpr (lt_of_le_of_ne (hle x hx) hx'))).ne'⟩
  exact le_antisymm ((lemma_7_2_5_vii hs).trans_eq ha) bot_le

abbrev EqualityForOrderedIntegrands := @exercise_8_3_3

end

end Tao.Analysis2.Chapter08
