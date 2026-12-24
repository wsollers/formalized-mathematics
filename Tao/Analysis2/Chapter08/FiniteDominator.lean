import Tao.Analysis2.Chapter08.SignedProperties
import Tao.Analysis2.Chapter08.InfiniteValues

/-! PDF 193 last lines to PDF 194 line 8. A finite-integral
dominator is finite off a null set. Convert to real functions only
on the remaining domain. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07 Filter Topology
open scoped Classical ENNReal

variable {n : ℕ} {Ω E : Set (Coordinates n)} {f : Coordinates n → EReal}
variable {F : Coordinates n → ℝ≥0∞}

theorem magnitudeBound {x : EReal} {b : ℝ≥0∞} :
    x.abs ≤ b ↔ -(b:EReal) ≤ x ∧ x ≤ (b:EReal) := by
  by_cases hb : b = ∞
  · simp [hb]
  rw [← EReal.coe_ennreal_toReal hb,← EReal.coe_neg]
  induction x with
  | bot => simp [hb]
  | top => simp [hb]
  | coe a => rw [EReal.abs_def,ENNReal.ofReal_le_iff_le_toReal hb,
      EReal.coe_le_coe_iff,EReal.coe_le_coe_iff,abs_le]

theorem p194_l05 {u : ℕ → Coordinates n → EReal}
    (hm : ∀ k, ExtendedMeasurable Ω (u k))
    (ht : ∀ x ∈ Ω, Tendsto (fun k => u k x) atTop (𝓝 (f x)))
    (hF : NonnegativeMeasurable Ω F) (hi : nonnegativeIntegral Ω F < ∞)
    (hd : ∀ k, ∀ x ∈ Ω, (u k x).abs ≤ F x) :
    (∀ k, AbsolutelyIntegrable Ω (u k)) ∧ (∀ x ∈ Ω, (f x).abs ≤ F x) ∧
    AbsolutelyIntegrable Ω f := by
  have h (x) (hx : x ∈ Ω) : (f x).abs ≤ F x := by
    apply magnitudeBound.mpr
    exact ⟨ge_of_tendsto' (ht x hx) fun k => (magnitudeBound.mp (hd k x hx)).1,
      le_of_tendsto' (ht x hx) fun k => (magnitudeBound.mp (hd k x hx)).2⟩
  have hΩ := nonnegativeDomain hF
  exact ⟨fun k => ⟨hΩ,hm k,(proposition_8_2_6_c (hd k)).trans_lt hi⟩,h,
    ⟨hΩ,p178_l29 hm ht,(proposition_8_2_6_c h).trans_lt hi⟩⟩

abbrev DominatedLimitIntegrable := @p194_l05

theorem finiteOffExceptional {x : EReal} {b : ℝ≥0∞} (hb : b ≠ ∞) (h : x.abs ≤ b) :
    x ≠ ⊤ ∧ x ≠ ⊥ := by
  constructor
  · rintro rfl
    exact hb (top_unique h)
  · rintro rfl
    exact hb (top_unique h)

theorem p193_l94 (hF : NonnegativeMeasurable Ω F) (hi : nonnegativeIntegral Ω F < ∞) :
    outer {x ∈ Ω | F x = ∞} = 0 ∧
    ∀ g : Coordinates n → EReal, signedIntegral (Ω \ {x ∈ Ω | F x = ∞}) g =
      signedIntegral Ω g := by
  have hz := lemma_8_2_14 hF hi
  refine ⟨hz,fun g => ?_⟩
  rw [signedIntegral,signedIntegral,definition_8_3_2,definition_8_3_2,
    integralRemoveNull (nonnegativeDomain hF) hz,integralRemoveNull (nonnegativeDomain hF) hz]

abbrev DeleteInfiniteDominatorLocus := @p193_l94

end

end Tao.Analysis2.Chapter08
