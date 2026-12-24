import Tao.Analysis2.Chapter08.PositiveNegativeParts
import Tao.Analysis2.Chapter07.NonmeasurableSelector

/-! The signed integral of Definition 8.3.2 and the triangle
inequality (8.1). Both parts are finite under absolute integrability. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {n : ℕ} {Ω : Set (Coordinates n)} {f : Coordinates n → EReal}

def definition_8_3_2 (Ω : Set (Coordinates n)) (f : Coordinates n → EReal) : ℝ :=
  (nonnegativeIntegral Ω (positivePart f)).toReal -
    (nonnegativeIntegral Ω (negativePart f)).toReal

abbrev signedIntegral (Ω : Set (Coordinates n)) (f : Coordinates n → EReal) :=
  definition_8_3_2 Ω f

theorem p193_l13 (hf : AbsolutelyIntegrable Ω f) :
    nonnegativeIntegral Ω (positivePart f) ≤ nonnegativeIntegral Ω (magnitude f) ∧
    nonnegativeIntegral Ω (negativePart f) ≤ nonnegativeIntegral Ω (magnitude f) ∧
    nonnegativeIntegral Ω (positivePart f) < ∞ ∧
    nonnegativeIntegral Ω (negativePart f) < ∞ := by
  have hp : nonnegativeIntegral Ω (positivePart f) ≤ nonnegativeIntegral Ω (magnitude f) := by
    apply proposition_8_2_6_c
    intro x _
    rw [(p192_l48 f x).2.2.2]
    exact le_self_add
  have hn : nonnegativeIntegral Ω (negativePart f) ≤ nonnegativeIntegral Ω (magnitude f) := by
    apply proposition_8_2_6_c
    intro x _
    rw [(p192_l48 f x).2.2.2,add_comm]
    exact le_self_add
  exact ⟨hp,hn,hp.trans_lt hf.finite,hn.trans_lt hf.finite⟩

abbrev BothIntegralPartsFinite := @p193_l13

theorem signedNonnegativeValue (hΩ : Lebesgue Ω) (g : Coordinates n → ℝ≥0∞) :
    signedIntegral Ω (fun x => (g x:EReal)) = (nonnegativeIntegral Ω g).toReal := by
  have hp : positivePart (fun x => (g x:EReal)) = g :=
    funext fun _ => EReal.toENNReal_coe
  have hn : negativePart (fun x => (g x:EReal)) = fun _ => 0 :=
    funext fun _ => EReal.toENNReal_of_nonpos (EReal.neg_le_zero.mpr (EReal.coe_ennreal_nonneg _))
  rw [signedIntegral,definition_8_3_2,hp,hn,integralZero hΩ,ENNReal.toReal_zero,sub_zero]

theorem p193_l24 (hΩ : Lebesgue Ω) {g : Coordinates n → ℝ≥0∞}
    (hg : nonnegativeIntegral Ω g < ∞) :
    signedIntegral Ω (fun x => (g x:EReal)) = (nonnegativeIntegral Ω g).toReal ∧
    ENNReal.ofReal (signedIntegral Ω (fun x => (g x:EReal))) = nonnegativeIntegral Ω g :=
  ⟨signedNonnegativeValue hΩ g,by rw [signedNonnegativeValue hΩ,ENNReal.ofReal_toReal hg.ne]⟩

abbrev AgreementWithNonnegativeIntegral := @p193_l24

theorem p158_l35 :
    ∃ f : Coordinates 1 → ℝ, ¬ AbsolutelyIntegrable univ (fun x => (f x:EReal)) := by
  obtain ⟨E,hE⟩ := remark_7_4_6
  refine ⟨E.indicator (fun _ => (1:ℝ)),fun h => ?_⟩
  have h' := p178_l22.mp h.measurable
  have he : univ ∩ E.indicator (fun _ => (1:ℝ)) ⁻¹' Ioi 0 = E := by
    ext x
    by_cases hx : x ∈ E <;> simp [hx]
  exact hE (he ▸ h' _ isOpen_Ioi)

abbrev PathologicalFunctionNotIntegrable := p158_l35

variable [NeZero n]

theorem integrateMagnitude (hf : AbsolutelyIntegrable Ω f) :
    nonnegativeIntegral Ω (magnitude f) =
    nonnegativeIntegral Ω (positivePart f) + nonnegativeIntegral Ω (negativePart f) := by
  obtain ⟨hp,hn,_⟩ := p192_l46 hf.domain hf.measurable
  exact (integralCongr (fun x _ => (p192_l48 f x).2.2.2)).trans (lemma_8_2_10 hp hn)

theorem p193_l27 (hf : AbsolutelyIntegrable Ω f) :
    |signedIntegral Ω f| ≤ (nonnegativeIntegral Ω (positivePart f)).toReal +
      (nonnegativeIntegral Ω (negativePart f)).toReal ∧
    (nonnegativeIntegral Ω (positivePart f)).toReal +
      (nonnegativeIntegral Ω (negativePart f)).toReal =
      (nonnegativeIntegral Ω (magnitude f)).toReal := by
  obtain ⟨_,_,hp,hn⟩ := p193_l13 hf
  constructor
  · unfold signedIntegral definition_8_3_2
    have hp' : 0 ≤ (nonnegativeIntegral Ω (positivePart f)).toReal := ENNReal.toReal_nonneg
    have hn' : 0 ≤ (nonnegativeIntegral Ω (negativePart f)).toReal := ENNReal.toReal_nonneg
    exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
  · rw [integrateMagnitude hf,ENNReal.toReal_add hp.ne hn.ne]

abbrev IntegralTriangleInequality := @p193_l27
abbrev exercise_8_3_1 := @p193_l27
abbrev VerifyIntegralTriangleInequality := @exercise_8_3_1

end

end Tao.Analysis2.Chapter08
