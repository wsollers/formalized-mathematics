import Tao.Analysis2.Chapter08.IntegralByZero

/-! The series used to prove (8.2) can be infinite at exceptional
points. Keep the upper Lebesgue integral defined by real majorants.
When the series integral is finite, repair its real representative
on that null set before applying the definition. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {n : ℕ} {Ω : Set (Coordinates n)} {F : Coordinates n → ℝ≥0∞}
variable {g : Coordinates n → ℝ}

theorem finiteNonnegativeIntegral (hm : NonnegativeMeasurable Ω F)
    (ht : nonnegativeIntegral Ω F < ∞) :
    RealIntegrable Ω (fun x => (F x).toReal) ∧
      realIntegral Ω (fun x => (F x).toReal) = (nonnegativeIntegral Ω F).toReal := by
  let f (x) := (F x).toReal
  have hΩ := nonnegativeDomain hm
  have hz := lemma_8_2_14 hm ht
  have he : EqOn F (clamp f) (Ω \ {x ∈ Ω | F x = ∞}) :=
    fun x hx => (ENNReal.ofReal_toReal (show F x ≠ ∞ from fun h => hx.2 ⟨hx.1,h⟩)).symm
  have hc := nullModificationMeasurable hm hz he
  have hi := remark_8_2_7 hΩ hz he
  have hnn (x) : 0 ≤ f x := ENNReal.toReal_nonneg
  have hf : MeasurableOnDomain Ω f := by
    apply p178_l22.mp
    exact extendedCongr hc fun x _ => by
      change (ENNReal.ofReal (f x):EReal) = (f x:EReal)
      rw [EReal.coe_ennreal_ofReal,max_eq_left (hnn x)]
  refine ⟨realCriterion.mpr ⟨hf,?_⟩,?_⟩
  · change nonnegativeIntegral Ω (fun x => ENNReal.ofReal |f x|) < ∞
    simp_rw [abs_of_nonneg (hnn _)]
    exact hi.symm.trans_lt ht
  · rw [realIntegralOfNonnegative hΩ (fun x _ => hnn x)]
    exact congrArg ENNReal.toReal hi.symm

theorem upperViaNonnegativeMajorant (hm : NonnegativeMeasurable Ω F)
    (hb : ∀ x ∈ Ω, ENNReal.ofReal (g x) ≤ F x) :
    definition_8_3_5_upper Ω g ≤ (nonnegativeIntegral Ω F : EReal) := by
  by_cases h : nonnegativeIntegral Ω F = ∞
  · simp [h]
  obtain ⟨hi,he⟩ := finiteNonnegativeIntegral hm (lt_top_iff_ne_top.mpr h)
  let f (x) := (F x).toReal
  let u (x) := max (g x) (f x)
  have hz := lemma_8_2_14 hm (lt_top_iff_ne_top.mpr h)
  have hs : {x ∈ Ω | f x ≠ u x} ⊆ {x ∈ Ω | F x = ∞} := by
    intro x hx
    refine ⟨hx.1,?_⟩
    by_contra hfin
    have ha : g x ≤ f x := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
      ((hb x hx.1).trans_eq (ENNReal.ofReal_toReal hfin).symm)
    exact hx.2 (max_eq_right ha).symm
  have hh : AlmostEvery Ω (fun x => f x = u x) :=
    le_antisymm ((lemma_7_2_5_vii hs).trans_eq hz) bot_le
  obtain ⟨hu,hu'⟩ := p196_l20 hi hh
  refine (upperBound hu (fun x _ => le_max_left _ _)).trans_eq ?_
  rw [hu',he,EReal.coe_ennreal_toReal h]

end

end Tao.Analysis2.Chapter08
