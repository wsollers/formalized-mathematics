import Tao.Analysis2.Chapter08.EnvelopeCriterion
import Tao.Analysis2.Chapter08.SignedMovingSeries

/-! PDF 198. Pass from an integrable real function on a
measurable subset to its zero extension on the ambient space. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {n : ℕ} {Ω E : Set (Coordinates n)} {f : Coordinates n → ℝ}

theorem extendMeasurable (hΩ : Lebesgue Ω) (hf : MeasurableOnDomain E f) (hs : E ⊆ Ω) :
    MeasurableOnDomain Ω (E.indicator f) := by
  intro V hv
  by_cases h : (0:ℝ) ∈ V
  · have he : Ω ∩ E.indicator f ⁻¹' V = (E ∩ f ⁻¹' V) ∪ (Ω \ E) := by
      ext x
      by_cases hx : x ∈ E
      · simp [hx,hs hx]
      · simp [hx,h]
    rw [he]
    exact (lemma_7_4_4_c (hf V hv) (measurableDifference hΩ (measurableDomain hf))).2
  have he : Ω ∩ E.indicator f ⁻¹' V = E ∩ f ⁻¹' V := by
    ext x
    by_cases hx : x ∈ E
    · simp [hx,hs hx]
    · simp [hx,h]
  rw [he]
  exact hf V hv

theorem indicatorMap {α β : Type} [Zero α] [Zero β] {F : α → β} (h : F 0 = 0)
    (E : Set (Coordinates n)) (f : Coordinates n → α) :
    (fun x => F (E.indicator f x)) = E.indicator (fun x => F (f x)) := by
  funext x
  by_cases hx : x ∈ E <;> simp [hx,h]

theorem p198_l45 (hΩ : Lebesgue Ω) (hf : RealIntegrable E f) (hs : E ⊆ Ω) :
    RealIntegrable Ω (E.indicator f) ∧ realIntegral Ω (E.indicator f) = realIntegral E f := by
  have h (F : ℝ → ℝ≥0∞) (hF : F 0 = 0) :
      nonnegativeIntegral Ω (fun x => F (E.indicator f x)) =
      nonnegativeIntegral E (fun x => F (f x)) := by
    rw [indicatorMap hF]
    exact (proposition_8_2_6_e hΩ hf.domain hs _).1.symm
  refine ⟨realCriterion.mpr ⟨extendMeasurable hΩ (realMeasurable hf) hs,?_⟩,?_⟩
  · exact (h (fun t => ENNReal.ofReal |t|) (by simp)).trans_lt (realCriterion.mp hf).2
  · rw [realIntegralParts,realIntegralParts]
    exact congrArg₂ (fun a b : ℝ≥0∞ => a.toReal - b.toReal)
      (h ENNReal.ofReal ENNReal.ofReal_zero) (h (fun t => ENNReal.ofReal (-t)) (by simp))

abbrev RealIntegralExtensionByZero := @p198_l45

theorem realConstant (hΩ : Lebesgue Ω) (ht : outer Ω < ∞) (a : ℝ) :
    RealIntegrable Ω (fun _ => a) ∧ realIntegral Ω (fun _ => a) = a * (outer Ω).toReal := by
  obtain ⟨hi,he⟩ := realIndicatorIntegral hΩ hΩ Subset.rfl ht
  obtain ⟨hj,hj'⟩ := proposition_8_3_3_a hi a
  have hh : AlmostEvery Ω (fun x => a * characteristic Ω x = a) := by
    have hn : {x ∈ Ω | ¬ a * characteristic Ω x = a} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      exact hx.2 (by rw [characteristic,indicator_of_mem hx.1,mul_one])
    exact (congrArg outer hn).trans lemma_7_2_5_v
  obtain ⟨hf,hi'⟩ := p196_l20 (g := fun _ => a) hj hh
  exact ⟨hf,hi'.trans (hj'.trans (congrArg (a * ·) he))⟩

end

end Tao.Analysis2.Chapter08
