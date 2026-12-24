import Tao.Analysis2.Chapter08.SignedIntegral

/-! Real-valued specializations used in Proposition 8.3.3.
Write the two parts as the nonnegative clamps of f and −f. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped ENNReal

variable {n : ℕ} {Ω : Set (Coordinates n)} {f g : Coordinates n → ℝ}

abbrev RealIntegrable (Ω : Set (Coordinates n)) (f : Coordinates n → ℝ) :=
  AbsolutelyIntegrable Ω (fun x => (f x:EReal))

abbrev realIntegral (Ω : Set (Coordinates n)) (f : Coordinates n → ℝ) :=
  signedIntegral Ω (fun x => (f x:EReal))

def clamp (f : Coordinates n → ℝ) := fun x => ENNReal.ofReal (f x)

theorem realCriterion : RealIntegrable Ω f ↔ MeasurableOnDomain Ω f ∧
    nonnegativeIntegral Ω (fun x => ENNReal.ofReal |f x|) < ∞ :=
  ⟨fun h => ⟨p178_l22.mp h.measurable,h.finite⟩,fun h =>
    ⟨measurableDomain h.1,p178_l22.mpr h.1,h.2⟩⟩

theorem realMeasurable (h : RealIntegrable Ω f) : MeasurableOnDomain Ω f :=
  (realCriterion.mp h).1

theorem positiveClamp (f : Coordinates n → ℝ) :
    positivePart (fun x => (f x:EReal)) = clamp f := rfl

theorem negativeClamp (f : Coordinates n → ℝ) :
    negativePart (fun x => (f x:EReal)) = clamp (-f) := by
  ext x
  simp [negativePart,clamp,← EReal.coe_neg]

theorem clampFacts (hf : RealIntegrable Ω f) :
    NonnegativeMeasurable Ω (clamp f) ∧ nonnegativeIntegral Ω (clamp f) < ∞ :=
  ⟨(p192_l46 hf.domain hf.measurable).1,(p193_l13 hf).2.2.1⟩

theorem realIntegralParts (Ω : Set (Coordinates n)) (f : Coordinates n → ℝ) :
    realIntegral Ω f = (nonnegativeIntegral Ω (clamp f)).toReal -
      (nonnegativeIntegral Ω (clamp (-f))).toReal := by
  rw [realIntegral,signedIntegral,definition_8_3_2,positiveClamp,negativeClamp]

theorem integrableNeg (hf : RealIntegrable Ω f) : RealIntegrable Ω (-f) := by
  apply realCriterion.mpr
  have h := realCriterion.mp hf
  constructor
  · exact measurableOfEquality (composeEverywhere h.1 (continuous_neg : Continuous (fun r : ℝ => -r))) rfl
  · simpa using h.2

theorem realIntegralNeg (Ω : Set (Coordinates n)) (f : Coordinates n → ℝ) :
    realIntegral Ω (-f) = -realIntegral Ω f := by
  rw [realIntegralParts,realIntegralParts,neg_neg,neg_sub]

theorem realIntegralOfNonnegative (hΩ : Lebesgue Ω) (hn : ∀ x ∈ Ω, 0 ≤ f x) :
    realIntegral Ω f = (nonnegativeIntegral Ω (clamp f)).toReal := by
  have he : EqOn (clamp (-f)) (fun _ => 0) Ω :=
    fun _ hx => ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (hn _ hx))
  rw [realIntegralParts,integralCongr he,integralZero hΩ,ENNReal.toReal_zero,sub_zero]

theorem proposition_8_3_3_c (hf : RealIntegrable Ω f) (hg : RealIntegrable Ω g)
    (h : ∀ x ∈ Ω, f x ≤ g x) : realIntegral Ω f ≤ realIntegral Ω g := by
  rw [realIntegralParts,realIntegralParts]
  exact sub_le_sub
    (ENNReal.toReal_mono (clampFacts hg).2.ne
      (proposition_8_2_6_c fun x hx => ENNReal.ofReal_le_ofReal (h x hx)))
    (ENNReal.toReal_mono (clampFacts (integrableNeg hf)).2.ne
      (proposition_8_2_6_c fun x hx => ENNReal.ofReal_le_ofReal (neg_le_neg (h x hx))))

abbrev RealIntegralMonotonicity := @proposition_8_3_3_c

theorem proposition_8_3_3_d (hΩ : Lebesgue Ω) (h : AlmostEvery Ω (fun x => f x = g x)) :
    realIntegral Ω f = realIntegral Ω g := by
  let A := {x ∈ Ω | f x ≠ g x}
  have he : EqOn f g (Ω \ A) := fun _ hx => Classical.byContradiction fun hn => hx.2 ⟨hx.1,hn⟩
  have hp : EqOn (clamp f) (clamp g) (Ω \ A) := fun _ hx => congrArg ENNReal.ofReal (he hx)
  have hn : EqOn (clamp (-f)) (clamp (-g)) (Ω \ A) :=
    fun _ hx => congrArg ENNReal.ofReal (congrArg Neg.neg (he hx))
  rw [realIntegralParts,realIntegralParts,remark_8_2_7 hΩ h hp,remark_8_2_7 hΩ h hn]

abbrev RealIntegralAlmostEverywhere := @proposition_8_3_3_d

end

end Tao.Analysis2.Chapter08
