import Tao.Analysis2.Chapter08.RealIntegrals

/-! Proposition 8.3.3(a). Positive scaling acts on both parts.
For negative scalars take the opposite after positive scaling.
The zero case is separate. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped ENNReal

variable {n : ℕ} {Ω : Set (Coordinates n)} {f : Coordinates n → ℝ}

theorem integrableZero (hΩ : Lebesgue Ω) : RealIntegrable Ω (fun _ => 0) := by
  refine realCriterion.mpr ⟨measurableConstant hΩ 0,?_⟩
  simp only [abs_zero,ENNReal.ofReal_zero,integralZero hΩ,ENNReal.zero_lt_top]

theorem realIntegralZero (hΩ : Lebesgue Ω) : realIntegral Ω (fun _ => 0) = 0 := by
  rw [realIntegralOfNonnegative hΩ (fun _ _ => le_rfl)]
  have h : clamp (fun _ : Coordinates n => 0) = fun _ => 0 :=
    funext fun _ => ENNReal.ofReal_zero
  rw [h,integralZero hΩ,ENNReal.toReal_zero]

theorem clampScaling {c : ℝ} (hc : 0 < c) (Ω : Set (Coordinates n))
    (f : Coordinates n → ℝ) :
    (nonnegativeIntegral Ω (clamp (fun x => c * f x))).toReal =
      c * (nonnegativeIntegral Ω (clamp f)).toReal := by
  have he : clamp (fun x => c * f x) = (fun x => ENNReal.ofReal c * clamp f x) :=
    funext fun _ => ENNReal.ofReal_mul hc.le
  rw [he,proposition_8_2_6_b Ω _ hc,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le]

theorem positiveScaling (hf : RealIntegrable Ω f) {c : ℝ} (hc : 0 < c) :
    RealIntegrable Ω (fun x => c * f x) ∧
    realIntegral Ω (fun x => c * f x) = c * realIntegral Ω f := by
  constructor
  · have hm := (corollary_7_5_7 (measurableConstant hf.domain c) (realMeasurable hf)).2.2.1
    refine realCriterion.mpr ⟨hm,?_⟩
    have he : (fun x => ENNReal.ofReal |c * f x|) =
        fun x => ENNReal.ofReal c * ENNReal.ofReal |f x| := by
      funext x
      rw [abs_mul,abs_of_pos hc,ENNReal.ofReal_mul hc.le]
    rw [he,proposition_8_2_6_b Ω (fun x => ENNReal.ofReal |f x|) hc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (realCriterion.mp hf).2
  · have he : -(fun x => c * f x) = fun x => c * (-f) x := by
      funext x
      simp
    rw [realIntegralParts,realIntegralParts,he,clampScaling hc,clampScaling hc,mul_sub]

theorem proposition_8_3_3_a (hf : RealIntegrable Ω f) (c : ℝ) :
    RealIntegrable Ω (fun x => c * f x) ∧
    realIntegral Ω (fun x => c * f x) = c * realIntegral Ω f := by
  rcases lt_trichotomy 0 c with h|h|h
  · exact positiveScaling hf h
  · subst c
    simpa using And.intro (integrableZero hf.domain) (realIntegralZero hf.domain)
  · obtain ⟨hg,he⟩ := positiveScaling hf (neg_pos.mpr h)
    have hneg := realIntegralNeg Ω (fun x => (-c) * f x)
    rw [he] at hneg
    have heq : -(fun x => (-c) * f x) = fun x => c * f x := by
      funext x
      simp
    rw [heq,neg_mul,neg_neg] at hneg
    exact ⟨heq ▸ integrableNeg hg,hneg⟩

abbrev RealIntegralScaling := @proposition_8_3_3_a

end

end Tao.Analysis2.Chapter08
