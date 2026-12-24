import Tao.Analysis2.Chapter08.RealIntegrals

/-! Proposition 8.3.3(b), following Exercise 8.3.2. Move
all negative parts to the opposite side of the equality.
Only nonnegative addition is needed before cancellation. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {n : ℕ} {Ω : Set (Coordinates n)} {f g : Coordinates n → ℝ}

theorem clampBalance (a b : ℝ) :
    ENNReal.ofReal (a+b) + (ENNReal.ofReal (-a) + ENNReal.ofReal (-b)) =
    ENNReal.ofReal (-(a+b)) + (ENNReal.ofReal a + ENNReal.ofReal b) := by
  have h (x : ℝ) : max x 0 - max (-x) 0 = x := by
    rcases le_total x 0 with hx|hx
    · rw [max_eq_right hx,max_eq_left (neg_nonneg.mpr hx)]
      ring
    · rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx)]
      ring
  have ht (x y z : ℝ) : ENNReal.ofReal x + (ENNReal.ofReal y + ENNReal.ofReal z) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩⟩
  apply (ENNReal.toReal_eq_toReal_iff' (ht _ _ _) (ht _ _ _)).mp
  simp only [ENNReal.toReal_add ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩),
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal']
  linarith [h a,h b,h (a+b)]

variable [NeZero n]

theorem integrableAdd (hf : RealIntegrable Ω f) (hg : RealIntegrable Ω g) :
    RealIntegrable Ω (f+g) := by
  have hm := (corollary_7_5_7 (realMeasurable hf) (realMeasurable hg)).1
  refine realCriterion.mpr ⟨hm,?_⟩
  have hb := proposition_8_2_6_c (Ω := Ω)
    (f := fun x => ENNReal.ofReal |(f+g) x|)
    (g := fun x => magnitude (fun y => (f y:EReal)) x + magnitude (fun y => (g y:EReal)) x)
    (fun x _ => (ENNReal.ofReal_le_ofReal (abs_add_le (f x) (g x))).trans ENNReal.ofReal_add_le)
  rw [lemma_8_2_10 (p192_l46 hf.domain hf.measurable).2.2
    (p192_l46 hg.domain hg.measurable).2.2] at hb
  exact hb.trans_lt (ENNReal.add_lt_top.mpr ⟨hf.finite,hg.finite⟩)

theorem p196_l38 {h : Coordinates n → ℝ} (hf : RealIntegrable Ω f)
    (hg : RealIntegrable Ω g) (hh : RealIntegrable Ω h) :
    (nonnegativeIntegral Ω (fun x => clamp f x + (clamp g x + clamp h x))).toReal =
      (nonnegativeIntegral Ω (clamp f)).toReal +
        ((nonnegativeIntegral Ω (clamp g)).toReal + (nonnegativeIntegral Ω (clamp h)).toReal) := by
  obtain ⟨h₁,h₁'⟩ := clampFacts hf
  obtain ⟨h₂,h₂'⟩ := clampFacts hg
  obtain ⟨h₃,h₃'⟩ := clampFacts hh
  rw [lemma_8_2_10 h₁ (measurableAdd h₂ h₃),lemma_8_2_10 h₂ h₃,
    ENNReal.toReal_add h₁'.ne (ENNReal.add_lt_top.mpr ⟨h₂',h₃'⟩).ne,
    ENNReal.toReal_add h₂'.ne h₃'.ne]

abbrev IntegrateThreePositiveParts := @p196_l38

theorem proposition_8_3_3_b (hf : RealIntegrable Ω f) (hg : RealIntegrable Ω g) :
    RealIntegrable Ω (f+g) ∧ realIntegral Ω (f+g) = realIntegral Ω f + realIntegral Ω g := by
  have hh := integrableAdd hf hg
  have he : (fun x => clamp (f+g) x + (clamp (-f) x + clamp (-g) x)) =
      (fun x => clamp (-(f+g)) x + (clamp f x + clamp g x)) :=
    funext fun x => clampBalance (f x) (g x)
  have eq := congrArg (fun u => (nonnegativeIntegral Ω u).toReal) he
  rw [p196_l38 hh (integrableNeg hf) (integrableNeg hg),
    p196_l38 (integrableNeg hh) hf hg] at eq
  refine ⟨hh,?_⟩
  rw [realIntegralParts,realIntegralParts,realIntegralParts]
  linarith

abbrev RealIntegralAddition := @proposition_8_3_3_b

theorem realIntegralSub (hf : RealIntegrable Ω f) (hg : RealIntegrable Ω g) :
    RealIntegrable Ω (f-g) ∧ realIntegral Ω (f-g) = realIntegral Ω f - realIntegral Ω g := by
  rw [sub_eq_add_neg,sub_eq_add_neg,← realIntegralNeg Ω g]
  exact proposition_8_3_3_b hf (integrableNeg hg)

end

end Tao.Analysis2.Chapter08
