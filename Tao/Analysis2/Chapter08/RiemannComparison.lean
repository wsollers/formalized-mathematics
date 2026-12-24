import Tao.Analysis2.Chapter08.DarbouxSteps
import Tao.Analysis2.Chapter08.EnvelopeCriterion

/-! Proposition 8.4.1. Apply the integral criterion after
squeezing the two Lebesgue envelopes by real numbers. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07 Analysis1.Chapter11
open scoped Classical ENNReal

variable {I : Set ℝ} {f : ℝ → ℝ} {A ε : ℝ}

theorem p198_l03 (hf : RI I f A) (hε : 0 < ε) :
    ((A-ε:ℝ):EReal) ≤ definition_8_3_5_lower (onLine I) (fun x => f (x 0)) ∧
    definition_8_3_5_upper (onLine I) (fun x => f (x 0)) ≤ ((A+ε:ℝ):EReal) := by
  obtain ⟨l,u,hl,hu,h,ha,_,_,hb⟩ := p197_l78 hf hε
  exact ⟨(EReal.coe_le_coe_iff.mpr ha).trans (lowerBound hl fun x hx => (h x hx).1),
    (upperBound hu (fun x hx => (h x hx).2)).trans (EReal.coe_le_coe_iff.mpr hb)⟩

abbrev SqueezeLebesgueByDarboux := @p198_l03

theorem p198_l13 (hf : RI I f A) :
    definition_8_3_5_lower (onLine I) (fun x => f (x 0)) = A ∧
    definition_8_3_5_upper (onLine I) (fun x => f (x 0)) = A := by
  let g (x : Coordinates 1) := f (x 0)
  have h := p195_l13 (onLine I) g
  have hl : (A:EReal) ≤ definition_8_3_5_lower (onLine I) g := by
    apply le_of_not_gt
    intro he
    obtain ⟨x,hx,hx'⟩ := EReal.lt_iff_exists_real_btwn.mp he
    have h₁ := (p198_l03 hf (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hx'))).1
    rw [sub_sub_cancel] at h₁
    exact hx.not_ge h₁
  have hu : definition_8_3_5_upper (onLine I) g ≤ A := by
    apply le_of_not_gt
    intro he
    obtain ⟨x,hx,hx'⟩ := EReal.lt_iff_exists_real_btwn.mp he
    have h₁ := (p198_l03 hf (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hx))).2
    rw [add_sub_cancel] at h₁
    exact hx'.not_ge h₁
  exact ⟨le_antisymm (h.trans hu) hl,le_antisymm hu (hl.trans h)⟩

abbrev BothLebesgueEnvelopesEqualRiemann := @p198_l13

theorem proposition_8_4_1 (hf : RI I f A) :
    RealIntegrable (onLine I) (fun x => f (x 0)) ∧
      realIntegral (onLine I) (fun x => f (x 0)) = A :=
  lemma_8_3_6 (p198_l13 hf).1 (p198_l13 hf).2

abbrev RiemannEqualsLebesgue := @proposition_8_4_1

theorem p198_l23 (hf : RiemannIntegrable I f) :
    RealIntegrable (onLine I) (fun x => f (x 0)) := by
  obtain ⟨_,h⟩ := hf
  exact (proposition_8_4_1 h).1

abbrev RiemannImpliesLebesgue := @p198_l23

end

end Tao.Analysis2.Chapter08
