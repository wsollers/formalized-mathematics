import Tao.Analysis2.Chapter08.IntegralByZero

/-! PDF 201. Two upper bounds give matching lower bounds by
subtracting majorants from an integrable function. Use this first
for the outer integrals, then on each nonexceptional section. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {n : ℕ} [NeZero n] {Ω : Set (Coordinates n)} {f g h : Coordinates n → ℝ}
variable {a b : ℝ}

theorem p201_l04 (hh : RealIntegrable Ω h) (he : realIntegral Ω h = a + b)
    (hb : ∀ x ∈ Ω, h x ≤ f x + g x)
    (hg : definition_8_3_5_upper Ω g ≤ b) :
    (a:EReal) ≤ definition_8_3_5_lower Ω f := by
  apply le_of_not_gt
  intro hlt
  obtain ⟨t,ht,hta⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  have h₁ : definition_8_3_5_upper Ω g < ((a+b-t:ℝ):EReal) :=
    hg.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith [EReal.coe_lt_coe_iff.mp hta]))
  unfold definition_8_3_5_upper at h₁
  obtain ⟨⟨u,hu,hu'⟩,h₂⟩ := iInf_lt_iff.mp h₁
  have h₃ : realIntegral Ω u < a+b-t := EReal.coe_lt_coe_iff.mp h₂
  obtain ⟨hi,hi'⟩ := realIntegralSub hh hu
  have h₄ : (realIntegral Ω (h-u):EReal) ≤ definition_8_3_5_lower Ω f :=
    lowerBound hi (fun x hx => sub_le_iff_le_add.mpr ((hb x hx).trans (add_le_add le_rfl (hu' x hx))))
  have h₅ := EReal.coe_lt_coe_iff.mp (h₄.trans_lt ht)
  linarith

abbrev LowerEstimateFromComplement := @p201_l04

theorem p201_l28 (hh : RealIntegrable Ω h) (he : realIntegral Ω h = a + b)
    (hb : ∀ x ∈ Ω, h x ≤ f x + g x)
    (hf : definition_8_3_5_upper Ω f ≤ a) (hg : definition_8_3_5_upper Ω g ≤ b) :
    definition_8_3_5_lower Ω f = a ∧ definition_8_3_5_upper Ω f = a := by
  have hl := p201_l04 hh he hb hg
  have hu := p195_l13 Ω f
  exact ⟨le_antisymm (hu.trans hf) hl,le_antisymm hf (hl.trans hu)⟩

abbrev ComplementGivesEqualEnvelopes := @p201_l28

theorem p201_l38 (hh : RealIntegrable Ω h) (he : realIntegral Ω h = a + b)
    (hb : ∀ x ∈ Ω, h x ≤ f x + g x)
    (hf : definition_8_3_5_upper Ω f ≤ a) (hg : definition_8_3_5_upper Ω g ≤ b) :
    RealIntegrable Ω f ∧ realIntegral Ω f = a := by
  obtain ⟨hl,hu⟩ := p201_l28 hh he hb hf hg
  exact lemma_8_3_6 hl hu

abbrev IntegrateUsingComplement := @p201_l38

theorem p201_l51 (hh : RealIntegrable Ω h) (he : realIntegral Ω h = a + b)
    (hb : ∀ x ∈ Ω, h x ≤ f x + g x)
    (hf : definition_8_3_5_upper Ω f ≤ a) (hg : definition_8_3_5_upper Ω g ≤ b) :
    RealIntegrable Ω (h-g) ∧ realIntegral Ω (h-g) = a ∧
    realIntegral Ω (f-(h-g)) = 0 ∧ AlmostEvery Ω (fun x => h x = f x + g x) := by
  obtain ⟨hi,hi'⟩ := p201_l38 hh he hb hf hg
  obtain ⟨hj,hj'⟩ := p201_l38 hh (he.trans (add_comm a b))
    (fun x hx => (hb x hx).trans_eq (add_comm _ _)) hg hf
  obtain ⟨hk,hk'⟩ := realIntegralSub hh hj
  obtain ⟨hl,hl'⟩ := proposition_8_3_3_b hi hj
  have h : realIntegral Ω (h-g) = a := by rw [hk',he,hj',add_sub_cancel_right]
  exact ⟨hk,h,by rw [(realIntegralSub hi hk).2,hi',h,sub_self],
    exercise_8_3_3 (g := f+g) hh hl hb (by rw [hl',hi',hj',he])⟩

abbrev IntegralGapVanishes := @p201_l51

end

end Tao.Analysis2.Chapter08
