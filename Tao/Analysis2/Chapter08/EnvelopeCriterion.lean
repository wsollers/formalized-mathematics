import Tao.Analysis2.Chapter08.EnvelopeLimits

/-! Lemma 8.3.6. Squeeze the integrals, then squeeze the values
outside the null set on which the two limits might differ. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {n : ℕ} [NeZero n] {Ω : Set (Coordinates n)} {f L U : Coordinates n → ℝ} {A : ℝ}
variable {l u : ℕ → Coordinates n → ℝ}

omit [NeZero n] in
theorem p195_l59 (hL : RealIntegrable Ω L) (hU : RealIntegrable Ω U)
    (hl : ∀ k, RealIntegrable Ω (l k)) (hu : ∀ k, RealIntegrable Ω (u k))
    (hd : ∀ k, ∀ x ∈ Ω, l k x ≤ L x ∧ U x ≤ u k x)
    (ha : ∀ k : ℕ, A - 1 / ((k:ℝ)+1) ≤ realIntegral Ω (l k))
    (hb : ∀ k, realIntegral Ω (u k) ≤ A + 1 / ((k:ℝ)+1)) :
    A ≤ realIntegral Ω L ∧ realIntegral Ω U ≤ A := by
  constructor
  · apply le_of_not_gt
    intro h
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
    linarith [ha k, proposition_8_3_3_c (hl k) hL (fun x hx => (hd k x hx).1)]
  · apply le_of_not_gt
    intro h
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
    linarith [hb k, proposition_8_3_3_c hU (hu k) (fun x hx => (hd k x hx).2)]

abbrev LimitingEnvelopeEstimates := @p195_l59

theorem p196_l03 (hL : RealIntegrable Ω L) (hU : RealIntegrable Ω U)
    (hb : ∀ x ∈ Ω, L x ≤ f x ∧ f x ≤ U x)
    (ha : A ≤ realIntegral Ω L ∧ realIntegral Ω U ≤ A) :
    realIntegral Ω L = A ∧ realIntegral Ω U = A ∧ realIntegral Ω (U-L) = 0 := by
  have h := proposition_8_3_3_c hL hU (fun x hx => (hb x hx).1.trans (hb x hx).2)
  have hl := le_antisymm (h.trans ha.2) ha.1
  have hu := le_antisymm ha.2 (ha.1.trans h)
  exact ⟨hl,hu,by rw [(realIntegralSub hU hL).2,hl,hu,sub_self]⟩

abbrev LimitingEnvelopeIntegrals := @p196_l03

theorem p196_l18 (hL : RealIntegrable Ω L) (hU : RealIntegrable Ω U)
    (hb : ∀ x ∈ Ω, L x ≤ f x ∧ f x ≤ U x) (he : realIntegral Ω L = realIntegral Ω U) :
    AlmostEvery Ω (fun x => L x = f x ∧ f x = U x) := by
  have h := exercise_8_3_3 hL hU (fun x hx => (hb x hx).1.trans (hb x hx).2) he
  refine le_antisymm ((lemma_7_2_5_vii ?_).trans_eq h) bot_le
  intro x hx
  refine ⟨hx.1,fun hx' => hx.2 ?_⟩
  obtain ⟨hl,hu⟩ := hb x hx.1
  exact ⟨le_antisymm hl (hu.trans_eq hx'.symm),le_antisymm hu (hx'.symm.trans_le hl)⟩

abbrev LimitingEnvelopesAgreeAlmostEverywhere := @p196_l18

theorem lemma_8_3_6 (hl : definition_8_3_5_lower Ω f = A)
    (hu : definition_8_3_5_upper Ω f = A) :
    RealIntegrable Ω f ∧ realIntegral Ω f = A := by
  choose l hl' hle ha using p195_l43 hl
  choose u hu' hge hc using p195_l35 hu
  obtain ⟨L,U,hL,hU,hb,hd⟩ := p195_l51 (f := f) hl' hu'
    (fun k x hx => ⟨hle k x hx,hge k x hx⟩)
  obtain ⟨he,he',_⟩ := p196_l03 hL hU hb (p195_l59 hL hU hl' hu' hd ha hc)
  have hh := p196_l18 hL hU hb (he.trans he'.symm)
  have hs : {x ∈ Ω | L x ≠ f x} ⊆ {x ∈ Ω | ¬ (L x = f x ∧ f x = U x)} :=
    fun _ hx => ⟨hx.1,fun h => hx.2 h.1⟩
  have ht : AlmostEvery Ω (fun x => L x = f x) :=
    le_antisymm ((lemma_7_2_5_vii hs).trans_eq hh) bot_le
  obtain ⟨hf,hi⟩ := p196_l20 hL ht
  exact ⟨hf,hi.trans he⟩

abbrev EqualLebesgueEnvelopesCriterion := @lemma_8_3_6

end

end Tao.Analysis2.Chapter08
