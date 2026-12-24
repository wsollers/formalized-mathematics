import Tao.Analysis2.Chapter08.NonnegativeIntegral

/-! Proposition 8.2.6(a) and Exercise 8.2.1. A positive constant
times a characteristic function gives the required lower bound.
Use the countable family with heights 1/(k+1). -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {n : ℕ} {Ω E : Set (Coordinates n)} {f : Coordinates n → ℝ≥0∞}

theorem strictSuperlevel (hf : NonnegativeMeasurable Ω f) {a : ℝ} (ha : 0 ≤ a) :
    Lebesgue {x ∈ Ω | ENNReal.ofReal a < f x} := by
  have he : {x ∈ Ω | ENNReal.ofReal a < f x} =
      Ω ∩ (fun x => (f x:EReal)) ⁻¹' Ioi (a:EReal) := by
    ext x
    simp only [mem_setOf_eq,mem_inter_iff,mem_preimage,mem_Ioi]
    rw [← EReal.coe_ennreal_lt_coe_ennreal_iff,EReal.coe_ennreal_ofReal,max_eq_left ha]
  rw [he]
  exact hf a

theorem indicatorNonneg (E : Set (Coordinates n)) (x : Coordinates n) :
    0 ≤ characteristic E x := by
  by_cases h : x ∈ E <;> simp [characteristic,h]

theorem levelBound (hΩ : Lebesgue Ω) (hE : Lebesgue E) (hsub : E ⊆ Ω)
    {a : ℝ} (ha : 0 ≤ a) (h : ∀ x ∈ E, ENNReal.ofReal a ≤ f x) :
    ENNReal.ofReal a * outer E ≤ nonnegativeIntegral Ω f := by
  have hs := example_8_1_2 hΩ hE
  rw [← integralCharacteristic hE hsub,← proposition_8_1_10_c hs ha]
  refine minorantBound ⟨(lemma_8_1_3 hs hs a).2,
    fun x _ => mul_nonneg ha (indicatorNonneg E x),?_⟩
  intro x hx
  by_cases he : x ∈ E
  · simpa [characteristic,he] using h x he
  · simp [characteristic,he]

theorem p191_l11 (hf : NonnegativeMeasurable Ω f) (h : nonnegativeIntegral Ω f = 0)
    {a : ℝ} (ha : 0 < a) : outer {x ∈ Ω | ENNReal.ofReal a < f x} = 0 := by
  have hb := levelBound (nonnegativeDomain hf) (strictSuperlevel hf ha.le)
    (fun _ hx => hx.1) ha.le (f := f) (fun _ hx => hx.2.le)
  exact (mul_eq_zero.mp (le_antisymm (hb.trans_eq h) bot_le)).resolve_left
    (ENNReal.ofReal_pos.mpr ha).ne'

abbrev PositiveSuperlevelsNull := @p191_l11

theorem p191_l12 (hf : NonnegativeMeasurable Ω f) (h : nonnegativeIntegral Ω f = 0) :
    AlmostEvery Ω (fun x => f x = 0) := by
  let A (k : ℕ) := {x ∈ Ω | ENNReal.ofReal (1 / ((k:ℝ)+1)) < f x}
  have hz (k : ℕ) : outer (A k) = 0 := p191_l11 hf h (by positivity)
  have hs : {x ∈ Ω | f x ≠ 0} ⊆ ⋃ k, A k := by
    rintro x ⟨hx,hx'⟩
    obtain ⟨r,hr,hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (pos_iff_ne_zero.mpr hx')
    have hp : 0 < (r:ℝ) := by exact_mod_cast hr
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hp
    exact mem_iUnion.mpr ⟨k,hx,lt_of_le_of_lt (ENNReal.ofReal_le_coe.mpr hk.le) hr'⟩
  have hu := (lemma_7_2_5_vii hs).trans (lemma_7_2_5_x A)
  simp only [hz,tsum_zero] at hu
  exact le_antisymm hu bot_le

abbrev CountableThresholdUnion := @p191_l12

theorem proposition_8_2_6_a (hf : NonnegativeMeasurable Ω f) :
    0 ≤ nonnegativeIntegral Ω f ∧ nonnegativeIntegral Ω f ≤ ∞ ∧
    (nonnegativeIntegral Ω f = 0 ↔ AlmostEvery Ω (fun x => f x = 0)) := by
  refine ⟨bot_le,le_top,p191_l12 hf,fun h => le_antisymm (integralBound ?_) bot_le⟩
  intro s hs
  refine (p183_l56 hs.simple ?_).le
  have hsub : {x ∈ Ω | s x ≠ 0} ⊆ {x ∈ Ω | f x ≠ 0} := by
    rintro x ⟨hx,hx'⟩
    exact ⟨hx,((ENNReal.ofReal_pos.mpr (lt_of_le_of_ne
      (hs.nonneg x hx) hx'.symm)).trans_le (hs.below x hx)).ne'⟩
  exact le_antisymm ((lemma_7_2_5_vii hsub).trans_eq h) bot_le

abbrev NonnegativeIntegralBoundsAndVanishing := @proposition_8_2_6_a

end

end Tao.Analysis2.Chapter08
