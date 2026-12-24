import Tao.Analysis2.Chapter08.DisjointIntegral

/-! Proposition 8.1.10(a). The nonzero set is a finite union
of positive level sets, each forced to have measure zero when
the integral vanishes. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {n : ℕ} {Ω : Set (Coordinates n)} {f : Coordinates n → ℝ}

def p183_l27 (Ω : Set (Coordinates n)) (P : Coordinates n → Prop) :=
  outer {x ∈ Ω | ¬ P x} = 0

abbrev AlmostEvery (Ω : Set (Coordinates n)) (P : Coordinates n → Prop) :=
  p183_l27 Ω P

theorem p183_l33 (hf : SimpleOn Ω f) (x) (hx : x ∈ Ω) :
    f x = ∑ a ∈ hf.2.toFinset with a ≠ 0, a * characteristic (level Ω f a) x := by
  by_cases h : f x = 0
  · rw [h]
    exact (Finset.sum_eq_zero fun a ha => by
      have hn : f x ≠ a := fun he => (Finset.mem_filter.mp ha).2 (he.symm.trans h)
      simp [characteristic,level,hn]).symm
  rw [Finset.sum_eq_single (f x)]
  · simp [characteristic,level,hx]
  · intro a _ ha
    simp [characteristic,level,Ne.symm ha]
  · exact fun he => (he (Finset.mem_filter.mpr ⟨hf.2.mem_toFinset.mpr
      (mem_image_of_mem _ hx),h⟩)).elim

abbrev NonzeroLevelExpansion := @p183_l33

theorem p183_l56 (hf : SimpleOn Ω f) (h : AlmostEvery Ω (fun x => f x = 0)) :
    simpleIntegral Ω f = 0 := by
  rw [p181_l35 hf]
  refine Finset.sum_eq_zero fun a ha => ?_
  have hn := (Finset.mem_filter.mp ha).2.ne'
  have hs : level Ω f a ⊆ {x ∈ Ω | f x ≠ 0} :=
    fun x hx => ⟨hx.1,fun he => hn (hx.2.symm.trans he)⟩
  have hz : outer (level Ω f a) = 0 :=
    le_antisymm ((lemma_7_2_5_vii hs).trans_eq h) bot_le
  rw [hz,mul_zero]

abbrev NullSupportSimpleIntegral := @p183_l56

theorem p183_l59 (hf : SimpleOn Ω f) (hn : ∀ x ∈ Ω, 0 ≤ f x)
    (h : simpleIntegral Ω f = 0) : AlmostEvery Ω (fun x => f x = 0) := by
  let S := hf.2.toFinset.filter (fun a => 0 < a)
  let A (a : S) := level Ω f a
  have hs : {x ∈ Ω | f x ≠ 0} ⊆ ⋃ a, A a := by
    rintro x ⟨hx,hx'⟩
    exact mem_iUnion.mpr ⟨⟨f x,Finset.mem_filter.mpr ⟨hf.2.mem_toFinset.mpr
      (mem_image_of_mem f hx),lt_of_le_of_ne (hn x hx) hx'.symm⟩⟩,hx,rfl⟩
  rw [p181_l35 hf] at h
  have hz (a : S) : outer (A a) = 0 := by
    have he : ENNReal.ofReal a * outer (A a) = 0 :=
      le_antisymm ((Finset.single_le_sum
        (f := fun r => ENNReal.ofReal r * outer (level Ω f r))
        (fun _ _ => bot_le) a.property).trans_eq h) bot_le
    exact (mul_eq_zero.mp he).resolve_left
      (ENNReal.ofReal_pos.mpr (Finset.mem_filter.mp a.property).2).ne'
  have hu := (lemma_7_2_5_vii hs).trans (lemma_7_2_5_viii A)
  simp only [hz,Finset.sum_const_zero] at hu
  exact le_antisymm hu bot_le

abbrev ZeroSimpleIntegralForcesNullSupport := @p183_l59

theorem proposition_8_1_10_a (hf : SimpleOn Ω f) (hn : ∀ x ∈ Ω, 0 ≤ f x) :
    0 ≤ simpleIntegral Ω f ∧ simpleIntegral Ω f ≤ ∞ ∧
    (simpleIntegral Ω f = 0 ↔ AlmostEvery Ω (fun x => f x = 0)) :=
  ⟨bot_le,le_top,p183_l59 hf hn,p183_l56 hf⟩

abbrev SimpleIntegralBoundsAndVanishing := @proposition_8_1_10_a

end

end Tao.Analysis2.Chapter08
