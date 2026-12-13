import Bruckner.ElementaryRealAnalysis.Chapter05.LimitCompositionIndicators
import Bruckner.ElementaryRealAnalysis.Chapter05.LimitExtremesExamples
import Bruckner.ElementaryRealAnalysis.Chapter07.DiniCore
import Mathlib.Analysis.Real.Pi.Irrational

/-! Examples 7.26 and 7.29, Exercises 7.8.1(a,d). The signs in the
display on PDF 463:21 belong to the indicator in (a), not to the function
in the example. Both rational and irrational branches recur on each side. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Topology Real
open Chapter04 (RationalPoints)
open Chapter05 (RealCharacteristic)

noncomputable section

abbrev example_7_26_function := RealCharacteristic RationalPointsᶜ
abbrev IrrationalIndicator := example_7_26_function

theorem p461_l44 (x : ℝ) :
    (x ∈ RationalPoints → IrrationalIndicator x = 0) ∧
    (Irrational x → IrrationalIndicator x = 1) := by
  exact ⟨fun hx => indicator_of_notMem (show x ∉ RationalPointsᶜ from fun h => h hx) _,
    fun hx => indicator_of_mem (show x ∈ RationalPointsᶜ from hx) _⟩

abbrev IrrationalIndicatorValues := p461_l44

namespace DiniCore

private theorem splitSide {l : Filter ℝ} {S : Set ℝ} {q u v : ℝ → ℝ} {a b : EReal}
    (hs : ∃ᶠ y in l, y ∈ S) (ht : ∃ᶠ y in l, y ∉ S)
    (he : ∀ᶠ y in l, (y ∈ S → q y = u y) ∧ (y ∉ S → q y = v y))
    (hu : Tendsto (fun y => (u y : EReal)) l (𝓝 a))
    (hv : Tendsto (fun y => (v y : EReal)) l (𝓝 b)) :
    limsup (fun y => (q y : EReal)) l = a ⊔ b ∧
    liminf (fun y => (q y : EReal)) l = a ⊓ b := by
  haveI : (l ⊓ 𝓟 S).NeBot := frequently_mem_iff_neBot.mp hs
  haveI : (l ⊓ 𝓟 Sᶜ).NeBot := frequently_iff_neBot.mp ht
  have h₁ : Tendsto (fun y => (q y : EReal)) (l ⊓ 𝓟 S) (𝓝 a) := by
    apply (hu.mono_left inf_le_left).congr'
    exact eventually_inf_principal.mpr (he.mono fun y h hy =>
      congrArg (fun z : ℝ => (z : EReal)) (h.1 hy).symm)
  have h₂ : Tendsto (fun y => (q y : EReal)) (l ⊓ 𝓟 Sᶜ) (𝓝 b) := by
    apply (hv.mono_left inf_le_left).congr'
    exact eventually_inf_principal.mpr (he.mono fun y h hy =>
      congrArg (fun z : ℝ => (z : EReal)) (h.2 hy).symm)
  have hsplit : l = (l ⊓ 𝓟 S) ⊔ (l ⊓ 𝓟 Sᶜ) := by
    rw [← inf_sup_left, sup_principal, union_compl_self, principal_univ]
    simp
  rw [hsplit, limsup_sup_filter, liminf_sup_filter, h₁.limsup_eq, h₂.limsup_eq,
    h₁.liminf_eq, h₂.liminf_eq]
  exact ⟨rfl, rfl⟩

private theorem splitSlopes {f u v : ℝ → ℝ} {x : ℝ} {a b c d : EReal}
    (he : ∀ y, y ≠ x → (y ∈ RationalPoints → slope f x y = u y) ∧
      (y ∉ RationalPoints → slope f x y = v y))
    (hu : Tendsto (fun y => (u y : EReal)) (𝓝[>] x) (𝓝 a))
    (hv : Tendsto (fun y => (v y : EReal)) (𝓝[>] x) (𝓝 b))
    (hu' : Tendsto (fun y => (u y : EReal)) (𝓝[<] x) (𝓝 c))
    (hv' : Tendsto (fun y => (v y : EReal)) (𝓝[<] x) (𝓝 d)) :
    UpperRightDini f x = a ⊔ b ∧ LowerRightDini f x = a ⊓ b ∧
    UpperLeftDini f x = c ⊔ d ∧ LowerLeftDini f x = c ⊓ d := by
  obtain ⟨hr, hl⟩ := Chapter05.LimitExtremes.rational_frequencies x
  have h : ∀ᶠ y in 𝓝[≠] x, (y ∈ RationalPoints → slope f x y = u y) ∧
      (y ∉ RationalPoints → slope f x y = v y) := eventually_nhdsWithin_of_forall he
  have r := splitSide hr.1 hr.2 (h.filter_mono (nhdsGT_le_nhdsNE x)) hu hv
  exact ⟨r.1, r.2, splitSide hl.1 hl.2 (h.filter_mono (nhdsLT_le_nhdsNE x)) hu' hv'⟩

private theorem inverseShift (x : ℝ) :
    Tendsto (fun y => (y - x)⁻¹) (𝓝[>] x) atTop ∧
    Tendsto (fun y => (y - x)⁻¹) (𝓝[<] x) atBot := by
  have h : Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) := by
    simpa only [id_eq, sub_self] using (tendsto_id (x := 𝓝 x)).sub_const x
  constructor
  · refine tendsto_inv_nhdsGT_zero.comp (f := fun y => y - x) ?_
    exact tendsto_nhdsWithin_iff.mpr ⟨h.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hy => sub_pos.mpr (mem_Ioi.mp hy)⟩
  · refine tendsto_inv_nhdsLT_zero.comp (f := fun y => y - x) ?_
    exact tendsto_nhdsWithin_iff.mpr ⟨h.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hy => sub_neg.mpr (mem_Iio.mp hy)⟩

private theorem negInverseShift (x : ℝ) :
    Tendsto (fun y => (↑(-(y - x)⁻¹) : EReal)) (𝓝[>] x) (𝓝 ⊥) ∧
    Tendsto (fun y => (↑(-(y - x)⁻¹) : EReal)) (𝓝[<] x) (𝓝 ⊤) := by
  obtain ⟨hr, hl⟩ := inverseShift x
  exact ⟨EReal.tendsto_coe_nhds_bot_iff.mpr (tendsto_neg_atTop_atBot.comp hr),
    EReal.tendsto_coe_nhds_top_iff.mpr (tendsto_neg_atBot_atTop.comp hl)⟩

end DiniCore

open DiniCore

theorem example_7_29_corrected {x : ℝ} (hx : x ∈ RationalPoints) :
    UpperRightDini IrrationalIndicator x = ⊤ ∧ LowerRightDini IrrationalIndicator x = 0 ∧
    UpperLeftDini IrrationalIndicator x = 0 ∧ LowerLeftDini IrrationalIndicator x = ⊥ := by
  obtain ⟨hr, hl⟩ := inverseShift x
  have he (y : ℝ) (_ : y ≠ x) :
      (y ∈ RationalPoints → slope IrrationalIndicator x y = 0) ∧
      (y ∉ RationalPoints → slope IrrationalIndicator x y = (y - x)⁻¹) := by
    rw [slope_def_field, (p461_l44 x).1 hx]
    constructor
    · intro hy
      rw [(p461_l44 y).1 hy, sub_zero, zero_div]
    · intro hy
      rw [(p461_l44 y).2 hy, sub_zero, one_div]
  simpa using splitSlopes (u := fun _ => 0) (v := fun y => (y - x)⁻¹)
    he tendsto_const_nhds (EReal.tendsto_coe_nhds_top_iff.mpr hr)
      tendsto_const_nhds (EReal.tendsto_coe_nhds_bot_iff.mpr hl)

abbrev IrrationalIndicatorDiniValuesAtRationals := @example_7_29_corrected

theorem example_7_29_obstruction {x : ℝ} (hx : x ∈ RationalPoints) :
    ¬ (UpperRightDini IrrationalIndicator x = 0 ∧ LowerRightDini IrrationalIndicator x = ⊥ ∧
      UpperLeftDini IrrationalIndicator x = ⊤ ∧ LowerLeftDini IrrationalIndicator x = 0) := by
  intro h
  exact EReal.top_ne_zero ((example_7_29_corrected hx).1.symm.trans h.1)

abbrev PrintedDiniDisplayFailsAtEveryRational := @example_7_29_obstruction

theorem p463_l22 {x : ℝ} (hx : Irrational x) :
    UpperRightDini IrrationalIndicator x = 0 ∧ LowerRightDini IrrationalIndicator x = ⊥ ∧
    UpperLeftDini IrrationalIndicator x = ⊤ ∧ LowerLeftDini IrrationalIndicator x = 0 := by
  obtain ⟨hr, hl⟩ := negInverseShift x
  have he (y : ℝ) (_ : y ≠ x) :
      (y ∈ RationalPoints → slope IrrationalIndicator x y = -(y - x)⁻¹) ∧
      (y ∉ RationalPoints → slope IrrationalIndicator x y = 0) := by
    rw [slope_def_field, (p461_l44 x).2 hx]
    constructor
    · intro hy
      rw [(p461_l44 y).1 hy, zero_sub, neg_div, one_div]
    · intro hy
      rw [(p461_l44 y).2 hy, sub_self, zero_div]
  simpa using splitSlopes (u := fun y => -(y - x)⁻¹) (v := fun _ => 0)
    he hr tendsto_const_nhds hl tendsto_const_nhds

abbrev IrrationalIndicatorDiniValuesAtIrrationals := @p463_l22

theorem example_7_26 (x : ℝ) :
    ¬ ContinuousWithinAt IrrationalIndicator (Ioi x) x ∧
    ¬ ContinuousWithinAt IrrationalIndicator (Iio x) x ∧
    (¬ ∃ d : EReal, HasRightDerivativeOn IrrationalIndicator d univ x) ∧
    (¬ ∃ d : EReal, HasLeftDerivativeOn IrrationalIndicator d univ x) ∧
    (¬ ∃ d : EReal, HasExtendedDerivativeWithin IrrationalIndicator d univ x) := by
  have bad (l : Filter ℝ) (h : ¬ ∃ d : ℝ, Tendsto (RealCharacteristic RationalPoints) l (𝓝 d)) :
      ¬ Tendsto IrrationalIndicator l (𝓝 (IrrationalIndicator x)) := by
    intro hc
    apply h
    refine ⟨1 - IrrationalIndicator x, (tendsto_const_nhds.sub hc).congr' ?_⟩
    apply Eventually.of_forall
    intro y
    dsimp only
    by_cases hy : y ∈ RationalPoints
    · rw [(p461_l44 y).1 hy, (Chapter05.p318_l33 y).1 hy, sub_zero]
    · rw [(p461_l44 y).2 hy, (Chapter05.p318_l33 y).2 hy, sub_self]
  have h := Chapter05.p319_l06 x
  refine ⟨bad _ h.1, bad _ h.2, ?_⟩
  by_cases hx : x ∈ RationalPoints
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := example_7_29_corrected hx
    exact noDerivative (by rw [h₁, h₂]; exact EReal.top_ne_zero)
      (by rw [h₃, h₄]; exact EReal.zero_ne_bot)
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := p463_l22 (x := x) hx
    exact noDerivative (by rw [h₁, h₂]; exact EReal.zero_ne_bot)
      (by rw [h₃, h₄]; exact EReal.top_ne_zero)

abbrev IrrationalIndicatorHasNoSideContinuityOrDerivative := example_7_26

theorem exercise_7_8_1_a :
    let g := RealCharacteristic RationalPoints
    UpperRightDini g π = ⊤ ∧ LowerRightDini g π = 0 ∧
    UpperLeftDini g π = 0 ∧ LowerLeftDini g π = ⊥ := by
  intro g
  obtain ⟨hr, hl⟩ := inverseShift π
  have he (y : ℝ) (_ : y ≠ π) :
      (y ∈ RationalPoints → slope g π y = (y - π)⁻¹) ∧
      (y ∉ RationalPoints → slope g π y = 0) := by
    unfold g
    rw [slope_def_field, (Chapter05.p318_l33 π).2 irrational_pi]
    constructor
    · intro hy
      rw [(Chapter05.p318_l33 y).1 hy, sub_zero, one_div]
    · intro hy
      rw [(Chapter05.p318_l33 y).2 hy, sub_zero, zero_div]
  simpa using splitSlopes (u := fun y => (y - π)⁻¹) (v := fun _ => 0)
    he (EReal.tendsto_coe_nhds_top_iff.mpr hr) tendsto_const_nhds
      (EReal.tendsto_coe_nhds_bot_iff.mpr hl) tendsto_const_nhds

abbrev RationalIndicatorDiniValuesAtPi := exercise_7_8_1_a

theorem exercise_7_8_1_d :
    let u := RationalPoints.indicator (fun y : ℝ => y ^ 2)
    (UpperRightDini u 0 = 0 ∧ LowerRightDini u 0 = 0 ∧
      UpperLeftDini u 0 = 0 ∧ LowerLeftDini u 0 = 0) ∧
    (UpperRightDini u 1 = (↑(2 : ℝ) : EReal) ∧ LowerRightDini u 1 = ⊥ ∧
      UpperLeftDini u 1 = ⊤ ∧ LowerLeftDini u 1 = (↑(2 : ℝ) : EReal)) := by
  intro u
  constructor
  · have hd : HasDerivAt u 0 0 := by
      refine (example_7_5 (f := u) (Eventually.of_forall fun y => ?_)).2
      by_cases hy : y ∈ RationalPoints
      · exact le_of_eq (by rw [show u y = y ^ 2 from indicator_of_mem hy _,
          abs_of_nonneg (sq_nonneg _)])
      · rw [show u y = 0 from indicator_of_notMem hy _, abs_zero]
        exact sq_nonneg _
    exact (exercise_7_8_2_finite u 0 0).mp hd
  · obtain ⟨hr, hl⟩ := negInverseShift 1
    have hu : u 1 = 1 := by
      rw [show u 1 = 1 ^ 2 from indicator_of_mem (show (1 : ℝ) ∈ RationalPoints from
        ⟨1, Rat.cast_one⟩) _, one_pow]
    have he (y : ℝ) (hy : y ≠ 1) :
        (y ∈ RationalPoints → slope u 1 y = y + 1) ∧
        (y ∉ RationalPoints → slope u 1 y = -(y - 1)⁻¹) := by
      rw [slope_def_field, hu]
      constructor
      · intro hq
        rw [show u y = y ^ 2 from indicator_of_mem hq _]
        exact (div_eq_iff (sub_ne_zero.mpr hy)).mpr (by ring)
      · intro hi
        rw [show u y = 0 from indicator_of_notMem hi _, zero_sub, neg_div, one_div]
    have ht : Tendsto (fun y : ℝ => (↑(y + 1) : EReal)) (𝓝 1) (𝓝 (↑(2 : ℝ) : EReal)) := by
      apply EReal.tendsto_coe.mpr
      rw [show (2 : ℝ) = 1 + 1 by norm_num]
      exact tendsto_id.add tendsto_const_nhds
    simpa using splitSlopes (u := fun y => y + 1) (v := fun y => -(y - 1)⁻¹)
      he (ht.mono_left nhdsWithin_le_nhds) hr (ht.mono_left nhdsWithin_le_nhds) hl

abbrev RationalSquareDiniValuesAtZeroAndOne := exercise_7_8_1_d

end
end Bruckner.ElementaryRealAnalysis.Chapter07
