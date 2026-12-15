import Tao.Analysis1.AppendixA.Nested
import Tao.Analysis1.Chapter10.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! §A.6. Derive a condition on a radius before choosing it, or fix it first. -/

namespace Tao.Analysis1.AppendixA

open Chapter09 Chapter10 Set

theorem proposition_A_6_1 (ε : ℝ) (h : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ 2 * δ < ε :=
  ⟨ε / 3, by linarith, by linarith⟩

abbrev ChooseOneThird := proposition_A_6_1

theorem p345_l03 : ¬∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → 2 * δ < ε := by
  rintro ⟨δ, hd, h⟩
  exact lt_irrefl _ (h (2 * δ) (by linarith))

abbrev NoUniformThird := p345_l03

theorem p345_l11 {α : Type*} (P : ℝ → α → Prop) (good : ℝ → Prop)
    (sufficesForAll : ∀ ε, 0 < ε → good ε → ∀ x, P ε x)
    (choice : ∃ ε, 0 < ε ∧ good ε) : ∃ ε, 0 < ε ∧ ∀ x, P ε x := by
  obtain ⟨ε, pos, ok⟩ := choice
  exact ⟨ε, pos, sufficesForAll ε pos ok⟩

abbrev DeferAnIndependentChoice := @p345_l11

theorem p345_l21 (x : ℝ) (hx : 0 < x) :
    ∃ y ∈ Icc 0 x, Real.sin x / x = (Real.sin x - Real.sin 0) / (x - 0) ∧
      (Real.sin x - Real.sin 0) / (x - 0) = Real.cos y := by
  have slopes (y : ℝ) (hy : y ∈ Ioo 0 x) : HasSlope (Ioo 0 x) Real.sin y (Real.cos y) :=
    definition_10_1_1_iff.mpr ⟨hy, openCluster hy, (Real.hasDerivAt_sin y).hasDerivWithinAt⟩
  have d : DomainDifferentiable (Ioo 0 x) Real.sin := fun y hy _ => ⟨_, slopes y hy⟩
  obtain ⟨y, hy, chord⟩ := corollary_10_2_9 hx Real.continuous_sin.continuousOn d
  exact ⟨y, Ioo_subset_Icc_self hy, by simp, corollary_9_3_13 chord.2 (slopes y hy).2⟩

abbrev SineChordIsCosine := p345_l21

theorem p345_l29 (x y : ℝ) (hx : 0 < x) (e : Real.sin x / x = Real.cos y)
    (h : 1 / 2 < Real.cos y) : x / 2 < Real.sin x := by
  rw [← e, lt_div_iff₀ hx] at h
  linarith

abbrev ClearPositiveSineDenominator := p345_l29

theorem p345_l31 :
    Real.cos 0 = 1 ∧ Real.cos (Real.pi / 3) = 1 / 2 ∧
    StrictAntiOn Real.cos (Icc 0 (Real.pi / 3)) ∧
    ∀ y : ℝ, 0 ≤ y → y < Real.pi / 3 → 1 / 2 < Real.cos y := by
  have sub : Icc 0 (Real.pi / 3) ⊆ Icc 0 Real.pi :=
    Icc_subset_Icc le_rfl (by linarith [Real.pi_pos])
  have dec : StrictAntiOn Real.cos (Icc 0 (Real.pi / 3)) :=
    fun _ hx _ hy h => Real.strictAntiOn_cos (sub hx) (sub hy) h
  refine ⟨Real.cos_zero, Real.cos_pi_div_three, dec, fun y hy lt => ?_⟩
  rw [← Real.cos_pi_div_three]
  exact dec ⟨hy, lt.le⟩ ⟨hy.trans lt.le, le_rfl⟩ lt

abbrev CosineWindow := p345_l31

theorem proposition_A_6_2 : ∃ ε : ℝ, 0 < ε ∧
    ∀ x : ℝ, 0 < x → x < ε → x / 2 < Real.sin x := by
  apply p345_l11 (fun ε x => 0 < x → x < ε → x / 2 < Real.sin x)
    (fun ε => ∀ y : ℝ, 0 ≤ y → y < ε → 1 / 2 < Real.cos y)
  · intro ε _ good x hx small
    obtain ⟨y, hy, e, f⟩ := p345_l21 x hx
    apply p345_l29 x y hx (e.trans f)
    exact good y hy.1 (hy.2.trans_lt small)
  · exact ⟨Real.pi / 3, by linarith [Real.pi_pos], p345_l31.2.2.2⟩

abbrev SineEstimateByDeferredRadius := proposition_A_6_2

theorem p345_l39 : 0 < Real.pi / 3 ∧
    ∀ x : ℝ, 0 < x → x < Real.pi / 3 → x / 2 < Real.sin x := by
  refine ⟨by linarith [Real.pi_pos], fun x hx small => ?_⟩
  obtain ⟨y, hy, e, f⟩ := p345_l21 x hx
  have bound := p345_l31.2.2.2 y hy.1 (hy.2.trans_lt small)
  exact p345_l29 x y hx (e.trans f) bound

abbrev SineEstimateByFixedRadius := p345_l39

theorem p346_l08 :
    (∀ x y : ℝ, 0 < x → 0 ≤ y → y ≤ x → ∃ ε : ℝ, 0 < ε ∧ (x < ε → False)) ∧
    ¬∃ ε : ℝ, 0 < ε ∧ ∀ x y : ℝ, 0 < x → 0 ≤ y → y ≤ x → x < ε → False := by
  refine ⟨fun x _ hx _ _ => ⟨x, hx, lt_irrefl x⟩, ?_⟩
  rintro ⟨ε, pos, h⟩
  exact h (ε / 2) 0 (by linarith) le_rfl (by linarith) (by linarith)

abbrev AdaptiveRadiusCanMakeTestVacuous := p346_l08

end Tao.Analysis1.AppendixA
