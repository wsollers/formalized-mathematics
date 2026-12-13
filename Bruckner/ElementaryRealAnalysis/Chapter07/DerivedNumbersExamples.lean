import Bruckner.ElementaryRealAnalysis.Chapter07.DerivedNumbers
import Bruckner.ElementaryRealAnalysis.Chapter05.LimitExtremesExamples
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Real.Sqrt

/-! Exercise 7.8.3(a),(c). An oscillating interpolation gives the specified
cosine example and, independently on each side, every closed interval of
extended slopes, including singletons at either infinity. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Topology Real

namespace DerivedNumbers

private noncomputable def wave (x : ℝ) := |Real.cos x⁻¹|

private theorem wave_hits (θ : ℝ) :
    ∃ᶠ x in 𝓝[>] (0 : ℝ), wave x = |Real.cos θ| := by
  have hn : Tendsto ((↑) : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => θ + n * (2 * π)) atTop atTop :=
    tendsto_atTop_add_const_left _ θ (hn.atTop_mul_const (mul_pos zero_lt_two Real.pi_pos))
  apply (tendsto_inv_atTop_nhdsGT_zero.comp ht).frequently
  exact Frequently.of_forall fun n => by
    simp only [Function.comp_apply, wave, inv_inv, Real.cos_add_nat_mul_two_pi]

private noncomputable def blend (f g : ℝ → ℝ) (x : ℝ) :=
  f x + (g x - f x) * wave x

private theorem continuous_blend {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf₀ : f 0 = 0) (hg₀ : g 0 = 0) : Continuous (blend f g) := by
  unfold blend
  apply hf.add
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    refine Chapter05.exercise_5_4_25 (f := fun t => g t - f t) (g := wave)
      (by simp [hf₀, hg₀]) (hg.sub hf).continuousAt ?_
    exact ⟨univ, univ_mem, 1, fun y _ => by simpa [wave] using Real.abs_cos_le_one y⁻¹⟩
  · have hinv : ContinuousAt (fun y : ℝ => y⁻¹) x := continuousAt_id.inv₀ hx
    exact (hg.sub hf).continuousAt.mul (Real.continuous_cos.continuousAt.comp' hinv).abs

private theorem blend_slope {f g : ℝ → ℝ} (hf₀ : f 0 = 0) (hg₀ : g 0 = 0) (y : ℝ) :
    slope (blend f g) 0 y = (1 - wave y) * slope f 0 y + wave y * slope g 0 y := by
  simp only [slope_def_field, blend, hf₀, hg₀, div_eq_mul_inv]
  ring

private theorem blend_right {f g : ℝ → ℝ} {a b : EReal} (hab : a ≤ b)
    (hf₀ : f 0 = 0) (hg₀ : g 0 = 0)
    (ha : Tendsto (fun y => (slope f 0 y : EReal)) (𝓝[>] 0) (𝓝 a))
    (hb : Tendsto (fun y => (slope g 0 y : EReal)) (𝓝[>] 0) (𝓝 b)) :
    LowerRightDini (blend f g) 0 = a ∧ UpperRightDini (blend f g) 0 = b := by
  let H := fun y => (slope (blend f g) 0 y : EReal)
  let F := fun y => (slope f 0 y : EReal)
  let G := fun y => (slope g 0 y : EReal)
  have h₀ : ∃ᶠ y in 𝓝[>] (0 : ℝ), wave y = 0 := by
    simpa only [Real.cos_pi_div_two, abs_zero] using wave_hits (π / 2)
  have h₁ : ∃ᶠ y in 𝓝[>] (0 : ℝ), wave y = 1 := by
    simpa only [Real.cos_zero, abs_one] using wave_hits 0
  have hA : MapClusterPt a (𝓝[>] 0) H :=
    Chapter05.LimitExtremes.cluster_of_frequent_equality ha (h₀.mono fun y hy => by
      simp only [H, blend_slope hf₀ hg₀, hy, sub_zero, sub_self, zero_mul, one_mul, zero_add, add_zero])
  have hB : MapClusterPt b (𝓝[>] 0) H :=
    Chapter05.LimitExtremes.cluster_of_frequent_equality hb (h₁.mono fun y hy => by
      simp only [H, blend_slope hf₀ hg₀, hy, sub_zero, sub_self, zero_mul, one_mul, zero_add, add_zero])
  have bounds (y : ℝ) : min (F y) (G y) ≤ H y ∧ H y ≤ max (F y) (G y) := by
    have hy : 0 ≤ wave y := abs_nonneg _
    have hz : 0 ≤ 1 - wave y := sub_nonneg.mpr (Real.abs_cos_le_one _)
    have hs : 1 - wave y + wave y = 1 := sub_add_cancel _ _
    dsimp only [H, F, G]
    rw [blend_slope hf₀ hg₀, ← EReal.coe_strictMono.monotone.map_min,
      ← EReal.coe_strictMono.monotone.map_max, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact ⟨Convex.min_le_combo _ _ hz hy hs, Convex.combo_le_max _ _ hz hy hs⟩
  have hmin : Tendsto (fun y => min (F y) (G y)) (𝓝[>] 0) (𝓝 a) := by
    simpa only [min_eq_left hab] using ha.min hb
  have hmax : Tendsto (fun y => max (F y) (G y)) (𝓝[>] 0) (𝓝 b) := by
    simpa only [max_eq_right hab] using ha.max hb
  refine ⟨le_antisymm hA.liminf_le (hmin.liminf_eq.ge.trans ?_),
    le_antisymm (le_trans ?_ hmax.limsup_eq.le) hB.le_limsup⟩
  · exact liminf_le_liminf (Eventually.of_forall fun y => (bounds y).1)
  · exact limsup_le_limsup (Eventually.of_forall fun y => (bounds y).2)

/-- Reflection with a simultaneous sign change preserves the secant slope. -/
private theorem join_sides {F f g : ℝ → ℝ}
    (h₀ : F 0 = 0) (hf₀ : f 0 = 0) (hg₀ : g 0 = 0)
    (hr : ∀ x > 0, F x = f x) (hl : ∀ x < 0, F x = -g (-x)) :
    LowerRightDini F 0 = LowerRightDini f 0 ∧ UpperRightDini F 0 = UpperRightDini f 0 ∧
    LowerLeftDini F 0 = LowerRightDini g 0 ∧ UpperLeftDini F 0 = UpperRightDini g 0 := by
  have hR : (fun y => (slope F 0 y : EReal)) =ᶠ[𝓝[>] 0] (fun y => (slope f 0 y : EReal)) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field, slope_def_field, hr y hy, h₀, hf₀]
  have hL : (fun y => (slope F 0 y : EReal)) =ᶠ[𝓝[<] 0]
      (fun y => (slope g 0 y : EReal)) ∘ (fun y : ℝ => -y) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [Function.comp_apply, slope_def_field, hl y hy, h₀, hg₀, sub_zero,
      div_neg, neg_div]
  have hm : map (fun y : ℝ => -y) (𝓝[<] 0) = 𝓝[>] 0 := by
    have hn : map (fun y : ℝ => -y) (𝓝[<] 0) = 𝓝[>] (-(0 : ℝ)) :=
      Filter.neg_nhdsLT
    rwa [neg_zero] at hn
  refine ⟨liminf_congr hR, limsup_congr hR, ?_, ?_⟩
  · rw [LowerLeftDini, LowerRightDini, liminf_congr hL, liminf_comp, hm]
  · rw [UpperLeftDini, UpperRightDini, limsup_congr hL, limsup_comp, hm]

theorem neg_right (f : ℝ → ℝ) :
    LowerRightDini (-f) 0 = -UpperRightDini f 0 ∧
    UpperRightDini (-f) 0 = -LowerRightDini f 0 := by
  have he : (fun y => (slope (-f) 0 y : EReal)) = -(fun y => (slope f 0 y : EReal)) := by
    funext y
    change (slope (fun t => -f t) 0 y : EReal) = -(slope f 0 y : EReal)
    rw [slope_neg, EReal.coe_neg]
  unfold LowerRightDini UpperRightDini
  rw [he, EReal.liminf_neg, EReal.limsup_neg]
  exact ⟨rfl, rfl⟩

private theorem line_right (c : ℝ) :
    Tendsto (fun y => (slope (fun t => t * c) 0 y : EReal)) (𝓝[>] 0) (𝓝 (c : EReal)) := by
  apply EReal.tendsto_coe.mpr
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [slope_def_field, zero_mul, sub_zero, sub_zero, mul_comm y, mul_div_cancel_right₀ _
    (mem_Ioi.mp hy).ne']

theorem sqrt_right :
    Tendsto (fun y => (slope Real.sqrt 0 y : EReal)) (𝓝[>] 0) (𝓝 ⊤) := by
  apply EReal.tendsto_coe_nhds_top_iff.mpr
  apply (Real.tendsto_sqrt_atTop.comp tendsto_inv_nhdsGT_zero).congr'
  exact Eventually.of_forall fun y => by
    simp only [Function.comp_apply, Real.sqrt_inv, slope_def_field, Real.sqrt_zero, sub_zero,
      Real.sqrt_div_self]

private theorem endpoint (d : EReal) :
    ∃ f : ℝ → ℝ, Continuous f ∧ f 0 = 0 ∧
      Tendsto (fun y => (slope f 0 y : EReal)) (𝓝[>] 0) (𝓝 d) := by
  cases d with
  | bot =>
    refine ⟨fun x => -Real.sqrt x, Real.continuous_sqrt.neg, by simp, ?_⟩
    apply EReal.tendsto_coe_nhds_bot_iff.mpr
    apply (tendsto_neg_atTop_atBot.comp (EReal.tendsto_coe_nhds_top_iff.mp sqrt_right)).congr'
    exact Eventually.of_forall fun y => (slope_neg Real.sqrt 0 y).symm
  | coe c => exact ⟨fun x => x * c, continuous_id.mul continuous_const, zero_mul c, line_right c⟩
  | top => exact ⟨Real.sqrt, Real.continuous_sqrt, Real.sqrt_zero, sqrt_right⟩

private theorem right_interval {a b : EReal} (hab : a ≤ b) :
    ∃ f : ℝ → ℝ, Continuous f ∧ f 0 = 0 ∧ LowerRightDini f 0 = a ∧ UpperRightDini f 0 = b := by
  obtain ⟨f, hf, hf₀, ha⟩ := endpoint a
  obtain ⟨g, hg, hg₀, hb⟩ := endpoint b
  exact ⟨blend f g, continuous_blend hf hg hf₀ hg₀, by simp [blend, hf₀, hg₀],
    blend_right hab hf₀ hg₀ ha hb⟩

end DerivedNumbers

open DerivedNumbers

theorem exercise_7_8_3_a :
    let F := fun x : ℝ => |x * Real.cos x⁻¹|
    F 0 = 0 ∧ {d | IsDerivedNumber F 0 d} = Icc (-1) 1 ∧
      LowerRightDini F 0 = 0 ∧ UpperRightDini F 0 = 1 ∧
      LowerLeftDini F 0 = -1 ∧ UpperLeftDini F 0 = 0 := by
  intro F
  let f := blend (fun _ => 0) id
  have hf : Continuous f := continuous_blend continuous_const continuous_id rfl rfl
  have hf₀ : f 0 = 0 := by simp [f, blend]
  have hF : Continuous F := by
    have h : F = fun x => |f x| := by
      funext x
      simp [F, f, blend, wave, abs_mul]
    rw [h]
    exact hf.abs
  have h₀ : F 0 = 0 := by simp [F]
  have hz : Tendsto (fun y => (slope (fun _ : ℝ => (0 : ℝ)) 0 y : EReal))
      (𝓝[>] 0) (𝓝 0) := by simpa only [mul_zero, EReal.coe_zero] using line_right 0
  have ho : Tendsto (fun y => (slope (id : ℝ → ℝ) 0 y : EReal))
      (𝓝[>] 0) (𝓝 1) := by change Tendsto (fun y => (slope (fun t : ℝ => t) 0 y : EReal)) _ _; simpa only [mul_one, EReal.coe_one] using line_right 1
  have hr : LowerRightDini f 0 = 0 ∧ UpperRightDini f 0 = 1 :=
    blend_right (f := fun _ => 0) (g := id) zero_le_one rfl rfl hz ho
  obtain ⟨h₁, h₂, h₃, h₄⟩ := join_sides (g := -f) h₀ hf₀ (by simp [hf₀])
    (fun y hy => by simp [F, f, blend, wave, abs_mul, abs_of_pos hy])
    (fun y hy => by simp [F, f, blend, wave, abs_mul, abs_of_neg hy, inv_neg, Real.cos_neg])
  rw [hr.1] at h₁
  rw [hr.2] at h₂
  rw [(neg_right f).1, hr.2] at h₃
  rw [(neg_right f).2, hr.1, neg_zero] at h₄
  refine ⟨h₀, ?_, h₁, h₂, h₃, h₄⟩
  rw [exercise_7_8_3_c hF, h₁, h₂, h₃, h₄, union_comm]
  exact Icc_union_Icc_eq_Icc (EReal.neg_le_zero.mpr zero_le_one) zero_le_one

abbrev AbsoluteReciprocalCosineDerivedNumbers := exercise_7_8_3_a

/-- A family of examples for every pair of intervals. Take equal intervals
for just one, repeated endpoints for points, and `⊥` or `⊤` for unbounded ends. -/
theorem exercise_7_8_3_c_examples {a b c d : EReal} (hab : a ≤ b) (hcd : c ≤ d) :
    ∃ F : ℝ → ℝ, Continuous F ∧ F 0 = 0 ∧
      {e | IsDerivedNumber F 0 e} = Icc a b ∪ Icc c d := by
  obtain ⟨f, hf, hf₀, ha, hb⟩ := right_interval hab
  obtain ⟨g, hg, hg₀, hc, hd⟩ := right_interval hcd
  let F := fun x : ℝ => f (max x 0) - g (max (-x) 0)
  have hF : Continuous F := (hf.comp (continuous_id.max continuous_const)).sub
    (hg.comp (continuous_id.neg.max continuous_const))
  have h₀ : F 0 = 0 := by simp [F, hf₀, hg₀]
  obtain ⟨h₁, h₂, h₃, h₄⟩ := join_sides h₀ hf₀ hg₀
    (fun y hy => by simp [F, max_eq_left hy.le, max_eq_right (neg_nonpos.mpr hy.le), hg₀])
    (fun y hy => by simp [F, max_eq_right hy.le, max_eq_left (neg_nonneg.mpr hy.le), hf₀])
  refine ⟨F, hF, h₀, ?_⟩
  rw [exercise_7_8_3_c hF, h₁, h₂, h₃, h₄, ha, hb, hc, hd]

abbrev EveryPairOfClosedExtendedIntervalsOccurs := @exercise_7_8_3_c_examples

theorem exercise_7_8_3_c_specializations :
    (∃ f : ℝ → ℝ, Continuous f ∧ {e | IsDerivedNumber f 0 e} = univ) ∧
    (∃ g : ℝ → ℝ, Continuous g ∧ {e | IsDerivedNumber g 0 e} = {-1, 1}) ∧
    (∃ h : ℝ → ℝ, Continuous h ∧ {e | IsDerivedNumber h 0 e} = Iic (-1) ∪ Ici 1) := by
  have hall : (⊥ : EReal) ≤ ⊤ := bot_le
  obtain ⟨f, hf, _, h₁⟩ := exercise_7_8_3_c_examples hall hall
  obtain ⟨g, hg, _, h₂⟩ := exercise_7_8_3_c_examples (le_refl (-1)) (le_refl 1)
  obtain ⟨h, hh, _, h₃⟩ := exercise_7_8_3_c_examples
    (show (⊥ : EReal) ≤ -1 from bot_le) (show (1 : EReal) ≤ ⊤ from le_top)
  refine ⟨⟨f, hf, ?_⟩, ⟨g, hg, ?_⟩, ⟨h, hh, ?_⟩⟩
  · simpa only [Icc_bot_top, union_self] using h₁
  · simpa only [Icc_self, singleton_union] using h₂
  · simpa only [Icc_bot, Icc_top] using h₃

abbrev DerivedNumbersCanFillTheLineTwoPointsOrTwoRays := exercise_7_8_3_c_specializations

end Bruckner.ElementaryRealAnalysis.Chapter07
