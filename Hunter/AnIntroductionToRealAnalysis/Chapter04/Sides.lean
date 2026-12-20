import Hunter.AnIntroductionToRealAnalysis.Chapter04.Derivative

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter04

open Filter Topology Set Chapter02

variable {a b c d : ℝ} {f : ℝ → ℝ}

lemma right_iff : HasDerivWithinAt f d (Ioi c) c ↔
    Tendsto (quotient f c) (𝓝[>] 0) (𝓝 d) := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  have h : 𝓝[>] c = map (c + ·) (𝓝[>] (0 : ℝ)) := by simp
  rw [h, tendsto_map'_iff]
  unfold quotient
  simp [Function.comp_def, slope_def_field]

lemma left_iff : HasDerivWithinAt f d (Iio c) c ↔
    Tendsto (quotient f c) (𝓝[<] 0) (𝓝 d) := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  have h : 𝓝[<] c = map (c + ·) (𝓝[<] (0 : ℝ)) := by simp
  rw [h, tendsto_map'_iff]
  unfold quotient
  simp [Function.comp_def, slope_def_field]

theorem definition_4_13 (a b c d : ℝ) (f : ℝ → ℝ) :
    (c ∈ Ico a b → (HasDerivWithinAt f d (Ioi c) c ↔
      Tendsto (quotient f c) (𝓝[>] 0) (𝓝 d))) ∧
    (c ∈ Ioc a b → (HasDerivWithinAt f d (Iio c) c ↔
      Tendsto (quotient f c) (𝓝[<] 0) (𝓝 d))) ∧
    (Tendsto (quotient f c) (𝓝[<] 0) (𝓝 d) ↔
      Tendsto (fun t => (f c - f (c - t)) / t) (𝓝[>] 0) (𝓝 d)) := by
  refine ⟨fun _ => right_iff, fun _ => left_iff, ?_⟩
  constructor
  · intro h
    have hn : Tendsto Neg.neg (𝓝[>] (0 : ℝ)) (𝓝[<] 0) := by
      simpa using (tendsto_neg_nhdsGT (a := (0 : ℝ)))
    apply (h.comp hn).congr'
    exact Eventually.of_forall fun t => by
      change (f (c + -t) - f c) / -t = _
      rw [← sub_eq_add_neg, div_neg, ← neg_div, neg_sub]
  · intro h
    have hn : Tendsto Neg.neg (𝓝[<] (0 : ℝ)) (𝓝[>] 0) := by
      simpa using (tendsto_neg_nhdsLT (a := (0 : ℝ)))
    apply (h.comp hn).congr'
    exact Eventually.of_forall fun t => by
      change (f c - f (c - -t)) / -t = quotient f c t
      rw [sub_neg_eq_add, div_neg, ← neg_div, neg_sub, quotient]

abbrev OneSidedIncrementTests := definition_4_13

theorem p048_l79 (f : ℝ → ℝ) (_hc : c ∈ Ioo a b) :
    DifferentiableAt ℝ f c ↔ ∃ d, HasDerivWithinAt f d (Iio c) c ∧
      HasDerivWithinAt f d (Ioi c) c := by
  simp only [left_iff, right_iff, ← tendsto_sup, nhdsLT_sup_nhdsGT, ← definition_4_1]
  exact ⟨fun h => ⟨_, h.hasDerivAt⟩, fun ⟨_, h⟩ => h.differentiableAt⟩

abbrev EqualSideSlopesCriterion := @p048_l79

theorem p049_l03 (hf : EqOn f (fun x => x ^ 2) (Icc 0 1)) :
    HasDerivWithinAt f 0 (Ioi 0) 0 ∧ HasDerivWithinAt f 2 (Iio 1) 1 := by
  have h0 := (example_4_2 0).hasDerivWithinAt (s := Icc 0 1)
  have h1 := (example_4_2 1).hasDerivWithinAt (s := Icc 0 1)
  simp only [mul_zero, mul_one] at h0 h1
  exact ⟨(h0.congr_of_mem (fun _ hx => hf hx) (left_mem_Icc.mpr zero_le_one)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT zero_lt_one),
    (h1.congr_of_mem (fun _ hx => hf hx) (right_mem_Icc.mpr zero_le_one)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLT zero_lt_one)⟩

abbrev InwardSlopesIndependentOfExtension := @p049_l03

def extended (x : ℝ) := if x < 0 then 1 / x else if 1 < x then 0 else x ^ 2

lemma extended_eq : EqOn extended (fun x => x ^ 2) (Icc 0 1) :=
  fun _ hx => by simp [extended, not_lt.mpr hx.1, not_lt.mpr hx.2]

theorem example_4_14_counterexample :
    extended 1 = 1 ∧ Tendsto (quotient extended 1) (𝓝[>] 0) atBot ∧
    ¬ HasDerivWithinAt extended 0 (Ioi 1) 1 := by
  have he : extended 1 = 1 := by norm_num [extended]
  have ht : Tendsto (quotient extended 1) (𝓝[>] 0) atBot := by
    apply (tendsto_neg_atTop_atBot.comp example_2_15.1).congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hp : 0 < h := hh
    rw [quotient, he]
    simp [extended, show ¬ 1 + h < 0 by linarith, hp, neg_div]
  exact ⟨he, ht, fun h => not_tendsto_nhds_of_tendsto_atBot ht _ (right_iff.mp h)⟩

abbrev ExtensionRightSlopeEscapes := example_4_14_counterexample

theorem example_4_14_corrected :
    HasDerivWithinAt extended 0 (Ioi 0) 0 ∧ HasDerivWithinAt extended 2 (Iio 1) 1 ∧
    (∀ d, ¬ HasDerivWithinAt extended d (Iio 0) 0) ∧
    (∀ d, ¬ HasDerivWithinAt extended d (Ioi 1) 1) ∧
    ¬ DifferentiableAt ℝ extended 0 ∧ ¬ DifferentiableAt ℝ extended 1 := by
  have h0 (d : ℝ) : ¬ HasDerivWithinAt extended d (Iio 0) 0 := by
    intro hd
    apply not_tendsto_nhds_of_tendsto_atBot example_2_15.2 (extended 0)
    exact hd.continuousWithinAt.tendsto.congr' (eventually_nhdsWithin_of_forall
      fun x hx => if_pos (show x < 0 from hx))
  have h1 (d : ℝ) : ¬ HasDerivWithinAt extended d (Ioi 1) 1 :=
    fun hd => not_tendsto_nhds_of_tendsto_atBot example_4_14_counterexample.2.1 d
      (right_iff.mp hd)
  exact ⟨(p049_l03 extended_eq).1, (p049_l03 extended_eq).2, h0, h1,
    fun h => h0 _ h.hasDerivAt.hasDerivWithinAt, fun h => h1 _ h.hasDerivAt.hasDerivWithinAt⟩

abbrev ExtensionInwardOnly := example_4_14_corrected

theorem example_4_15 :
    HasDerivWithinAt (abs : ℝ → ℝ) 1 (Ioi 0) 0 ∧
    HasDerivWithinAt (abs : ℝ → ℝ) (-1) (Iio 0) 0 ∧
    ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
  rw [right_iff, left_iff, example_4_6.2.2]
  exact ⟨Chapter03.example_3_9.2.2.2, Chapter03.example_3_9.2.2.1, example_4_6.2.1⟩

abbrev AbsoluteValueOneSidedSlopes := example_4_15

end Hunter.AnIntroductionToRealAnalysis.Chapter04
