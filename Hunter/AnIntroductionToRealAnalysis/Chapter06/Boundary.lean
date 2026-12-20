import Hunter.AnIntroductionToRealAnalysis.Chapter06.Radius

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter06

open Filter Topology Set Chapter01 Chapter05
open scoped ENNReal NNReal

theorem example_6_6 :
    radius (fun _ => 1) = 1 ∧
    ConvergenceInterval (fun _ => 1) 0 = Ioo (-1) 1 ∧
    pointSum geometric resolvent (Ioo (-1) 1) ∧
    (∀ x : ℝ, 1 ≤ |x| → ¬ Converges (fun n => x ^ n)) ∧
    (¬ ∃ f, uniformSum geometric f (Ioo (-1) 1)) ∧
    ∀ ρ ∈ Ico (0 : ℝ) 1, uniformSum geometric resolvent (Icc (-ρ) ρ) := by
  refine ⟨theorem_6_4 (by simp) (by unfold inverseRatio; simp), ?_, example_5_20⟩
  ext t
  change Converges (atPoint _ 0 t) ↔ _
  unfold atPoint
  simp only [p077_l07, one_mul]
  exact (p069_l62 t).trans abs_lt

abbrev UnitGeometricSeries := example_6_6

def harmonicCoeff (n : ℕ) := 1 / (n : ℝ)
def logCoeff (n : ℕ) := (-1 : ℝ) ^ (n + 1) / n

theorem p081_l12 {a : ℕ → ℝ} (h : ∀ n, |a n| = harmonicCoeff n) {n : ℕ} (hn : 0 < n) :
    |a n / a (n + 1)| = 1 + 1 / (n : ℝ) := by
  rw [abs_div, h, h]
  unfold harmonicCoeff
  push_cast
  field_simp
  <;> ring

abbrev ReciprocalCoefficientQuotient := @p081_l12

lemma harmonic_radius {a : ℕ → ℝ} (h : ∀ n, |a n| = harmonicCoeff n) : radius a = 1 := by
  apply theorem_6_4
  · filter_upwards [eventually_gt_atTop 0] with n hn
    apply abs_pos.mp
    rw [h, harmonicCoeff]
    positivity
  · have ht : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
    have ht' := ENNReal.tendsto_ofReal ht
    rw [ENNReal.ofReal_one] at ht'
    apply ht'.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [inverseRatio, p081_l12 h hn]

lemma harm_abs (n : ℕ) : |harmonicCoeff n| = harmonicCoeff n :=
  abs_of_nonneg (by unfold harmonicCoeff; positivity)

lemma log_abs (n : ℕ) : |logCoeff n| = harmonicCoeff n := by
  simp [logCoeff, harmonicCoeff, abs_div, abs_pow]

theorem p081_l23 : ¬ Converges (atPoint harmonicCoeff 0 1) := by
  have h : atPoint harmonicCoeff 0 1 = harmonicCoeff := by
    funext n; simp [atPoint, p077_l07]
  rw [h, converges_zero_head (by simp [harmonicCoeff])]
  have hdiv := p094_l25.2
  unfold reciprocal at hdiv
  simpa [harmonicCoeff, counting] using hdiv

abbrev HarmonicRightEnd := p081_l23

theorem p081_l32 : Ordered (atPoint harmonicCoeff 0 (-1)) (-Real.log 2) ∧
    ¬ Absolute (atPoint harmonicCoeff 0 (-1)) := by
  constructor
  · rw [ordered_zero_head (by simp [atPoint, p077_l07, harmonicCoeff])]
    have he (i : ℕ) : atPoint harmonicCoeff 0 (-1) (i + 1) = -alternating i := by
      simp only [atPoint, p077_l07, harmonicCoeff, alternating, reciprocal, counting,
        Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    simp only [he, Ordered, definition_6_28, scalarPrefixes, Finset.sum_neg_distrib]
    unfold scalarPrefixes
    simpa only [Finset.sum_neg_distrib] using! p073_l55.neg
  · unfold Absolute p093_l24
    have h := p081_l23
    unfold atPoint at h
    simpa [atPoint, p077_l07, abs_mul, abs_pow, harm_abs] using h

abbrev HarmonicLeftConditional := p081_l32

lemma unit_bound {a : ℕ → ℝ} {x c : ℝ} (hr : radius a = 1)
    (h : Converges (atPoint a c x)) : |x - c| ≤ 1 := by
  have ht := (p078_l56 h).2.2
  rw [hr, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff zero_le_one] at ht
  exact ht

lemma unit_inside {a : ℕ → ℝ} {x c : ℝ} (hr : radius a = 1) (h : |x - c| < 1) :
    Converges (atPoint a c x) := by
  apply (theorem_6_2 a c).1.1
  rw [hr, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
  exact h

theorem p081_l43 : ¬ ∃ f, uniformSum (Terms harmonicCoeff 0) f (Ioo (-1) 1) := by
  intro h
  apply p081_l23
  apply (theorem_6_29 _).mpr
  intro ε he
  obtain ⟨N, hp, hN⟩ := (theorem_5_21 _ _).mp h (ε / 2) (half_pos he)
  refine ⟨N, hp, fun m n hm hn => ?_⟩
  have ht : Continuous (fun x => |∑ k ∈ Finset.Ico m n, Terms harmonicCoeff 0 k x|) := by
    unfold Terms definition_6_1
    fun_prop
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply le_of_tendsto (ht.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (-1 : ℝ) < 1 by norm_num))] with x hx hx'
  exact (hN m n hm hn x ⟨hx', hx⟩).le

abbrev NoUniformHarmonicLimit := p081_l43

theorem example_6_7 :
    radius harmonicCoeff = 1 ∧ ConvergenceInterval harmonicCoeff 0 = Ico (-1) 1 ∧
    (∀ r : ℝ≥0, r < 1 →
      uniformSum (Terms harmonicCoeff 0) (value harmonicCoeff 0) (Icc (-(r : ℝ)) r)) ∧
    ¬ ∃ f, uniformSum (Terms harmonicCoeff 0) f (Ioo (-1) 1) := by
  have hr := harmonic_radius harm_abs
  refine ⟨hr, ?_, ?_, p081_l43⟩
  · ext x
    change Converges (atPoint harmonicCoeff 0 x) ↔ _
    constructor
    · intro hx
      have he := unit_bound hr hx
      rw [sub_zero, abs_le] at he
      exact ⟨he.1, he.2.lt_of_ne (fun e => p081_l23 (e ▸ hx))⟩
    · rintro ⟨h, g⟩
      rcases h.eq_or_lt with rfl | h
      · exact ⟨_, p081_l32.1⟩
      · exact unit_inside hr (by rw [sub_zero]; exact abs_lt.mpr ⟨h, g⟩)
  · intro r h
    have he : {t : ℝ | |t - 0| ≤ (r : ℝ)} = Icc (-(r : ℝ)) r := by
      ext; simp [abs_le]
    rw [← he]
    exact (p079_l17 harmonicCoeff 0 (r := r) (by rw [hr]; exact_mod_cast h)).1

abbrev HarmonicPowerDomain := example_6_7

theorem p082_l41_counterexample :
    |logCoeff 1 / logCoeff 2| ≠ (1 : ℝ) / (1 + 1) := by norm_num [logCoeff]

abbrev LogRatioAtOne := p082_l41_counterexample

theorem p082_l41_corrected {n : ℕ} (h : 0 < n) :
    |logCoeff n / logCoeff (n + 1)| = ((n : ℝ) + 1) / n := by
  rw [p081_l12 log_abs h]
  field_simp
  <;> ring

abbrev LogRatioCorrected := @p082_l41_corrected

-- The display compares limits. The two ratios are reciprocals, not equal terms.
theorem p082_l41 :
    radius logCoeff = 1 ∧
    Tendsto (fun n : ℕ => |logCoeff n / logCoeff (n + 1)|) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (n : ℝ) / (n + 1)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => 1 / (1 + 1 / (n : ℝ))) atTop (𝓝 1) := by
  have ratioLimit : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  have reciprocalLimit : Tendsto (fun n : ℕ => 1 / (1 + 1 / (n : ℝ))) atTop (𝓝 1) := by
    simpa only [one_div, inv_one] using ratioLimit.inv₀ one_ne_zero
  refine ⟨harmonic_radius log_abs, ?_, ?_, reciprocalLimit⟩
  · apply ratioLimit.congr'
    filter_upwards [eventually_gt_atTop 0] with n positive
    exact (p081_l12 log_abs positive).symm
  · apply reciprocalLimit.congr'
    filter_upwards [eventually_gt_atTop 0] with n positive
    rw [← p081_l12 log_abs positive, p082_l41_corrected positive, one_div, inv_div]

abbrev ShiftedLogRatioLimits := p082_l41

theorem p082_l68_counterexample : atPoint logCoeff 1 0 1 ≠ harmonicCoeff 1 := by
  norm_num [atPoint, Terms, definition_6_1, logCoeff, harmonicCoeff]

abbrev LogSignAtFirstTerm := p082_l68_counterexample

theorem p082_l68_corrected : (∀ n, atPoint logCoeff 1 0 n = -harmonicCoeff n) ∧
    ¬ Converges (atPoint logCoeff 1 0) := by
  have he (n : ℕ) : atPoint logCoeff 1 0 n = -harmonicCoeff n := by
    simp only [atPoint, Terms, definition_6_1, logCoeff, harmonicCoeff, zero_sub, pow_succ]
    have hp : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    rw [div_mul_eq_mul_div, mul_right_comm, hp]
    ring
  refine ⟨he, ?_⟩
  rintro ⟨s, hs⟩
  apply p081_l23
  refine ⟨-s, ?_⟩
  change Tendsto (scalarPrefixes (atPoint logCoeff 1 0)) atTop (𝓝 s) at hs
  unfold scalarPrefixes at hs
  simp only [he, Finset.sum_neg_distrib] at hs
  change Tendsto (scalarPrefixes (atPoint harmonicCoeff 0 1)) atTop (𝓝 (-s))
  unfold scalarPrefixes
  simpa [atPoint, p077_l07] using hs.neg

abbrev NegativeHarmonicLeftEnd := p082_l68_corrected

theorem p082_l62 : Ordered (atPoint logCoeff 1 2) (Real.log 2) := by
  rw [ordered_zero_head (by simp [atPoint, Terms, definition_6_1, logCoeff])]
  have e (n : ℕ) : atPoint logCoeff 1 2 (n + 1) = alternating n := by
    rw [p073_l50]
    norm_num [atPoint, Terms, definition_6_1, logCoeff, counting]
  simp only [e]
  exact p073_l55

abbrev AlternatingRightEnd := p082_l62

theorem example_6_12 : radius logCoeff = 1 ∧ ConvergenceInterval logCoeff 1 = Ioc 0 2 := by
  have unitRadius := p082_l41.1
  refine ⟨unitRadius, ?_⟩
  ext x
  change Converges (atPoint logCoeff 1 x) ↔ _
  constructor
  · intro hx
    obtain ⟨h, g⟩ := abs_le.mp (unit_bound unitRadius hx)
    exact ⟨lt_of_le_of_ne (by linarith) fun e => p082_l68_corrected.2 (e.symm ▸ hx),
      by linarith⟩
  · rintro ⟨h, g⟩
    rcases g.eq_or_lt with rfl | g
    · exact ⟨_, p082_l62⟩
    · exact unit_inside unitRadius (abs_lt.mpr ⟨by linarith, by linarith⟩)

abbrev ShiftedLogDomain := example_6_12

end Hunter.AnIntroductionToRealAnalysis.Chapter06
