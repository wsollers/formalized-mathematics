import Bruckner.ElementaryRealAnalysis.Chapter09.UniformTestsAbel
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformTestsSine
import Mathlib.Order.Interval.Finset.Nat

/-! Example 9.21. Uniform estimates inside a period and the obstruction at zero.
The inclusive book block `[m + 1, 2(m + 1)]` is indexed by `[m, 2m + 1]`. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Real Set Chapter03.Advanced

noncomputable abbrev example_9_21_terms (k : ℕ) (θ : ℝ) : ℝ := sin (index k * θ) / index k

noncomputable abbrev HarmonicSineTerm := example_9_21_terms

private theorem harmonicSineContinuous (k : ℕ) : Continuous (HarmonicSineTerm k) := by
  have h : Continuous (fun θ : ℝ => index k * θ) := continuous_const.mul continuous_id
  exact (continuous_sin.comp h).div_const (index k)

private theorem harmonicSineAtOne : HarmonicSineTerm = SinePowerTerm 1 := by
  funext k θ
  rw [HarmonicSineTerm, example_9_21_terms, SinePowerTerm, example_9_18_terms, rpow_one]

theorem p580_l42 : ∃ f, PointwiseSeriesOn HarmonicSineTerm f univ :=
  ⟨fun θ => (Chapter03.exercise_3_12_6_b θ).choose,
    fun θ _ => (Chapter03.exercise_3_12_6_b θ).choose_spec⟩

abbrev HarmonicSineSeriesPointwiseOnTheLine := p580_l42

/-- The panel index runs clockwise from the upper left. -/
theorem figure_9_7 (i : Fin 4) :
    let n := 1 + 3 * i.val
    let s := FunctionPartialSum HarmonicSineTerm n
    ContinuousOn s (Icc 0 (2 * π)) ∧ s 0 = 0 ∧ s π = 0 ∧ s (2 * π) = 0 ∧
      ∀ θ ∈ Icc 0 (2 * π),
        s θ = (∑ k ∈ Finset.Icc 1 n, sin ((k : ℝ) * θ) / k) ∧ s (2 * π - θ) = -s θ := by
  intro n s
  have cast (k : ℕ) : index k = ((k + 1 : ℕ) : ℝ) := by simp [index]
  have reflect (θ : ℝ) : s (2 * π - θ) = -s θ := by
    unfold s FunctionPartialSum p562_l05
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [HarmonicSineTerm, example_9_21_terms, cast, mul_sub, sin_nat_mul_two_pi_sub,
      neg_div]
  have hz : s 0 = 0 := by
    simp [s, FunctionPartialSum, p562_l05, HarmonicSineTerm, example_9_21_terms]
  have hc : Continuous s :=
    continuous_finsetSum (f := HarmonicSineTerm) (Finset.range n) fun k _ => harmonicSineContinuous k
  refine ⟨hc.continuousOn, hz, ?_, by simpa [hz] using reflect 0,
    fun θ _ => ⟨?_, reflect θ⟩⟩
  · unfold s FunctionPartialSum p562_l05
    exact Finset.sum_eq_zero fun k _ => by
      rw [HarmonicSineTerm, example_9_21_terms, cast, sin_nat_mul_pi, zero_div]
  · rw [Chapter03.p127_l20]
    simp only [s, FunctionPartialSum, p562_l05, HarmonicSineTerm, example_9_21_terms, cast]

abbrev FourHarmonicSineGraphsAndTheirReflection := figure_9_7

theorem p581_l07 {η : ℝ} (hη : 0 < η) (hη' : η < π / 2) (n : ℕ)
    {θ : ℝ} (hθ : θ ∈ Icc η (2 * π - η)) :
    (∑ k ∈ Finset.range n, sin (index k * θ)) =
      (cos (θ / 2) - cos ((2 * (n : ℝ) + 1) * θ / 2)) / (2 * sin (θ / 2)) ∧
    |∑ k ∈ Finset.range n, sin (index k * θ)| ≤ 1 / sin (η / 2) := by
  have hs : 0 < sin (η / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hl : sin (η / 2) ≤ sin (θ / 2) := by
    rcases le_total (θ / 2) (π / 2) with h | h
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) h (by linarith [hθ.1])
    · rw [← sin_pi_sub (θ / 2)]
      apply sin_le_sin_of_le_of_le_pi_div_two <;> linarith [hθ.2]
  have ht := hs.trans_le hl
  have he := Chapter03.exercise_3_2_11 θ n ht.ne'
  refine ⟨he, ?_⟩
  change |∑ k ∈ Finset.range n, sin (((k : ℝ) + 1) * θ)| ≤ _
  rw [he, abs_div, abs_of_pos (by positivity : 0 < 2 * sin (θ / 2))]
  calc
    _ ≤ 2 / (2 * sin (θ / 2)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (abs_sub _ _).trans ((add_le_add (abs_cos_le_one _) (abs_cos_le_one _)).trans
        (by norm_num))
    _ = 1 / sin (θ / 2) := by
      simpa only [mul_one] using mul_div_mul_left (1 : ℝ) (sin (θ / 2)) (two_ne_zero : (2 : ℝ) ≠ 0)
    _ ≤ _ := one_div_le_one_div_of_le hs hl

abbrev SinePrefixesBoundedAwayFromPeriodEndpoints := @p581_l07

theorem p581_l29 {η : ℝ} (hη : 0 < η) (hη' : η < π / 2) :
    ∃ f, UniformSeriesOn HarmonicSineTerm f (Icc η (2 * π - η)) := by
  have ha (n : ℕ) (θ : ℝ) (hθ : θ ∈ Icc η (2 * π - η)) :
      |FunctionPartialSum (fun k t => sin (index k * t)) n θ| ≤ 1 / sin (η / 2) :=
    (p581_l07 hη hη' n hθ).2
  have hb : Antitone (fun k => 1 / index k) := by
    intro i j hij
    exact one_div_le_one_div_of_le (index_pos i) (add_le_add (Nat.cast_le.mpr hij) le_rfl)
  have he : HarmonicSineTerm = fun k θ => (1 / index k) * sin (index k * θ) := by
    funext k θ
    rw [mul_comm (1 / index k), mul_one_div]
  rw [he]
  exact corollary_9_20 ha (Or.inr hb) tendsto_one_div_add_atTop_nhds_zero_nat

abbrev UniformHarmonicSineSeriesInsidePeriod := @p581_l29

private theorem halfSinePositive : 0 < sin (1 / 2) :=
  sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [two_le_pi])

theorem p582_l24 {p : ℝ} (hp : p ≤ 1) (m : ℕ) :
    let θ := 1 / (2 * index m)
    θ ∈ Icc 0 π ∧
    sin (1 / 2) / 2 < (∑ _k ∈ Finset.Icc m (2 * m + 1), sin (1 / 2) / (2 * index m)) ∧
    (∑ _k ∈ Finset.Icc m (2 * m + 1), sin (1 / 2) / (2 * index m)) ≤
      ∑ k ∈ Finset.Icc m (2 * m + 1), SinePowerTerm p k θ := by
  intro θ
  have hm : 1 ≤ index m := by simp [index]
  have ht : 0 < 2 * index m := by linarith
  refine ⟨⟨(one_div_pos.mpr ht).le, ?_⟩, ?_, Finset.sum_le_sum fun k hk => ?_⟩
  · exact (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
      (by linarith : 2 ≤ 2 * index m)).trans
      (by linarith [two_le_pi])
  · rw [Finset.sum_const, Nat.card_Icc, show 2 * m + 1 + 1 - m = m + 2 by omega,
      nsmul_eq_mul, ← mul_div_assoc, div_lt_div_iff₀ (by norm_num) ht]
    push_cast
    unfold index
    nlinarith [halfSinePositive]
  · obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
    have hlo : index m ≤ index k := add_le_add (Nat.cast_le.mpr hk₁) le_rfl
    have hhi : index k ≤ 2 * index m := by
      have hk' : (k : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hk₂
      push_cast at hk'
      unfold index
      linarith
    have hs : sin (1 / 2) ≤ sin (index k * θ) := by
      unfold θ
      rw [mul_one_div]
      apply sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
      · exact (div_le_one_of_le₀ hhi ht.le).trans one_le_pi_div_two
      · rw [le_div_iff₀ ht]
        linarith
    have hpow : index k ^ p ≤ 2 * index m := (rpow_le_self_of_one_le (hm.trans hlo) hp).trans hhi
    have hkpos := rpow_pos_of_pos (index_pos k) p
    exact (div_le_div_of_nonneg_left halfSinePositive.le hkpos hpow).trans
      (div_le_div_of_nonneg_right hs hkpos.le)

abbrev DyadicSineBlockAtReciprocalScale := @p582_l24

theorem p582_l25 (m : ℕ) :
    let F := fun θ => |∑ k ∈ Finset.Icc m (2 * m + 1), HarmonicSineTerm k θ|
    BddAbove (F '' Icc 0 π) ∧ sin (1 / 2) / 2 < sSup (F '' Icc 0 π) := by
  intro F
  have hc : Continuous F :=
    (continuous_finsetSum (f := HarmonicSineTerm) (Finset.Icc m (2 * m + 1))
      fun k _ => harmonicSineContinuous k).abs
  have hb := (isCompact_Icc (a := (0 : ℝ)) (b := π)).bddAbove_image hc.continuousOn
  obtain ⟨hθ, hs, hsum⟩ := p582_l24 (p := 1) le_rfl m
  have hl : sin (1 / 2) / 2 < F (1 / (2 * index m)) := by
    apply lt_of_lt_of_le _ (le_abs_self _)
    rw [harmonicSineAtOne]
    exact hs.trans_le hsum
  exact ⟨hb, hl.trans_le (le_csSup hb ⟨_, hθ, rfl⟩)⟩

abbrev HarmonicSineTailSupremumStaysPositive := p582_l25

theorem p582_l58 {p : ℝ} (hp : p ≤ 1) :
    ¬ ∃ f, UniformSeriesOn (SinePowerTerm p) f (Icc 0 π) := by
  intro h
  obtain ⟨N, hN⟩ := (theorem_9_14 _ _).mp h _ (half_pos halfSinePositive)
  obtain ⟨hθ, hlt, hle⟩ := p582_l24 hp N
  have hsmall := hN N le_rfl (2 * N + 1) (by omega) _ hθ
  exact (hlt.trans_le (hle.trans (le_abs_self _))).not_ge hsmall.le

abbrev SinePowerSeriesFailsUniformCauchyAtZero := @p582_l58

theorem example_9_21 :
    (∃ f, PointwiseSeriesOn HarmonicSineTerm f univ) ∧
    (∀ η : ℝ, 0 < η → η < π / 2 →
      ∃ f, UniformSeriesOn HarmonicSineTerm f (Icc η (2 * π - η))) ∧
    ¬ ∃ f, UniformSeriesOn HarmonicSineTerm f (Icc 0 π) := by
  refine ⟨p580_l42, fun _ => p581_l29, ?_⟩
  rw [harmonicSineAtOne]
  exact p582_l58 le_rfl

abbrev HarmonicSineSeriesUniformAndNonuniformDomains := example_9_21

theorem example_9_18_uniform_iff (p : ℝ) :
    (∃ f, UniformSeriesOn (SinePowerTerm p) f univ) ↔ 1 < p := by
  constructor
  · rintro ⟨f, hf⟩
    by_contra! hp
    exact p582_l58 hp ⟨f, TendstoUniformlyOn.mono hf (subset_univ _)⟩
  · exact fun hp => ⟨_, (example_9_18 hp).1⟩

abbrev SinePowerUniformConvergenceThreshold := example_9_18_uniform_iff

end Bruckner.ElementaryRealAnalysis.Chapter09
