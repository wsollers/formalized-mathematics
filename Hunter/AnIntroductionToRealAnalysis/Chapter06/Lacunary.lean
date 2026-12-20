import Hunter.AnIntroductionToRealAnalysis.Chapter06.Factorials

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter06

open Filter Topology Set Chapter05
open scoped NNReal ENNReal

def dyadic (n : ℕ) := 2 ^ n
def gaps := insertZeros dyadic (fun k => (-1 : ℝ) ^ k)
def lac (x : ℝ) (n : ℕ) := (-1 : ℝ) ^ n * x ^ dyadic n
def wave (x : ℝ) := ∑' n, lac x n

lemma dyadic_strict : StrictMono dyadic := pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))

theorem p078_l20 (x : ℝ) :
    scalarPrefixes (lac x) 6 = x - x ^ 2 + x ^ 4 - x ^ 8 + x ^ 16 - x ^ 32 := by
  norm_num [scalarPrefixes, Finset.sum_range_succ, lac, dyadic]
  <;> ring

abbrev FirstDyadicPowers := p078_l20

theorem p083_l08_corrected :
    (∀ k, gaps (dyadic k) = (-1 : ℝ) ^ k) ∧ (∀ n ∉ range dyadic, gaps n = 0) :=
  ⟨fun k => dyadic_strict.injective.extend_apply (fun i => (-1 : ℝ)^i) (fun _ => 0) k, fun _ h => zero_off _ h⟩

abbrev SignedDyadicCoefficients := p083_l08_corrected

theorem p083_l08_counterexample : 2 ∈ range dyadic ∧ gaps 2 ≠ 1 := by
  refine ⟨⟨1, rfl⟩, ?_⟩
  change gaps (dyadic 1) ≠ 1
  rw [p083_l08_corrected.1]
  norm_num

abbrev NegativeSecondCoefficient := p083_l08_counterexample

theorem p083_l36 (k : ℕ) : dyadic (k + 1) - dyadic k = dyadic k ∧
    ∀ n, dyadic k < n → n < dyadic (k + 1) → gaps n = 0 := by
  constructor
  · unfold dyadic; rw [pow_succ]; omega
  · intro n hl hu
    apply p083_l08_corrected.2
    rintro ⟨m, rfl⟩
    have h := dyadic_strict.lt_iff_lt.mp hl
    have h' := dyadic_strict.lt_iff_lt.mp hu
    omega

abbrev DoublingSupportGaps := p083_l36

theorem p083_l15 (x : ℝ) (n : ℕ) :
    |Terms gaps 0 n x| ≤ |x| ^ n ∧ |lac x n| = |x| ^ dyadic n := by
  rw [p077_l07, abs_mul, abs_pow]
  constructor
  · by_cases h : n ∈ range dyadic
    · obtain ⟨k, rfl⟩ := h
      simp [p083_l08_corrected.1, abs_pow]
    · rw [p083_l08_corrected.2 n h, abs_zero, zero_mul]
      positivity
  · simp [lac, abs_mul, abs_pow]

abbrev LacunaryComparison := p083_l15

lemma lac_sum {x : ℝ} (h : |x| < 1) : Summable (lac x) := by
  have hs := (summable_geometric_of_lt_one (abs_nonneg _) h).comp_injective dyadic_strict.injective
  exact Summable.of_norm_bounded hs fun n => (p083_l15 x n).2.le

theorem p083_l23 {x : ℝ} (h : 1 ≤ |x|) :
    (¬ Tendsto (lac x) atTop (𝓝 0)) ∧ ¬ Converges (atPoint gaps 0 x) := by
  have ht : ¬ Tendsto (lac x) atTop (𝓝 0) := by
    intro ht
    have ha := ht.abs
    rw [abs_zero] at ha
    obtain ⟨n, hn⟩ := (ha.eventually (gt_mem_nhds zero_lt_one)).exists
    exact hn.not_ge (by rw [(p083_l15 x n).2]; exact one_le_pow₀ h)
  refine ⟨ht, fun hc => ht ?_⟩
  unfold lac
  simpa only [Function.comp_def, atPoint, p077_l07, p083_l08_corrected.1] using
    (theorem_6_30 hc).comp dyadic_strict.tendsto_atTop

abbrev LacunaryTermsOutside := @p083_l23

theorem example_6_13 :
    radius gaps = 1 ∧ ConvergenceInterval gaps 0 = Ioo (-1) 1 ∧
    ∀ x : ℝ, Converges (lac x) ↔ |x| < 1 := by
  have hd (x : ℝ) : Converges (atPoint gaps 0 x) ↔ |x| < 1 := by
    refine ⟨fun h => lt_of_not_ge fun h' => (p083_l23 h').2 h, fun h => ?_⟩
    exact ⟨wave x, ordered_of_hasSum
      ((sparse_sum dyadic_strict.injective _).mpr (lac_sum h).hasSum)⟩
  have he : ConvergenceInterval gaps 0 = Ioo (-1) 1 := Set.ext fun x => (hd x).trans abs_lt
  refine ⟨?_, he, fun x => ⟨fun h => lt_of_not_ge fun h' =>
    (p083_l23 h').1 (theorem_6_30 h), fun h => ⟨_, ordered_of_hasSum (lac_sum h).hasSum⟩⟩⟩
  rw [p079_l03 gaps 0, he, ← example_6_6.2.1, ← p079_l03, example_6_6.1]

abbrev LacunaryDomain := example_6_13

theorem p083_l24 :
    rootRate gaps = 1 ∧ ¬ (∀ᶠ n in atTop, gaps n ≠ 0) := by
  constructor
  · have h := (theorem_6_5 gaps).symm.trans example_6_13.1
    simpa using congrArg Inv.inv h
  · intro h
    obtain ⟨N, hN⟩ := eventually_atTop.mp h
    have hn : N + 2 ≤ dyadic (N + 2) := dyadic_strict.id_le (N + 2)
    have hd := (p083_l36 (N + 2)).1
    apply hN (dyadic (N + 2) + 1) (by omega)
    exact (p083_l36 (N + 2)).2 _ (by omega) (by omega)

abbrev GapRootRateAndRatioFailure := p083_l24

lemma wave_step {x : ℝ} (hx : |x| < 1) : wave x + wave (x ^ 2) = x := by
  have h (n : ℕ) : lac x (n + 1) = -lac (x ^ 2) n := by
    simp only [lac, dyadic, pow_succ (-1 : ℝ), pow_succ' (2 : ℕ), pow_mul]
    ring
  have ht := (lac_sum hx).tsum_eq_zero_add
  rw [show lac x 0 = x by simp [lac, dyadic]] at ht
  simp only [h, tsum_neg] at ht
  unfold wave
  linarith

private def model (u : ℝ) := 1 / 2 - u / 3 - u ^ 2 / 15 - 4 * u ^ 3 / 135
private def err (x : ℝ) := wave x - model (1 - x)
private def margin (x : ℝ) := 1 / 1000 + (1 - x) ^ 4 / 10

private lemma start : margin (3 / 4) < err (3 / 4) := by
  have ha : Antitone (fun n => (3 / 4 : ℝ) ^ dyadic n) := fun _ _ h =>
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (dyadic_strict.monotone h)
  have hl : scalarPrefixes (lac (3 / 4)) 6 ≤ wave (3 / 4) :=
    ha.alternating_series_le_tendsto
      (lac_sum (by norm_num : |(3 / 4 : ℝ)| < 1)).hasSum.tendsto_sum_nat 3
  rw [p078_l20] at hl
  unfold margin err model
  norm_num at hl ⊢
  linarith

private lemma defect {x : ℝ} (hx : x ∈ Ico (3 / 4) 1) :
    |err x + err (x ^ 2)| ≤ margin (x ^ 2) - margin x := by
  let u := 1 - x
  have hu : 0 ≤ u := sub_nonneg.mpr hx.2.le
  have hu' : u ≤ 1 / 4 := by unfold u; linarith [hx.1]
  have ht : 0 ≤ 13 / 45 - 8 * u / 45 + 4 * u ^ 2 / 135 := by nlinarith
  have ht' : 13 / 45 - 8 * u / 45 + 4 * u ^ 2 / 135 ≤ 1 / 3 := by nlinarith
  have he : err x + err (x ^ 2) = -(u ^ 4 * (13 / 45 - 8 * u / 45 + 4 * u ^ 2 / 135)) := by
    have hw := wave_step (x := x) (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩)
    unfold err model u
    linarith
  have hp : 3 / 2 * u ≤ 1 - x ^ 2 := by
    unfold u; nlinarith [hx.1, hx.2]
  have hd := pow_le_pow_left₀ (by positivity) hp 4
  rw [he, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) ht)]
  unfold margin
  change _ ≤ 1 / 1000 + _ - (1 / 1000 + u ^ 4 / 10)
  nlinarith [mul_le_mul_of_nonneg_left ht' (pow_nonneg hu 4), pow_nonneg hu 4]

private def z : ℕ → ℝ
  | 0 => 3 / 4
  | n + 1 => Real.sqrt (z n)

private lemma z_props (n : ℕ) : z n ∈ Ico (3 / 4) 1 ∧ 1 - z n ≤ (2 / 3 : ℝ) ^ n := by
  induction n with
  | zero => norm_num [z]
  | succ n ih =>
    obtain ⟨⟨hl, hu⟩, he⟩ := ih
    have ha : z n ≤ z (n + 1) := Real.le_sqrt_self_iff.mpr hu.le
    have hb : z (n + 1) < 1 := by
      simpa [z] using Real.sqrt_lt_sqrt (by linarith : 0 ≤ z n) hu
    have hc : z (n + 1) ^ 2 = z n := Real.sq_sqrt (by linarith)
    refine ⟨⟨hl.trans ha, hb⟩, ?_⟩
    rw [pow_succ]
    nlinarith

private lemma z_limit : Tendsto z atTop (𝓝[<] 1) := by
  have ht : Tendsto (fun n => 1 - (2 / 3 : ℝ) ^ n) atTop (𝓝 1) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)).const_sub 1
  exact tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
      (fun n => by linarith [(z_props n).2]) (fun n => (z_props n).1.2.le),
      Eventually.of_forall fun n => (z_props n).1.2⟩

private lemma sign_change (n : ℕ) :
    (margin (z n) < err (z n) → err (z (n + 1)) < -margin (z (n + 1))) ∧
    (err (z n) < -margin (z n) → margin (z (n + 1)) < err (z (n + 1))) := by
  have hd := defect (z_props (n + 1)).1
  rw [show z (n + 1) ^ 2 = z n from Real.sq_sqrt (by linarith [(z_props n).1.1]), abs_le] at hd
  constructor <;> intro h <;> linarith [hd.1, hd.2]

theorem p083_l47 :
    (∃ᶠ x in 𝓝[<] (1 : ℝ), 1 / 2 + 1 / 2000 < wave x) ∧
    (∃ᶠ x in 𝓝[<] (1 : ℝ), wave x < 1 / 2 - 1 / 2000) := by
  have he (n : ℕ) : margin (z (2 * n)) < err (z (2 * n)) := by
    induction n with
    | zero => exact start
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
      exact (sign_change _).2 ((sign_change _).1 ih)
  have hm : Tendsto (fun n => model (1 - z n)) atTop (𝓝 (1 / 2)) := by
    have hc : Continuous (fun x => model (1 - x)) := by unfold model; fun_prop
    simpa [Function.comp_def, model] using
      (hc.tendsto 1).comp (z_limit.mono_right nhdsWithin_le_nhds)
  have low : ∀ n, (1 : ℝ) / 1000 ≤ margin (z n) := fun n =>
    le_add_of_nonneg_right (by positivity)
  constructor
  · intro h
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((z_limit.eventually h).and
      (hm.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 - 1 / 2000 < 1 / 2))))
    obtain ⟨h₁, h₂⟩ := hN (2 * N) (by omega)
    have h₃ := he N
    unfold err at h₃
    exact h₁ (by linarith [low (2 * N)])
  · intro h
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((z_limit.eventually h).and
      (hm.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1 / 2 + 1 / 2000))))
    obtain ⟨h₁, h₂⟩ := hN (2 * N + 1) (by omega)
    have h₃ := (sign_change _).1 (he N)
    unfold err at h₃
    exact h₁ (by linarith [low (2 * N + 1)])

abbrev SeparatedLacunaryOscillations := p083_l47

theorem p083_l50 : ¬ ∃ L, Tendsto wave (𝓝[<] 1) (𝓝 L) := by
  rintro ⟨L, h⟩
  rcases le_total L (1 / 2) with hl | hl
  · obtain ⟨x, h₁, h₂⟩ := (p083_l47.1.and_eventually
      (h.eventually (gt_mem_nhds (show L < 1 / 2 + 1 / 2000 by linarith)))).exists
    exact h₁.not_gt h₂
  · obtain ⟨x, h₁, h₂⟩ := (p083_l47.2.and_eventually
      (h.eventually (lt_mem_nhds (show 1 / 2 - 1 / 2000 < L by linarith)))).exists
    exact h₁.not_gt h₂

abbrev NoLacunaryRadialLimit := p083_l50

end Hunter.AnIntroductionToRealAnalysis.Chapter06
