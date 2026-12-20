import Hunter.AnIntroductionToRealAnalysis.Chapter05.Preservation
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter05

open Filter Topology Set Chapter01 MeasureTheory

def bump (i : ℕ) (x : ℝ) := x / (1 + counting i * x ^ 2)
def bumpSlope (i : ℕ) (x : ℝ) :=
  (1 - counting i * x ^ 2) / (1 + counting i * x ^ 2) ^ 2

theorem p067_l32 (t : ℝ) : t / (1 + t ^ 2) ≤ 1 / 2 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (1 - t)]

abbrev ScaledBumpEstimate := p067_l32

theorem p067_l18 (i : ℕ) (x : ℝ) :
    let r := Real.sqrt (counting i)
    let t := r * |x|
    |bump i x| = 1 / r * (t / (1 + t ^ 2)) ∧ |bump i x| ≤ 1 / (2 * r) := by
  have hi := posCount i
  have hr := Real.sqrt_pos.mpr hi
  let r := Real.sqrt (counting i)
  let t := r * |x|
  have e : t ^ 2 = counting i * x ^ 2 := by
    unfold t r
    rw [mul_pow, Real.sq_sqrt hi.le, sq_abs]
  have h : |bump i x| = 1 / r * (t / (1 + t ^ 2)) := by
    rw [bump, abs_div, abs_of_pos (by positivity : 0 < 1 + counting i * x ^ 2), e]
    unfold t r
    field_simp
  refine ⟨h, h.le.trans ?_⟩
  calc
    _ ≤ 1 / r * (1 / 2) := mul_le_mul_of_nonneg_left (p067_l32 t) (one_div_pos.mpr hr).le
    _ = 1 / (2 * r) := by ring

abbrev BumpScaleAndBound := p067_l18

theorem p067_l45 (i : ℕ) :
    IsGreatest ((fun x => |bump i x|) '' univ) (1 / (2 * Real.sqrt (counting i))) := by
  have hi := posCount i
  have hr := Real.sqrt_pos.mpr hi
  refine ⟨⟨1 / Real.sqrt (counting i), mem_univ _, ?_⟩, ?_⟩
  · dsimp only
    rw [(p067_l18 _ _).1, abs_of_pos (one_div_pos.mpr hr), mul_one_div_cancel hr.ne']
    ring
  · rintro _ ⟨x, _, rfl⟩
    exact (p067_l18 i x).2

abbrev ExactBumpMaximum := p067_l45

theorem p067_l42 {ε : ℝ} (he : 0 < ε) (i : ℕ) (hi : 1 / (4 * ε ^ 2) < counting i)
    (x : ℝ) : |bump i x| < ε := by
  have h := Real.sqrt_pos.mpr (posCount i)
  have h' := (div_lt_iff₀ (show 0 < 4 * ε ^ 2 by positivity)).mp hi
  apply (p067_l18 i x).2.trans_lt
  rw [div_lt_iff₀ (by positivity)]
  have hs : 1 < (ε * (2 * Real.sqrt (counting i))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (posCount i).le]
    linarith
  nlinarith [show 0 < ε * (2 * Real.sqrt (counting i)) by positivity]

abbrev BumpUniformCutoff := @p067_l42

theorem p067_l47 (i : ℕ) (x : ℝ) : HasDerivAt (bump i) (bumpSlope i x) x := by
  have hi := posCount i
  have h := (((hasDerivAt_id' x).pow 2).const_mul (counting i)).const_add 1
  exact ((hasDerivAt_id' x).div h (by dsimp; positivity)).congr_deriv (by
    unfold bumpSlope
    norm_num
    <;> ring)

abbrev BumpDerivative := p067_l47

theorem p067_l52 : PointwiseOn bumpSlope (spike 0) univ := by
  intro x _
  by_cases hx : x = 0
  · subst x
    simp [bumpSlope, spike, tendsto_const_nhds]
  rw [spike, if_neg hx]
  have h : Tendsto (fun i => reciprocal i * (reciprocal i - x ^ 2) /
      (reciprocal i + x ^ 2) ^ 2) atTop (𝓝 0) := by
    simpa [Pi.div_def] using (reciprocal_tendsto.mul (reciprocal_tendsto.sub_const (x ^ 2))).div
      ((reciprocal_tendsto.add_const (x ^ 2)).pow 2) (by positivity)
  apply h.congr
  exact fun i => by
    have hi := posCount i
    unfold bumpSlope reciprocal
    field_simp
    <;> ring

abbrev BumpSlopeLimit := p067_l52

theorem example_5_17 :
    TendstoUniformlyOn bump (fun _ => 0) atTop univ ∧
    (∀ i x, HasDerivAt (bump i) (bumpSlope i x) x) ∧
    PointwiseOn bumpSlope (spike 0) univ ∧ ¬ ContinuousAt (spike 0) 0 ∧
    (¬ ∃ g, TendstoUniformlyOn bumpSlope g atTop univ) ∧
    Tendsto (fun i => bumpSlope i 0) atTop (𝓝 1) ∧
    spike 0 0 ≠ deriv (fun _ : ℝ => (0 : ℝ)) 0 := by
  have hj : ¬ ContinuousWithinAt (spike 0) univ 0 :=
    spike_jump reciprocal_tendsto (fun _ => mem_univ _) (fun i => (reciprocal_pos i).ne')
  refine ⟨uniform_errors.mpr ?_, p067_l47, p067_l52, fun h => hj h.continuousWithinAt,
    p066_l43 ?_ p067_l52 (fun h => hj (h 0 (mem_univ _))), ?_, by simp [spike]⟩
  · intro ε he
    filter_upwards [counting_tendsto.eventually_gt_atTop (1 / (4 * ε ^ 2))] with i hi x _
    simpa using p067_l42 he i hi x
  · intro i
    have hi := posCount i
    unfold bumpSlope
    apply Continuous.continuousOn
    exact (continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).div
      ((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).pow 2)
      (fun x => by dsimp; positivity)
  · simpa [spike] using p067_l52 0 (mem_univ _)

abbrev DerivativeLimitMismatch := example_5_17

variable {a b c x : ℝ} {F D : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}

theorem theorem_5_18 (hd : ∀ n, ∀ y ∈ Ioo a b, HasDerivAt (F n) (D n y) y)
    (hp : PointwiseOn F f (Ioo a b)) (hu : TendstoUniformlyOn D g atTop (Ioo a b)) :
    ∀ y ∈ Ioo a b, HasDerivAt f (g y) y :=
  fun _ hy => hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hu (Eventually.of_forall hd) hp hy

abbrev DifferentiateWithUniformDerivatives := @theorem_5_18

theorem p068_l03 (f g : ℝ → ℝ) (F D : ℕ → ℝ → ℝ) (n : ℕ) (c x : ℝ) :
    |slope f c x - g c| ≤ |slope f c x - slope (F n) c x| +
      |slope (F n) c x - D n c| + |D n c - g c| := by
  have h₁ := dist_triangle (slope f c x) (slope (F n) c x) (D n c)
  have h₂ := dist_triangle (slope f c x) (D n c) (g c)
  simp only [Real.dist_eq] at h₁ h₂
  linarith

abbrev SecantThreeTermEstimate := p068_l03

theorem p068_l53 (hd : ∀ n, ∀ y ∈ Ioo a b, HasDerivAt (F n) (D n y) y)
    (m n : ℕ) (hc : c ∈ Ioo a b) (hx : x ∈ Ioo a b) (hne : x ≠ c) :
    ∃ y ∈ uIoo c x, slope (F m) c x - slope (F n) c x = D m y - D n y := by
  have step (u v : ℝ) (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) (hlt : u < v) :
      ∃ y ∈ Ioo u v, slope (F m) u v - slope (F n) u v = D m y - D n y := by
    have sub : Icc u v ⊆ Ioo a b := fun z hz =>
      ⟨hu.1.trans_le hz.1, hz.2.trans_lt hv.2⟩
    have h (z : ℝ) (hz : z ∈ Icc u v) :=
      (hd m z (sub hz)).sub (hd n z (sub hz))
    obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope (fun z => F m z - F n z)
      (fun z => D m z - D n z) hlt
      (fun z hz => (h z hz).continuousAt.continuousWithinAt)
      (fun z hz => h z (Ioo_subset_Icc_self hz))
    refine ⟨y, hy, ?_⟩
    rw [he, slope_def_field, slope_def_field]
    ring
  rcases hne.lt_or_gt with h | h
  · rw [uIoo_of_ge h.le, slope_comm (F m), slope_comm (F n)]
    exact step x c hx hc h
  · rw [uIoo_of_le h.le]
    exact step c x hc hx h

abbrev MeanValueForSecantDifferences := @p068_l53

lemma slope_limit (hp : PointwiseOn F f (Ioo a b)) (hc : c ∈ Ioo a b) (hx : x ∈ Ioo a b) :
    Tendsto (fun n => slope (F n) c x) atTop (𝓝 (slope f c x)) := by
  simp only [slope_def_field]
  exact ((hp x hx).sub (hp c hc)).div_const _

theorem p068_l88 (hd : ∀ n, ∀ y ∈ Ioo a b, HasDerivAt (F n) (D n y) y)
    (hp : PointwiseOn F f (Ioo a b)) (hu : TendstoUniformlyOn D g atTop (Ioo a b))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ c ∈ Ioo a b, ∀ x ∈ Ioo a b, x ≠ c →
      |slope f c x - slope (F n) c x| ≤ ε / 3 := by
  obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hu.uniformCauchySeqOn
    (ε / 3) (by positivity)
  filter_upwards [eventually_ge_atTop N] with n hn c hc x hx hne
  apply le_of_tendsto ((slope_limit hp hc hx).sub_const (slope (F n) c x)).abs
  filter_upwards [eventually_ge_atTop N] with m hm
  obtain ⟨y, hy, e⟩ := p068_l53 hd m n hc hx hne
  rw [e, ← Real.dist_eq]
  exact (hN m hm n hn y (ordConnected_Ioo.uIcc_subset hc hx (Ioo_subset_Icc_self hy))).le

abbrev UniformSecantApproximation := @p068_l88

theorem p068_l147 (hd : ∀ n, ∀ y ∈ Ioo a b, HasDerivAt (F n) (D n y) y)
    (hp : PointwiseOn F f (Ioo a b)) (hu : TendstoUniformlyOn D g atTop (Ioo a b))
    (hc : c ∈ Ioo a b) :
    (∀ n, Tendsto (slope (F n) c) (𝓝[≠] c) (𝓝 (D n c))) ∧
    Tendsto (fun n => D n c) atTop (𝓝 (g c)) ∧
    (∀ x ∈ Ioo a b, Tendsto (fun n => slope (F n) c x) atTop (𝓝 (slope f c x))) ∧
    Tendsto (slope f c) (𝓝[≠] c) (𝓝 (g c)) :=
  ⟨fun n => hasDerivAt_iff_tendsto_slope.mp (hd n c hc), hu.tendsto_at hc,
    fun _ hx => slope_limit hp hc hx,
    hasDerivAt_iff_tendsto_slope.mp (theorem_5_18 hd hp hu c hc)⟩

abbrev ExchangeSecantLimits := @p068_l147

theorem p069_l07 (hD : ∀ n, ContinuousOn (D n) (Ioo a b))
    (hu : TendstoUniformlyOn D g atTop (Ioo a b)) (hc : c ∈ Ioo a b) (hx : x ∈ Ioo a b) :
    Tendsto (fun n => ∫ t in c..x, D n t) atTop (𝓝 (∫ t in c..x, g t)) := by
  have sub := ordConnected_Ioo.uIcc_subset hc hx
  have hg := theorem_5_16 hD hu
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ht : 0 < |x - c| + 1 := by positivity
  filter_upwards [uniform_errors.mp hu (ε / (|x - c| + 1)) (div_pos he ht)] with n hn
  rw [dist_eq_norm, ← intervalIntegral.integral_sub
    ((hD n).mono sub).intervalIntegrable (hg.mono sub).intervalIntegrable]
  refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ε / (|x - c| + 1)) fun y hy => ?_) ?_
  · simpa [Real.norm_eq_abs] using (hn y (sub (uIoc_subset_uIcc hy))).le
  · rw [div_mul_eq_mul_div, div_lt_iff₀ ht]
    linarith

abbrev IntegrateUniformLimit := @p069_l07

theorem p069_l17 (hd : ∀ n, ∀ y ∈ Ioo a b, HasDerivAt (F n) (D n y) y)
    (hD : ∀ n, ContinuousOn (D n) (Ioo a b))
    (hp : PointwiseOn F f (Ioo a b)) (hu : TendstoUniformlyOn D g atTop (Ioo a b))
    (hc : c ∈ Ioo a b) (hx : x ∈ Ioo a b) :
    Tendsto (fun n => F n x - F n c) atTop (𝓝 (∫ t in c..x, g t)) ∧
    f x = f c + ∫ t in c..x, g t := by
  have sub := ordConnected_Ioo.uIcc_subset hc hx
  have h : Tendsto (fun n => F n x - F n c) atTop (𝓝 (∫ t in c..x, g t)) :=
    (p069_l07 hD hu hc hx).congr fun n => intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy => hd n y (sub hy)) ((hD n).mono sub).intervalIntegrable
  exact ⟨h, by linarith [tendsto_nhds_unique ((hp x hx).sub (hp c hc)) h]⟩

abbrev RecoverLimitByIntegration := @p069_l17

theorem p069_l27 (hd : ∀ n, ∀ y ∈ Ioo a b, HasDerivAt (F n) (D n y) y)
    (hD : ∀ n, ContinuousOn (D n) (Ioo a b))
    (hp : PointwiseOn F f (Ioo a b)) (hu : TendstoUniformlyOn D g atTop (Ioo a b))
    (hx : x ∈ Ioo a b) : HasDerivAt f (g x) x := by
  have hg := theorem_5_16 hD hu
  have ht := intervalIntegral.integral_hasDerivAt_right
    (hg.mono (ordConnected_Ioo.uIcc_subset hx hx)).intervalIntegrable
    (hg.stronglyMeasurableAtFilter isOpen_Ioo x hx)
    ((hg x hx).continuousAt (isOpen_Ioo.mem_nhds hx))
  apply (ht.const_add (f x)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact (p069_l17 hd hD hp hu hx hy).2

abbrev ContinuousDerivativeFTCRoute := @p069_l27

end Hunter.AnIntroductionToRealAnalysis.Chapter05
