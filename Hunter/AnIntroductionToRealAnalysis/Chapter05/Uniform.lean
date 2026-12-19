import Hunter.AnIntroductionToRealAnalysis.Chapter05.Pointwise
import Mathlib.Topology.UniformSpace.UniformApproximation

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter05

open Filter Topology Set Chapter01

variable {A : Set ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}

lemma uniform_errors :
    TendstoUniformlyOn F f atTop A ↔
      ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ x ∈ A, |F i x - f x| < ε := by
  rw [Metric.tendstoUniformlyOn_iff]
  simp only [Real.dist_eq, abs_sub_comm]

theorem definition_5_8 (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (A : Set ℝ) :
    TendstoUniformlyOn F f atTop A ↔ ∀ ε > (0 : ℝ), ∃ N : ℕ, 0 < N ∧
      ∀ i, N < i + 1 → ∀ x ∈ A, |F i x - f x| < ε := by
  rw [uniform_errors]
  constructor
  · intro h ε he
    obtain ⟨n, hn⟩ := eventually_atTop.mp (h ε he)
    exact ⟨n + 1, Nat.succ_pos _, fun i hi => hn i (by omega)⟩
  · intro h ε he
    obtain ⟨n, _, hn⟩ := h ε he
    exact eventually_atTop.mpr ⟨n, fun i hi => hn i (by omega)⟩

abbrev CommonCutoff := definition_5_8

theorem p063_l23 (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (A : Set ℝ) :
    PointwiseOn F f A ↔ ∀ x ∈ A, ∀ ε > (0 : ℝ), ∃ N : ℕ, 0 < N ∧
      ∀ i, N < i + 1 → |F i x - f x| < ε := by
  simp only [PointwiseOn, definition_5_1, Metric.tendsto_nhds, Real.dist_eq]
  constructor
  · intro h x hx ε he
    obtain ⟨n, hn⟩ := eventually_atTop.mp (h x hx ε he)
    exact ⟨n + 1, Nat.succ_pos _, fun i hi => hn i (by omega)⟩
  · intro h x hx ε he
    obtain ⟨n, _, hn⟩ := h x hx ε he
    exact eventually_atTop.mpr ⟨n, fun i hi => hn i (by omega)⟩

abbrev PointDependentCutoff := p063_l23

theorem p063_l25 (h : TendstoUniformlyOn F f atTop A) : PointwiseOn F f A :=
  fun _ hx => h.tendsto_at hx

abbrev UniformImpliesPointwise := @p063_l25

theorem p063_l26 :
    ¬ TendstoUniformlyOn F f atTop A ↔ ∃ ε > (0 : ℝ),
      ∀ N : ℕ, ∃ i, N < i + 1 ∧ ∃ x ∈ A, ε ≤ |F i x - f x| := by
  rw [uniform_errors]
  simp only [eventually_atTop, Nat.lt_succ_iff]
  push Not <;> rfl

abbrev WitnessesAgainstUniformity := @p063_l26

lemma only_possible_uniform_limit (h : PointwiseOn F f A) :
    (∃ g, TendstoUniformlyOn F g atTop A) ↔ TendstoUniformlyOn F f atTop A :=
  ⟨fun ⟨_, hu⟩ => hu.congr_right fun ⦃x⦄ hx => tendsto_nhds_unique (hu.tendsto_at hx) (h x hx),
    fun hu => ⟨_, hu⟩⟩

theorem p063_l31 (i : ℕ) {x ε : ℝ} (hx : x ∈ Ico 0 1) (he : ε ∈ Ioo 0 1) :
    (|powers i x - spike 1 x| < ε ↔ x < ε ^ (counting i)⁻¹) ∧
    ε ^ (counting i)⁻¹ < 1 := by
  have hi := posCount i
  have hr := Real.rpow_nonneg he.1.le (counting i)⁻¹
  refine ⟨?_, Real.rpow_lt_one he.1.le he.2 (inv_pos.mpr hi)⟩
  rw [powers, spike, if_neg hx.2.ne, sub_zero, abs_of_nonneg (pow_nonneg hx.1 _),
    ← pow_lt_pow_iff_left₀ hx.1 hr (Nat.succ_ne_zero i)]
  rw [show counting i = ((i + 1 : ℕ) : ℝ) by simp [counting],
    Real.rpow_inv_natCast_pow he.1.le (Nat.succ_ne_zero i)]

abbrev PowerErrorThreshold := @p063_l31

theorem p063_l35 {b ε : ℝ} (hb : b ∈ Ioo 0 1) (he : 0 < ε) (i : ℕ)
    (hi : Real.log ε / Real.log b < counting i) (x : ℝ) (hx : x ∈ Icc 0 b) :
    |powers i x - spike 1 x| < ε := by
  rw [powers, spike, if_neg (hx.2.trans_lt hb.2).ne, sub_zero,
    abs_of_nonneg (pow_nonneg hx.1 _)]
  apply lt_of_le_of_lt (pow_le_pow_left₀ hx.1 hx.2 _)
  rw [← Real.log_lt_log_iff (pow_pos hb.1 _) he, Real.log_pow]
  simpa [counting] using (div_lt_iff_of_neg (Real.log_neg hb.1 hb.2)).mp hi

abbrev InteriorLogCutoff := @p063_l35

theorem p063_l36_counterexample :
    (0 : ℝ) ∈ Ico 0 1 ∧ ¬ ∃ t, Real.exp t = 0 :=
  ⟨⟨le_rfl, zero_lt_one⟩, fun ⟨t, ht⟩ => (Real.exp_pos t).ne' ht⟩

abbrev ZeroHasNoRealLogarithm := p063_l36_counterexample

theorem p063_l36_corrected (i : ℕ) (x : ℝ) (hx : x ∈ Icc 0 0) :
    |powers i x - spike 1 x| = 0 := by
  have hx0 : x = 0 := le_antisymm hx.2 hx.1
  simp [hx0, powers, spike]

abbrev SingletonPowerError := p063_l36_corrected

theorem example_5_9 :
    PointwiseOn powers (spike 1) (Icc 0 1) ∧
    (¬ ∃ g, TendstoUniformlyOn powers g atTop (Icc 0 1)) ∧
    ∀ b ∈ Ico (0 : ℝ) 1, TendstoUniformlyOn powers (spike 1) atTop (Icc 0 b) := by
  refine ⟨example_5_3.1, ?_, fun b hb => uniform_errors.mpr fun ε he => ?_⟩
  · rw [only_possible_uniform_limit example_5_3.1]
    intro h
    exact example_5_3.2.2 (h.continuousOn (Eventually.of_forall example_5_3.2.1).frequently
      1 (right_mem_Icc.mpr zero_le_one))
  · rcases hb.1.eq_or_lt with h | h
    · subst b
      refine Eventually.of_forall fun i x hx => ?_
      exact (p063_l36_corrected i x hx).trans_lt he
    · filter_upwards [counting_tendsto.eventually_gt_atTop (Real.log ε / Real.log b)] with i hi
      exact p063_l35 ⟨h, hb.2⟩ he i hi

abbrev LocalButNotGlobalUniformPowers := example_5_9

theorem p063_l51 (ε : ℝ) (i : ℕ) (hi : ε ≤ counting i) :
    ∃ x ∈ Icc 0 1, ε ≤ |tent i x - 0| := by
  refine ⟨_, (p062_l35 i).1, ?_⟩
  rwa [(p062_l35 i).2.1, sub_zero, abs_of_pos (posCount i)]

abbrev EveryToleranceFailsAtPeak := p063_l51

theorem example_5_10 : ¬ ∃ f, TendstoUniformlyOn tent f atTop (Icc 0 1) := by
  rw [only_possible_uniform_limit example_5_4.1, p063_l26]
  exact ⟨1, zero_lt_one, fun i => ⟨i, Nat.lt_succ_self _, p063_l51 1 i (one_le_counting i)⟩⟩

abbrev NoUniformTentLimit := example_5_10

theorem example_5_11 :
    TendstoUniformlyOn vibration (fun _ => 0) atTop univ ∧
    ∀ ε > (0 : ℝ), ∀ i, 1 / ε < counting i → ∀ x, |vibration i x| ≤ reciprocal i ∧
      reciprocal i < ε := by
  have h (ε : ℝ) (he : 0 < ε) (i : ℕ) (hi : 1 / ε < counting i) : reciprocal i < ε := by
    rw [reciprocal, div_lt_iff₀ (posCount i), mul_comm]
    exact (div_lt_iff₀ he).mp hi
  refine ⟨uniform_errors.mpr fun ε he => ?_, fun ε he i hi x =>
    ⟨vibration_bound i x, h ε he i hi⟩⟩
  filter_upwards [counting_tendsto.eventually_gt_atTop (1 / ε)] with i hi x _
  simpa using (vibration_bound i x).trans_lt (h ε he i hi)

abbrev WavesConvergeUniformly := example_5_11

theorem definition_5_12 (F : ℕ → ℝ → ℝ) (A : Set ℝ) :
    UniformCauchySeqOn F atTop A ↔ ∀ ε > (0 : ℝ), ∃ N : ℕ, 0 < N ∧
      ∀ m n, N < m + 1 → N < n + 1 → ∀ x ∈ A, |F m x - F n x| < ε := by
  rw [Metric.uniformCauchySeqOn_iff]
  simp only [Real.dist_eq]
  constructor
  · intro h ε he
    obtain ⟨N, hN⟩ := h ε he
    exact ⟨N + 1, Nat.succ_pos _, fun m n hm hn => hN m (by omega) n (by omega)⟩
  · intro h ε he
    obtain ⟨N, _, hN⟩ := h ε he
    exact ⟨N, fun m hm n hn => hN m n (by omega) (by omega)⟩

abbrev CauchyCommonCutoff := definition_5_12

theorem p064_l11 (hc : UniformCauchySeqOn F atTop A) (hp : PointwiseOn F f A) :
    TendstoUniformlyOn F f atTop A := hc.tendstoUniformlyOn_of_tendsto hp

abbrev UpgradePointwiseLimit := @p064_l11

theorem p064_l15 (h : TendstoUniformlyOn F f atTop A) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ m n, N < m + 1 → N < n + 1 → ∀ x ∈ A,
      |F m x - F n x| ≤ |F m x - f x| + |f x - F n x| ∧
      |F m x - f x| + |f x - F n x| < ε := by
  obtain ⟨N, hn, hN⟩ := (definition_5_8 _ _ _).mp h (ε / 2) (half_pos he)
  refine ⟨N, hn, fun m n hm hn' x hx => ⟨?_, ?_⟩⟩
  · simpa only [Real.dist_eq] using dist_triangle (F m x) (f x) (F n x)
  · rw [abs_sub_comm (f x)]
    linarith [hN m hm x hx, hN n hn' x hx]

abbrev UniformTwoTermEstimate := @p064_l15

theorem p064_l24 (hc : UniformCauchySeqOn F atTop A) :
    (∀ x ∈ A, CauchySeq fun n => F n x) ∧ ∃ f, PointwiseOn F f A :=
  ⟨fun _ hx => hc.cauchySeq hx, (p061_l14 F A).mpr fun _ hx =>
    cauchySeq_tendsto_of_complete (hc.cauchySeq hx)⟩

abbrev PointwiseCauchyLimits := @p064_l24

theorem theorem_5_13 (F : ℕ → ℝ → ℝ) (A : Set ℝ) :
    (∃ f, TendstoUniformlyOn F f atTop A) ↔ UniformCauchySeqOn F atTop A := by
  refine ⟨fun ⟨_, h⟩ => h.uniformCauchySeqOn, fun hc => ?_⟩
  obtain ⟨f, hf⟩ := (p064_l24 hc).2
  exact ⟨f, p064_l11 hc hf⟩

abbrev UniformCauchyCriterion := theorem_5_13

theorem p065_l03 (hp : PointwiseOn F f A) {ε : ℝ} {n : ℕ}
    (h : ∀ᶠ m in atTop, ∀ x ∈ A, |F m x - F n x| < ε / 2) :
    ∀ x ∈ A, |f x - F n x| ≤ ε / 2 := by
  intro x hx
  exact le_of_tendsto ((hp x hx).sub_const (F n x)).abs (h.mono fun _ hm => (hm x hx).le)

abbrev ClosedBoundAfterLimit := @p065_l03

end Hunter.AnIntroductionToRealAnalysis.Chapter05
