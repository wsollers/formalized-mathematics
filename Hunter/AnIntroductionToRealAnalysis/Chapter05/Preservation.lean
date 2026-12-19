import Hunter.AnIntroductionToRealAnalysis.Chapter05.Uniform

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter05

open Filter Topology Set Chapter01 Chapter02

variable {A : Set ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}

theorem theorem_5_14 (hb : ∀ i, BoundedOnDomain (F i) A)
    (hu : TendstoUniformlyOn F f atTop A) : BoundedOnDomain f A := by
  obtain ⟨i, hi⟩ := (uniform_errors.mp hu 1 zero_lt_one).exists
  obtain ⟨M, hm, hM⟩ := hb i
  refine ⟨1 + M, by linarith, fun x hx => ?_⟩
  have h := abs_sub_abs_le_abs_sub (f x) (F i x)
  rw [abs_sub_comm] at h
  linarith [hi x hx, hM x hx]

abbrev BoundedUniformLimit := @theorem_5_14

theorem p065_l32 (hp : PointwiseOn F f A) {M : ℝ}
    (hb : ∀ i, ∀ x ∈ A, |F i x| ≤ M) : ∀ x ∈ A, |f x| ≤ M :=
  fun x hx => le_of_tendsto (hp x hx).abs (Eventually.of_forall fun i => hb i x hx)

abbrev SharedBoundPassesPointwise := @p065_l32

theorem p065_l34 (hb : ∀ i, BoundedOnDomain (F i) A) (hp : PointwiseOn F f A)
    (h : ¬ BoundedOnDomain f A) : ¬ ∃ g, TendstoUniformlyOn F g atTop A :=
  fun hu => h (theorem_5_14 hb ((only_possible_uniform_limit hp).mp hu))

abbrev UnboundedPointwiseObstruction := @p065_l34

theorem p065_l44 (i : ℕ) {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) :
    |regularized i x - 1 / x| = 1 / (x * (counting i * x + 1)) ∧
    1 / (x * (counting i * x + 1)) < 1 / (counting i * x ^ 2) ∧
    1 / (counting i * x ^ 2) ≤ 1 / (counting i * a ^ 2) := by
  have hi := posCount i
  have xp := ha.trans_le hx
  refine ⟨?_, one_div_lt_one_div_of_lt (by positivity) (by linarith),
    one_div_le_one_div_of_le (by positivity) (by gcongr)⟩
  have e : regularized i x - 1 / x = -(1 / (x * (counting i * x + 1))) := by
    unfold regularized
    field_simp
    <;> ring
  rw [e, abs_neg, abs_of_pos (by positivity)]

abbrev UniformReciprocalEstimate := @p065_l44

theorem p065_l66 {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) (i : ℕ)
    (hi : 1 / (a ^ 2 * ε) < counting i) (x : ℝ) (hx : a ≤ x) :
    |regularized i x - 1 / x| < ε := by
  obtain ⟨e, h₁, h₂⟩ := p065_l44 i ha hx
  rw [e]
  apply (h₁.trans_le h₂).trans
  rw [div_lt_iff₀ (mul_pos (posCount i) (by positivity))]
  linarith [(div_lt_iff₀ (by positivity : 0 < a ^ 2 * ε)).mp hi]

abbrev ReciprocalCutoff := @p065_l66

theorem example_5_15 :
    (¬ ∃ f, TendstoUniformlyOn regularized f atTop (Ioo 0 1)) ∧
    ∀ a ∈ Ioo (0 : ℝ) 1, TendstoUniformlyOn regularized (fun x => 1 / x) atTop (Ico a 1) ∧
      ∀ x ∈ Ico a 1, |1 / x| ≤ 1 / a := by
  refine ⟨p065_l34 example_5_2.2.1 example_5_2.1 example_5_2.2.2, fun a ha => ⟨?_, ?_⟩⟩
  · apply uniform_errors.mpr
    intro ε he
    filter_upwards [counting_tendsto.eventually_gt_atTop (1 / (a ^ 2 * ε))] with i hi x hx
    exact p065_l66 ha.1 he i hi x hx.1
  · intro x hx
    rw [abs_of_pos (one_div_pos.mpr (ha.1.trans_le hx.1))]
    exact one_div_le_one_div_of_le ha.1 hx.1

abbrev UniformAwayFromPole := example_5_15

theorem theorem_5_16 (hc : ∀ i, ContinuousOn (F i) A)
    (hu : TendstoUniformlyOn F f atTop A) : ContinuousOn f A :=
  hu.continuousOn (Eventually.of_forall hc).frequently

abbrev ContinuousUniformLimit := @theorem_5_16

theorem p066_l13 (hu : TendstoUniformlyOn F f atTop A) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ A, ∀ c ∈ A, |f x - f c| < |F n x - F n c| + 2 * ε / 3 := by
  filter_upwards [uniform_errors.mp hu (ε / 3) (by positivity)] with n hn x hx c hc
  have h₁ := dist_triangle (f x) (F n x) (f c)
  have h₂ := dist_triangle (F n x) (F n c) (f c)
  rw [dist_comm (f x) (F n x)] at h₁
  simp only [Real.dist_eq] at h₁ h₂
  linarith [hn x hx, hn c hc]

abbrev TransferOscillation := @p066_l13

theorem p066_l34 (hc : ∀ i, ContinuousOn (F i) A)
    (hu : TendstoUniformlyOn F f atTop A) {c : ℝ} (h : c ∈ A) :
    ((∀ i, Tendsto (F i) (𝓝[A \ {c}] c) (𝓝 (F i c))) ∧
      Tendsto (fun i => F i c) atTop (𝓝 (f c))) ∧
    (PointwiseOn F f A ∧ Tendsto f (𝓝[A \ {c}] c) (𝓝 (f c))) :=
  ⟨⟨fun i => (hc i c h).tendsto.mono_left (nhdsWithin_mono _ sdiff_subset),
    hu.tendsto_at h⟩, p063_l25 hu,
    (theorem_5_16 hc hu c h).tendsto.mono_left (nhdsWithin_mono _ sdiff_subset)⟩

abbrev ExchangeContinuousLimits := @p066_l34

theorem p066_l43 (hc : ∀ i, ContinuousOn (F i) A)
    (hp : PointwiseOn F f A) (h : ¬ ContinuousOn f A) :
    ¬ ∃ g, TendstoUniformlyOn F g atTop A :=
  fun hu => h (theorem_5_16 hc ((only_possible_uniform_limit hp).mp hu))

abbrev DiscontinuousLimitObstruction := @p066_l43

theorem p066_l45 :
    (∀ i, ContinuousOn (tent i) (Icc 0 1)) ∧
    ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Icc 0 1) ∧
    PointwiseOn tent (fun _ => 0) (Icc 0 1) ∧
    ¬ TendstoUniformlyOn tent (fun _ => 0) atTop (Icc 0 1) := by
  refine ⟨fun i => ?_, continuousOn_const, example_5_4.1, fun h => example_5_10 ⟨_, h⟩⟩
  exact (continuous_const.mul (continuous_const.max
    (continuous_id.min (continuous_const.sub continuous_id)))).continuousOn

abbrev ContinuousLimitInsufficient := p066_l45

theorem p067_l03 :
    (TendstoUniformlyOn vibration (fun _ => 0) atTop univ ∧
      (∀ i x, HasDerivAt (vibration i) (speed i x) x) ∧ ¬ ∃ g, PointwiseOn speed g univ) ∧
    (TendstoUniformlyOn rounded abs atTop univ ∧ (∀ i, Differentiable ℝ (rounded i)) ∧
      ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0) := by
  refine ⟨⟨example_5_11.1, example_5_5.2⟩, Metric.tendstoUniformlyOn_iff.mpr ?_,
    example_5_6.2.2⟩
  intro ε he
  filter_upwards [reciprocal_tendsto.sqrt.eventually
    (gt_mem_nhds (show Real.sqrt 0 < ε by simpa using he))] with i hi x _
  rw [Real.dist_eq]
  exact (p062_l56 i x).trans_lt hi

abbrev UniformLimitsNeedNotPreserveDerivatives := p067_l03

end Hunter.AnIntroductionToRealAnalysis.Chapter05
