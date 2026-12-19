import Hunter.AnIntroductionToRealAnalysis.Chapter03.Continuity
import Hunter.AnIntroductionToRealAnalysis.Chapter02.InfiniteExamples
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter03

open Set Filter Topology Chapter01 Chapter02
open scoped Real

theorem example_3_7 :
    ContinuousOn Real.sqrt (Ici 0) ∧
    (∀ x c : ℝ, 0 ≤ x → 0 < c →
      |√x - √c| = |(x - c) / (√x + √c)| ∧ |√x - √c| ≤ |x - c| / √c) ∧
    ∀ ε > (0 : ℝ), ∀ x ∈ Ico 0 (ε ^ 2), |√x - √0| < ε := by
  refine ⟨Real.continuous_sqrt.continuousOn, fun x c hx hc => ?_, fun ε he x hx => ?_⟩
  · have hp := Real.sqrt_pos.2 hc
    have hn := Real.sqrt_nonneg x
    have h : √x - √c = (x - c) / (√x + √c) := by
      rw [eq_div_iff (by linarith : √x + √c ≠ 0)]
      nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hc.le]
    refine ⟨congrArg abs h, ?_⟩
    rw [h, abs_div, abs_of_pos (by linarith : 0 < √x + √c)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hp (by linarith)
  · rw [Real.sqrt_zero, sub_zero, abs_of_nonneg (Real.sqrt_nonneg x)]
    exact (Real.sqrt_lt' he).2 hx.2

abbrev RootEstimatesAndContinuity := example_3_7

theorem example_3_8 : Continuous Real.sin ∧
    ∀ x c : ℝ, |Real.sin x - Real.sin c| ≤ 2 * |Real.sin ((x - c) / 2)| ∧
    2 * |Real.sin ((x - c) / 2)| ≤ |x - c| := by
  refine ⟨Real.continuous_sin, fun x c => ⟨?_, ?_⟩⟩
  · rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  · have hs := Real.abs_sin_le_abs (x := (x - c) / 2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs
    linarith

abbrev SineDifferenceEstimate := example_3_8

variable {A : Set ℝ} {c : ℝ} {f : ℝ → ℝ}

abbrev p028_l76 (A : Set ℝ) (f : ℝ → ℝ) (c : ℝ) :=
  ∃ L, Tendsto f (approach A c) (𝓝 L) ∧ L ≠ f c

abbrev RemovableWithin := p028_l76

abbrev p028_l78 (A : Set ℝ) (f : ℝ → ℝ) (c : ℝ) :=
  (¬ ∃ L, Tendsto f (approach A c) (𝓝 L)) ∧
    ∃ l r, Tendsto f (𝓝[A ∩ Iio c] c) (𝓝 l) ∧ Tendsto f (𝓝[A ∩ Ioi c] c) (𝓝 r) ∧ l ≠ r

abbrev JumpWithin := p028_l78

abbrev p029_l04 (A : Set ℝ) (f : ℝ → ℝ) (c : ℝ) :=
  (¬ ∃ L, Tendsto f (approach A c) (𝓝 L)) ∧
    ((¬ ∃ l, Tendsto f (𝓝[A ∩ Iio c] c) (𝓝 l)) ∨
     (¬ ∃ r, Tendsto f (𝓝[A ∩ Ioi c] c) (𝓝 r)))

abbrev EssentialWithin := p029_l04

theorem p028_l74 (_hm : c ∈ A) (hc : c ∈ derivedSet A) (f : ℝ → ℝ) :
    ¬ ContinuousWithinAt f A c ↔
      RemovableWithin A f c ∨ JumpWithin A f c ∨ EssentialWithin A f c := by
  rw [p026_l03]
  constructor
  · intro hn
    by_cases h : ∃ L, Tendsto f (approach A c) (𝓝 L)
    · obtain ⟨L, hL⟩ := h
      exact .inl ⟨L, hL, fun e => hn (e ▸ hL)⟩
    by_cases hl : ∃ l, Tendsto f (𝓝[A ∩ Iio c] c) (𝓝 l)
    · obtain ⟨l, hl⟩ := hl
      by_cases hr : ∃ r, Tendsto f (𝓝[A ∩ Ioi c] c) (𝓝 r)
      · obtain ⟨r, hr⟩ := hr
        refine .inr (.inl ⟨h, l, r, hl, hr, ?_⟩)
        intro he
        subst r
        apply h
        exact ⟨l, by rw [approach, ← nhdsWithinLT_sup_nhdsWithinGT, tendsto_sup]; exact ⟨hl, hr⟩⟩
      · exact .inr (.inr ⟨h, .inr hr⟩)
    · exact .inr (.inr ⟨h, .inl hl⟩)
  · rintro (⟨L, h, hne⟩ | ⟨h, _⟩ | ⟨h, _⟩) ht
    · exact hne (proposition_2_18 hc h ht)
    · exact h ⟨_, ht⟩
    · exact h ⟨_, ht⟩

abbrev DiscontinuityAlternatives := @p028_l74

theorem p028_l77 {L : ℝ} (h : Tendsto f (approach A c) (𝓝 L)) :
    ContinuousWithinAt (Function.update f c L) A c := by
  rw [p026_l03, Function.update_self]
  exact (p015_l14 (A := A) (c := c) (f := f) (g := Function.update f c L)
    (fun _ hx => (Function.update_of_ne hx.2 _ _).symm)).mp h

abbrev RepairByUpdatingValue := @p028_l77

theorem example_3_9 : ¬ ContinuousAt Real.sign 0 ∧ JumpWithin univ Real.sign 0 ∧
    Tendsto Real.sign (𝓝[<] 0) (𝓝 (-1)) ∧ Tendsto Real.sign (𝓝[>] 0) (𝓝 1) := by
  refine ⟨fun h => example_2_6 ⟨_, (p026_l03 _ _ _).mp h.continuousWithinAt⟩,
    ⟨example_2_6, -1, 1, ?_, ?_, by norm_num⟩, example_2_10.2, example_2_10.1⟩
  · simpa using example_2_10.2
  · simpa using example_2_10.1

abbrev SignJumpAtZero := example_3_9

theorem example_3_10 :
    let g := fun x : ℝ => 1 / x
    g 0 = 0 ∧ ¬ ContinuousAt g 0 ∧ EssentialWithin univ g 0 ∧
    (¬ ∃ L, Tendsto g (𝓝[<] 0) (𝓝 L)) ∧ (¬ ∃ L, Tendsto g (𝓝[>] 0) (𝓝 L)) := by
  intro g
  have hl : ¬ ∃ L, Tendsto g (𝓝[<] 0) (𝓝 L) :=
    fun ⟨L, hL⟩ => not_tendsto_nhds_of_tendsto_atBot example_2_15.2 L hL
  have hr : ¬ ∃ L, Tendsto g (𝓝[>] 0) (𝓝 L) :=
    fun ⟨L, hL⟩ => not_tendsto_nhds_of_tendsto_atTop example_2_15.1 L hL
  refine ⟨by simp [g], fun h => hl ⟨_, h.continuousWithinAt⟩,
    ⟨?_, .inl (by simpa using hl)⟩, hl, hr⟩
  simpa [approach, nonzeroLine, sdiff_eq, g] using example_2_7

abbrev ReciprocalEssentialAtZero := example_3_10

lemma wave_continuousAt (hc : c ≠ 0) : ContinuousAt wave c :=
  Real.continuous_sin.continuousAt.comp
    (show ContinuousAt (fun x : ℝ => 1 / x) c from continuousAt_const.div₀ continuousAt_id hc)

theorem example_3_11 :
    wave 0 = 0 ∧ (∀ x, ContinuousAt wave x ↔ x ≠ 0) ∧ EssentialWithin univ wave 0 := by
  have hn : ¬ ∃ L, Tendsto wave (approach univ 0) (𝓝 L) := by
    simpa [approach, nonzeroLine, sdiff_eq] using example_2_8
  refine ⟨by simp [wave], fun x => ⟨?_, wave_continuousAt⟩, hn, .inr ?_⟩
  · rintro h rfl
    exact hn ⟨_, (p026_l03 _ _ _).mp h.continuousWithinAt⟩
  · rw [univ_inter]
    rintro ⟨L, hL⟩
    have h (θ : ℝ) : L = Real.sin θ :=
      tendsto_nhds_unique (hL.comp (sample_tendsto θ))
        (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (wave_sample θ i).symm))
    have h0 := h 0
    have h1 := h (π / 2)
    rw [Real.sin_zero] at h0
    rw [Real.sin_pi_div_two] at h1
    exact zero_ne_one (h0.symm.trans h1)

abbrev InverseSineWaveDiscontinuity := example_3_11

def dampedWave (x : ℝ) := x * wave x

theorem example_3_12 :
    dampedWave 0 = 0 ∧ (∀ x, |dampedWave x| ≤ |x|) ∧ Continuous dampedWave := by
  have h0 : dampedWave 0 = 0 := by simp [dampedWave]
  have bound (x : ℝ) : |dampedWave x| ≤ |x| := by
    rw [dampedWave, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  refine ⟨h0, bound, continuous_iff_continuousAt.mpr fun x => ?_⟩
  by_cases hx : x = 0
  · subst x
    rw [Metric.continuousAt_iff]
    intro ε he
    refine ⟨ε, he, fun y hy => ?_⟩
    simpa [Real.dist_eq, h0] using (bound y).trans_lt (by simpa [Real.dist_eq] using hy : |y| < ε)
  · exact continuousAt_id.mul (wave_continuousAt hx)

abbrev DampedWaveContinuity := example_3_12

theorem p028_l39 {v : ℝ} (hv : v ≠ 0) :
    let g := Function.update dampedWave 0 v
    RemovableWithin univ g 0 ∧ ¬ ContinuousAt g 0 := by
  intro g
  have ht : Tendsto g (𝓝[≠] 0) (𝓝 0) := by
    have h := (puncturedAt 0 dampedWave).mp example_3_12.2.2.continuousAt
    rw [example_3_12.1] at h
    exact h.congr' (eventually_nhdsWithin_of_forall fun _ hn =>
      (Function.update_of_ne hn v dampedWave).symm)
  have hne : 0 ≠ g 0 := by simpa [g] using hv.symm
  exact ⟨⟨0, by simpa only [approach, ← compl_eq_univ_sdiff] using ht, hne⟩,
    fun h => hne (tendsto_nhds_unique ht ((puncturedAt _ _).mp h))⟩

abbrev ChangedDampedWaveValue := @p028_l39

end Hunter.AnIntroductionToRealAnalysis.Chapter03
