import Hunter.AnIntroductionToRealAnalysis.Chapter03.Operations
import Hunter.AnIntroductionToRealAnalysis.Chapter01.Compactness
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter03

open Set Filter Topology Chapter01 Chapter02
open scoped Real

variable {A : Set ℝ} {f : ℝ → ℝ} {ε : ℝ}

theorem definition_3_22 (f : ℝ → ℝ) (A : Set ℝ) :
    UniformContinuousOn f A ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x ∈ A, ∀ y ∈ A, |x - y| < δ → |f x - f y| < ε := by
  simp only [Metric.uniformContinuousOn_iff, Real.dist_eq]

abbrev UniformErrorTest := definition_3_22

theorem p031_l08 (hf : UniformContinuousOn f A) : ContinuousOn f A := hf.continuousOn

abbrev UniformImpliesPointwise := @p031_l08

def radii (f : ℝ → ℝ) (A : Set ℝ) (ε : ℝ) (δ : ℝ → ℝ) :=
  ∀ c ∈ A, 0 < δ c ∧ ∀ x ∈ A, |x - c| < δ c → |f x - f c| < ε

theorem p031_l11 (hf : ContinuousOn f A) (he : 0 < ε) : ∃ δ, radii f A ε δ := by
  have h := fun c (hc : c ∈ A) => (definition_3_1 hc f).mp (hf c hc) ε he
  choose! δ hd hs using h
  exact ⟨δ, fun c hc => ⟨hd c hc, hs c hc⟩⟩

abbrev PointwiseRadiusSelection := @p031_l11

theorem p031_l15 (he : 0 < ε) (h : ∀ δ, radii f A ε δ → IsGLB (δ '' A) 0) :
    ¬ UniformContinuousOn f A := by
  intro hu
  obtain ⟨d, hd, hs⟩ := (definition_3_22 f A).mp hu ε he
  have hg := h (fun _ => d) (fun c hc => ⟨hd, fun x hx => hs x hx c hc⟩)
  exact hd.not_ge (hg.2 (show d ∈ lowerBounds ((fun _ => d) '' A) by
    rintro _ ⟨_, _, rfl⟩; exact le_rfl))

abbrev VanishingOptimalRadiusObstruction := @p031_l15

theorem proposition_3_23 (f : ℝ → ℝ) (A : Set ℝ) :
    ¬ UniformContinuousOn f A ↔
      ∃ ε > 0, ∃ u v : ℕ → ℝ, (∀ n, u n ∈ A ∧ v n ∈ A) ∧
        Tendsto (fun n => |u n - v n|) atTop (𝓝 0) ∧
        ∀ n, ε ≤ |f (u n) - f (v n)| := by
  rw [definition_3_22]
  constructor
  · intro hn
    push Not at hn
    obtain ⟨ε, he, bad⟩ := hn
    choose u hu v hv hd hs using fun n => bad (reciprocal n) (reciprocal_pos n)
    exact ⟨ε, he, u, v, fun n => ⟨hu n, hv n⟩,
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds reciprocal_tendsto
        (fun _ => abs_nonneg _) (fun n => (hd n).le), hs⟩
  · rintro ⟨ε, he, u, v, hm, ht, hs⟩ hu
    obtain ⟨δ, hd, h⟩ := hu ε he
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hd)).exists
    exact (hs n).not_gt (h _ (hm n).1 _ (hm n).2 hn)

abbrev SeparatedOutputsCriterion := proposition_3_23

theorem example_3_24 : UniformContinuous Real.sin := by
  rw [Metric.uniformContinuous_iff]
  intro ε he
  refine ⟨ε, he, fun x y h => ?_⟩
  rw [Real.dist_eq] at h ⊢
  exact (Real.abs_sin_sub_sin_le x y).trans_lt h

abbrev SineUniformContinuity := example_3_24

theorem example_3_25 :
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |x ^ 2 - y ^ 2| ≤ 2 * |x - y|) ∧
    UniformContinuousOn (fun x : ℝ => x ^ 2) (Icc 0 1) := by
  have h (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      |x ^ 2 - y ^ 2| ≤ 2 * |x - y| := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hx.1 hy.1)]
    exact mul_le_mul_of_nonneg_right (by linarith [hx.2, hy.2]) (abs_nonneg _)
  refine ⟨h, (definition_3_22 _ _).mpr fun ε he => ⟨ε / 2, by positivity, ?_⟩⟩
  exact fun x hx y hy hd => (h x hx y hy).trans_lt (by linarith)

abbrev UnitSquareUniformEstimate := example_3_25

theorem p031_l44 (h : TwoSidedBounds A) : UniformContinuousOn (fun x => x ^ 2) A := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := h
  have hsq : Continuous (fun x : ℝ => x ^ 2) := continuous_id.pow 2
  exact (isCompact_Icc.uniformContinuousOn_of_continuous
    (hsq.continuousOn (s := Icc a b))).mono (fun _ hx => ⟨ha hx, hb hx⟩)

abbrev SquareUniformOnBoundedSets := @p031_l44

theorem p032_l06 (n : ℕ) :
    |counting n - (counting n + reciprocal n)| = reciprocal n ∧
    |counting n ^ 2 - (counting n + reciprocal n) ^ 2| = 2 + reciprocal n ^ 2 := by
  have hp : 0 < counting n := zero_lt_one.trans_le (one_le_counting _)
  have h : counting n * reciprocal n = 1 := by
    rw [reciprocal, one_div, mul_inv_cancel₀ hp.ne']
  constructor
  · rw [show counting n - (counting n + reciprocal n) = -reciprocal n by ring,
      abs_neg, abs_of_pos (reciprocal_pos n)]
  · rw [abs_of_nonpos (by nlinarith [sq_nonneg (reciprocal n)] :
      counting n ^ 2 - (counting n + reciprocal n) ^ 2 ≤ 0)]
    nlinarith

abbrev SquareSeparationFormula := p032_l06

theorem example_3_26 : Continuous (fun x : ℝ => x ^ 2) ∧
    ¬ UniformContinuous (fun x : ℝ => x ^ 2) ∧ ¬ BoundedOnDomain (fun x => x ^ 2) univ := by
  refine ⟨continuous_id.pow 2, ?_, example_2_20.2.2.1⟩
  rw [← uniformContinuousOn_univ, proposition_3_23]
  refine ⟨2, by norm_num, counting, fun n => counting n + reciprocal n,
    fun _ => ⟨mem_univ _, mem_univ _⟩, ?_, fun n => ?_⟩
  · exact reciprocal_tendsto.congr' (Eventually.of_forall fun n => (p032_l06 n).1.symm)
  · rw [(p032_l06 n).2]
    exact le_add_of_nonneg_right (sq_nonneg _)

abbrev SquareNotUniformGlobally := example_3_26

theorem p032_l25 {δ : ℝ → ℝ} (h : radii (fun x => x ^ 2) univ ε δ) :
    Tendsto δ atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [eventually_gt_atTop (ε / η)] with c hc
  obtain ⟨hd, hs⟩ := h c (mem_univ _)
  rw [Real.dist_eq, sub_zero, abs_of_pos hd]
  by_contra! hn
  have hu := hs (c + η / 2) (mem_univ _) (by
    rw [add_sub_cancel_left, abs_of_pos (by positivity : 0 < η / 2)]
    linarith)
  nlinarith [(div_lt_iff₀ hη).mp hc, (abs_lt.mp hu).2, sq_nonneg η]

abbrev SquareRadiiShrinkAtInfinity := @p032_l25

lemma gap_zero {u v : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun i => |u i - v i|) atTop (𝓝 0) := by
  simpa [Real.dist_eq] using hu.dist hv

theorem p032_l34 (n : ℕ) :
    |1 / reciprocal n - 1 / tailReciprocal n| = 1 := by
  rw [tailReciprocal, p017_l74.1, p017_l74.1]
  simp only [counting, Nat.cast_add, Nat.cast_one]
  rw [show (n : ℝ) + 1 - (n + 1 + 1) = -1 by ring, abs_neg, abs_one]

abbrev ReciprocalSeparationFormula := p032_l34

theorem example_3_27 :
    ContinuousOn (fun x : ℝ => 1 / x) (Ioc 0 1) ∧
    ¬ UniformContinuousOn (fun x : ℝ => 1 / x) (Ioc 0 1) ∧
    ¬ BoundedOnDomain (fun x => 1 / x) (Ioc 0 1) := by
  refine ⟨example_3_20.1.mono (fun _ hx => hx.1.ne'), ?_, example_2_20.1⟩
  exact (proposition_3_23 _ _).mpr ⟨1, zero_lt_one, reciprocal, tailReciprocal,
    fun n => ⟨⟨reciprocal_pos n, reciprocal_le_one n⟩, Ioo_subset_Ioc_self (p011_l39_corrected.1 n)⟩,
    gap_zero reciprocal_tendsto p011_l39_corrected.2.1, fun n => (p032_l34 n).ge⟩

abbrev ReciprocalNotUniformNearZero := example_3_27

theorem p032_l43 {δ : ℝ → ℝ} (he : 0 < ε)
    (h : radii (fun x => 1 / x) (Ioc 0 1) ε δ) : Tendsto δ (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  refine (nhdsGT_basis (0 : ℝ)).eventually_iff.mpr
    ⟨min 1 (min η (1 / ε)), by positivity, fun c hc => ?_⟩
  obtain ⟨hc, hu⟩ := hc
  obtain ⟨h1, hηc, hεc⟩ := (show c < 1 ∧ c < η ∧ c < 1 / ε by simpa only [lt_min_iff] using hu)
  obtain ⟨hd, hs⟩ := h c ⟨hc, h1.le⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hd]
  by_contra! hn
  have hh := hs (c / 2) ⟨by linarith, by linarith⟩ (abs_lt.mpr ⟨by linarith, by linarith⟩)
  rw [show 1 / (c / 2) - 1 / c = 1 / c by field_simp <;> ring,
    abs_of_pos (by positivity : 0 < 1 / c)] at hh
  exact ((one_div_lt hc he).mp hh).not_ge hεc.le

abbrev ReciprocalRadiiShrinkAtZero := @p032_l43

lemma sample_unit {θ : ℝ} (ht : 0 ≤ θ) (n : ℕ) : sample θ n ∈ Ioc (0 : ℝ) 1 := by
  have h : 1 ≤ phase θ n := by
    unfold phase
    nlinarith [Real.two_le_pi, one_le_counting n]
  have hp := zero_lt_one.trans_le h
  exact ⟨one_div_pos.mpr hp, (div_le_iff₀ hp).mpr (by simpa using h)⟩

theorem example_3_28 : ContinuousOn wave (Ioc 0 1) ∧ BoundedOnDomain wave (Ioc 0 1) ∧
    ¬ UniformContinuousOn wave (Ioc 0 1) := by
  refine ⟨example_3_20.2.mono (fun _ hx => hx.1.ne'),
    ⟨1, zero_le_one, fun _ _ => Real.abs_sin_le_one _⟩, (proposition_3_23 _ _).mpr ?_⟩
  refine ⟨1, zero_lt_one, sample 0, sample (π / 2),
    fun n => ⟨sample_unit le_rfl n, sample_unit (by positivity) n⟩,
    gap_zero ((sample_tendsto _).mono_right nhdsWithin_le_nhds)
      ((sample_tendsto _).mono_right nhdsWithin_le_nhds), fun n => ?_⟩
  simp [wave_sample]

abbrev BoundedNonuniformWave := example_3_28

end Hunter.AnIntroductionToRealAnalysis.Chapter03
