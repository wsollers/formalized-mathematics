import Hunter.AnIntroductionToRealAnalysis.Chapter02.Limits
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Sign
import Mathlib.Topology.Algebra.Order.Field

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter02

open Filter Set Topology Chapter01
open scoped Real

abbrev p017_l47 := Real.sign
abbrev SignFunction := p017_l47

lemma sign_values : Real.sign 0 = 0 ∧ (∀ x : ℝ, 0 < x → Real.sign x = 1) ∧
    ∀ x : ℝ, x < 0 → Real.sign x = -1 :=
  ⟨Real.sign_zero, fun _ => Real.sign_of_pos, fun _ => Real.sign_of_neg⟩

abbrev nonzeroLine : Set ℝ := {0}ᶜ

lemma reciprocal_approach {A : Set ℝ} (h : ∀ i, reciprocal i ∈ A) :
    approachesIn A 0 reciprocal :=
  ⟨fun i => ⟨h i, (reciprocal_pos i).ne'⟩, reciprocal_tendsto⟩

lemma accumulation_of_sequence {A : Set ℝ} {c : ℝ} {u : ℕ → ℝ} (h : approachesIn A c u) :
    c ∈ derivedSet A :=
  (definition_1_29 _ _).mpr ⟨u, h⟩

lemma reciprocal_nonzero : approachesIn nonzeroLine 0 reciprocal :=
  reciprocal_approach fun i => (reciprocal_pos i).ne'

lemma zero_accumulation : (0 : ℝ) ∈ derivedSet nonzeroLine :=
  accumulation_of_sequence reciprocal_nonzero

lemma punctured_line : approach nonzeroLine 0 = 𝓝[≠] (0 : ℝ) := by
  simp [approach, nonzeroLine, sdiff_eq]

theorem p017_l64 :
    approachesIn univ 0 reciprocal ∧ approachesIn univ 0 (fun i => -reciprocal i) ∧
    Tendsto (Real.sign ∘ reciprocal) atTop (𝓝 1) ∧
    Tendsto (Real.sign ∘ fun i => -reciprocal i) atTop (𝓝 (-1)) := by
  refine ⟨reciprocal_approach (fun _ => mem_univ _),
    ⟨fun i => ⟨mem_univ _, (neg_lt_zero.mpr (reciprocal_pos i)).ne⟩, ?_⟩, ?_, ?_⟩
  · simpa only [neg_zero] using reciprocal_tendsto.neg
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun i =>
      (Real.sign_of_pos (reciprocal_pos i)).symm)
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun i =>
      (Real.sign_of_neg (neg_lt_zero.mpr (reciprocal_pos i))).symm)

abbrev OppositeSignSamples := p017_l64

theorem example_2_6 : ¬ ∃ L, Tendsto Real.sign (approach univ 0) (𝓝 L) := by
  obtain ⟨hp, hn, h1, h2⟩ := p017_l64
  exact corollary_2_5 (accumulation_of_sequence hp)
    (.inl ⟨_, _, 1, -1, hp, hn, h1, h2, by norm_num⟩)

abbrev SignJump := example_2_6

theorem p017_l74 :
    (∀ i, 1 / reciprocal i = counting i) ∧
    ¬ ∃ L, Tendsto (fun i => 1 / reciprocal i) atTop (𝓝 L) := by
  have he (i) : 1 / reciprocal i = counting i := by simp [reciprocal, one_div]
  refine ⟨he, ?_⟩
  rintro ⟨L, hL⟩
  exact not_tendsto_nhds_of_tendsto_atTop counting_tendsto L (by simpa only [he] using hL)

abbrev ReciprocalGrowthSamples := p017_l74

theorem example_2_7 : ¬ ∃ L, Tendsto (fun x => 1 / x) (approach nonzeroLine 0) (𝓝 L) :=
  corollary_2_5 zero_accumulation (.inr ⟨reciprocal, reciprocal_nonzero, p017_l74.2⟩)

abbrev ReciprocalNoRealLimit := example_2_7

def phase (θ : ℝ) (i : ℕ) := θ + (2 * π) * counting i
def sample (θ : ℝ) (i : ℕ) := 1 / phase θ i
def wave (x : ℝ) := Real.sin (1 / x)

lemma phase_tendsto (θ : ℝ) : Tendsto (phase θ) atTop atTop :=
  tendsto_atTop_add_const_left _ θ (counting_tendsto.const_mul_atTop
    (show 0 < 2 * π by positivity))

lemma sample_tendsto (θ : ℝ) : Tendsto (sample θ) atTop (𝓝[>] 0) := by
  unfold sample
  simpa only [Function.comp_def, one_div] using
    tendsto_inv_atTop_nhdsGT_zero.comp (phase_tendsto θ)

lemma wave_sample (θ : ℝ) (i : ℕ) : wave (sample θ i) = Real.sin θ := by
  have he : phase θ i = θ + ((i + 1 : ℕ) : ℝ) * (2 * π) := by
    rw [phase, counting, Nat.cast_add, Nat.cast_one, mul_comm (2 * π)]
  simp only [wave, sample, one_div, inv_inv, he, Real.sin_add_nat_mul_two_pi]

theorem p018_l04 {θ : ℝ} (hθ : 0 ≤ θ) :
    approachesIn nonzeroLine 0 (sample θ) ∧ Tendsto (wave ∘ sample θ) atTop (𝓝 (Real.sin θ)) := by
  have hp (i) : 0 < sample θ i := by
    have hi : 0 < counting i := zero_lt_one.trans_le (one_le_counting i)
    unfold sample phase
    positivity
  exact ⟨⟨fun i => ⟨(hp i).ne', (hp i).ne'⟩, (sample_tendsto θ).mono_right nhdsWithin_le_nhds⟩,
    tendsto_const_nhds.congr' (Eventually.of_forall fun i => (wave_sample θ i).symm)⟩

abbrev FixedPhaseSamples := @p018_l04

theorem example_2_8 : ¬ ∃ L, Tendsto wave (approach nonzeroLine 0) (𝓝 L) := by
  obtain ⟨hu, h0⟩ := p018_l04 (le_refl (0 : ℝ))
  obtain ⟨hv, h1⟩ := p018_l04 (show 0 ≤ π / 2 by positivity)
  rw [Real.sin_zero] at h0
  rw [Real.sin_pi_div_two] at h1
  exact corollary_2_5 zero_accumulation (.inl ⟨_, _, 0, 1, hu, hv, h0, h1, zero_ne_one⟩)

abbrev OscillatoryNoRealLimit := example_2_8

end Hunter.AnIntroductionToRealAnalysis.Chapter02
