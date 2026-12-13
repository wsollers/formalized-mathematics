import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannProperties
import Bruckner.ElementaryRealAnalysis.Chapter08.StepBrackets
import Bruckner.ElementaryRealAnalysis.Chapter09.FunctionLimits
import Bruckner.ElementaryRealAnalysis.Chapter09.Introduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! §§9.5.1–9.5.2. The integral values are identified by the tagged-sum
bridge. The step bounds are shifted on the whole closed interval, including
partition nodes. Series are limits of their ordered partial sums. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Filter Chapter08
open Chapter05 (IsRealStepOn)
open scoped Topology

variable {F : ℕ → ℝ → ℝ} {f g : ℝ → ℝ} {a b : ℝ}

theorem p592_l38 (hf : RiemannIntegrable f a b) (hg : RiemannIntegrable g a b)
    {M : ℝ} (hM : ∀ x ∈ Icc a b, |f x - g x| ≤ M) :
    |(∫ x in a..b, f x) - (∫ x in a..b, g x)| ≤ (∫ x in a..b, |f x - g x|) ∧
      (∫ x in a..b, |f x - g x|) ≤ (b - a) * M := by
  have hsub : RiemannIntegrable (fun x => f x - g x) a b ∧
      (∫ x in a..b, f x - g x) = (∫ x in a..b, f x) - (∫ x in a..b, g x) := by
    simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using theorem_8_23 hf hg 1 (-1)
  obtain ⟨hi, hle⟩ := theorem_8_25 hsub.1
  rw [hsub.2] at hle
  refine ⟨hle, ?_⟩
  have hc : RiemannIntegrable (fun _ => M) a b := p533_l42 hf.choose_spec.1 continuousOn_const
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using theorem_8_24 hi hc hM

abbrev IntegralErrorBoundByUniformError := @p592_l38

theorem p592_l74 (hab : a < b) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    ∃ t ∈ Icc a b, (∀ x ∈ Icc a b, |f x - g x| ≤ |f t - g t|) ∧
      |(∫ x in a..b, f x) - (∫ x in a..b, g x)| ≤ (b - a) * |f t - g t| := by
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) (hf.sub hg).abs
  have hM (x : ℝ) (hx : x ∈ Icc a b) : |f x - g x| ≤ |f t - g t| :=
    isMaxOn_iff.mp hmax x hx
  obtain ⟨h₁, h₂⟩ := p592_l38 (p533_l42 hab hf) (p533_l42 hab hg) hM
  exact ⟨t, ht, hM, h₁.trans h₂⟩

abbrev IntegralErrorBoundByAttainedMaximum := @p592_l74

theorem p593_l43 (hab : a < b) (hF : ∀ n, RiemannIntegrable (F n) a b)
    (hf : RiemannIntegrable f a b) (hu : UniformLimitOn F f (Icc a b)) :
    Tendsto (fun n => ∫ x in a..b, F n x) atTop (𝓝 (∫ x in a..b, f x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hlen := sub_pos.mpr hab
  obtain ⟨N, hN⟩ := (definition_9_9_iff _ _ _).mp hu _ (div_pos (half_pos hε) hlen)
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  obtain ⟨h₁, h₂⟩ := p592_l38 (hF n) hf (fun x hx => (hN n hn x hx).le)
  rw [Real.dist_eq]
  rw [mul_div_cancel₀ _ hlen.ne'] at h₂
  exact (h₁.trans h₂).trans_lt (half_lt_self hε)

abbrev IntegrableUniformLimitInterchangesIntegral := @p593_l43

theorem theorem_9_26 (hab : a < b) (hc : ∀ n, ContinuousOn (F n) (Icc a b))
    (hu : UniformLimitOn F f (Icc a b)) :
    ContinuousOn f (Icc a b) ∧
      Tendsto (fun n => ∫ x in a..b, F n x) atTop (𝓝 (∫ x in a..b, f x)) := by
  have hf := hu.continuousOn (Eventually.of_forall hc).frequently
  exact ⟨hf, p593_l43 hab (fun n => p533_l42 hab (hc n)) (p533_l42 hab hf) hu⟩

abbrev UniformLimitOfContinuousFunctionsIntegratesTermwise := @theorem_9_26

private theorem integralPrefix (hab : a < b) (hF : ∀ n, RiemannIntegrable (F n) a b)
    (n : ℕ) : (∫ x in a..b, FunctionPartialSum F n x) =
      ∑ k ∈ Finset.range n, ∫ x in a..b, F k x :=
  (theorem_8_17_value (p560_l04 hab (F := F) (n := n) (fun k _ => hF k))).2.symm

theorem corollary_9_27 (hab : a < b) (hc : ∀ n, ContinuousOn (F n) (Icc a b))
    (hu : UniformSeriesOn F f (Icc a b)) :
    ContinuousOn f (Icc a b) ∧
      Chapter03.OrderedSum (fun k => ∫ x in a..b, F k x) (∫ x in a..b, f x) := by
  have hs (n : ℕ) : ContinuousOn (FunctionPartialSum F n) (Icc a b) :=
    p559_l13 fun k _ => hc k
  obtain ⟨hf, hlim⟩ := theorem_9_26 hab hs hu
  exact ⟨hf, hlim.congr' (Eventually.of_forall
    (integralPrefix hab (fun k => p533_l42 hab (hc k))))⟩

abbrev UniformContinuousSeriesIntegratesTermwise := @corollary_9_27

private theorem translateStep {D : Set ℝ} (hf : IsRealStepOn D f) (c : ℝ) :
    IsRealStepOn D (fun x => f x + c) := by
  constructor
  · exact (hf.1.image (fun y => y + c)).subset (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨f x, mem_image_of_mem f hx, rfl⟩)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨U, hu, hi, he⟩ := hf.2 _ (mem_image_of_mem f hx)
    exact ⟨U, hu, hi, by simpa only [add_left_inj] using he⟩

theorem p594_l21 (hab : a < b) (hF : ∀ n, RiemannIntegrable (F n) a b)
    (hu : UniformLimitOn F f (Icc a b)) (ε : ℝ) (hε : 0 < ε) :
    ∃ L U : ℝ → ℝ, IsRealStepOn (Icc a b) L ∧ IsRealStepOn (Icc a b) U ∧
      (∀ x ∈ Icc a b, L x < f x ∧ f x < U x) ∧
      ∃ I : ℝ, HasRiemannIntegral (fun x => U x - L x) a b I ∧ I < ε := by
  let δ := ε / (4 * (b - a))
  have hw := sub_pos.mpr hab
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hw)
  obtain ⟨N, hN⟩ := (definition_9_9_iff _ _ _).mp hu δ hδ
  obtain ⟨L, U, hL, hU, hLU, I, hI, hsmall⟩ :=
    exercise_8_6_4 (hF N) _ (half_pos hε)
  refine ⟨fun x => L x + -δ, fun x => U x + δ,
    translateStep hL (-δ), translateStep hU δ, ?_, I + ε / 2, ?_, by linarith⟩
  · intro x hx
    obtain ⟨hl, hr⟩ := hLU x hx
    obtain ⟨h₁, h₂⟩ := abs_lt.mp (hN N le_rfl x hx)
    constructor <;> linarith
  · have hc : RiemannIntegrable (fun _ => 2 * δ) a b := p533_l42 hab continuousOn_const
    have hi : RiemannIntegrable (fun x => U x - L x) a b := ⟨I, hI⟩
    obtain ⟨hr, he⟩ := theorem_8_23 hi hc 1 1
    simp only [one_mul, intervalIntegral.integral_const, smul_eq_mul] at hr he
    have hd : (b - a) * (2 * δ) = ε / 2 := by
      unfold δ
      field_simp
      <;> ring
    have hfun : (fun x => U x + δ - (L x + -δ)) = (fun x => U x - L x + 2 * δ) := by
      funext x
      ring
    rw [hfun]
    exact (riemannIntegral_iff hr).mpr (by rw [he, hd, (theorem_8_17_value hI).2])

abbrev ShiftedStepBoundsForUniformLimit := @p594_l21

theorem theorem_9_29 (hab : a < b) (hF : ∀ n, RiemannIntegrable (F n) a b)
    (hu : UniformLimitOn F f (Icc a b)) :
    RiemannIntegrable f a b ∧
      Tendsto (fun n => ∫ x in a..b, F n x) atTop (𝓝 (∫ x in a..b, f x)) := by
  have hf : RiemannIntegrable f a b := by
    apply exercise_8_6_5
    intro ε hε
    obtain ⟨L, U, hL, hU, hLU, hg⟩ := p594_l21 hab hF hu ε hε
    exact ⟨L, U, hL, hU, fun x hx => ⟨(hLU x hx).1.le, (hLU x hx).2.le⟩, hg⟩
  exact ⟨hf, p593_l43 hab hF hf hu⟩

abbrev UniformLimitPreservesTaggedIntegrabilityAndIntegral := @theorem_9_29

theorem p594_l16 (hab : a < b) (hF : ∀ n, RiemannIntegrable (F n) a b)
    (hu : UniformLimitOn F f (Icc a b)) :
    (∃ M : ℝ, ∀ x ∈ Icc a b, |f x| ≤ M) ∧
      Chapter06.IsNullSet {x ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) x} :=
  (theorem_8_17 hab).mp (theorem_9_29 hab hF hu).1

abbrev TaggedUniformLimitIsBoundedAndContinuousAlmostEverywhere := @p594_l16

theorem corollary_9_30 (hab : a < b) (hF : ∀ n, RiemannIntegrable (F n) a b)
    (hu : UniformSeriesOn F f (Icc a b)) :
    RiemannIntegrable f a b ∧
      Chapter03.OrderedSum (fun k => ∫ x in a..b, F k x) (∫ x in a..b, f x) := by
  have hs (n : ℕ) : RiemannIntegrable (FunctionPartialSum F n) a b :=
    ⟨_, p560_l04 hab (F := F) (n := n) (fun k _ => hF k)⟩
  obtain ⟨hf, hlim⟩ := theorem_9_29 hab hs hu
  exact ⟨hf, hlim.congr' (Eventually.of_forall (integralPrefix hab hF))⟩

abbrev UniformTaggedIntegrableSeriesIntegratesTermwise := @corollary_9_30

end Bruckner.ElementaryRealAnalysis.Chapter09
