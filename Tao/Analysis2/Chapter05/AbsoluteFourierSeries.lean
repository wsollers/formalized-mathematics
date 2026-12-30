import Tao.Analysis2.Chapter05.FourierTheorem
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Theorem 5.5.3 (PDF 121). Apply the argument of the M-test
to symmetric bands. The positive and negative frequencies in the
tail together contribute at most the corresponding absolute sum.
Completeness produces the uniform limit. Uniqueness of the mean
square limit identifies it with the original function. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Filter Topology Chapter01 Chapter03 Chapter04

variable {f : ℝ → ℂ}

theorem frequencyBandsExhaust : Tendsto frequencyBand atTop atTop := by
  apply tendsto_atTop.mpr
  intro s
  induction s using Finset.induction_on with
  | empty => exact .of_forall fun _ => Finset.empty_subset _
  | @insert n s _ ih =>
    filter_upwards [ih,eventually_ge_atTop n.natAbs] with M h hm
    exact Finset.insert_subset (inFrequencyBand.mpr (by omega)) h

theorem symmetricHasSum {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {a : ℤ → E} {L : E} (h : HasSum a L) :
    Tendsto (fun N => ∑ n ∈ frequencyBand N, a n) atTop (𝓝 L) :=
  h.comp frequencyBandsExhaust

theorem symmetricNonnegative {a : ℤ → ℝ} {L : ℝ} (ha : ∀ n, 0 ≤ a n)
    (h : Tendsto (fun N => ∑ n ∈ frequencyBand N, a n) atTop (𝓝 L)) : HasSum a L := by
  have hb : Summable a := by
    apply summable_of_sum_le (c := L) ha
    intro s
    apply ge_of_tendsto h
    filter_upwards [(tendsto_atTop.mp frequencyBandsExhaust s)] with n hn
    exact Finset.sum_le_sum_of_subset_of_nonneg hn fun i _ _ => ha i
  exact (tendsto_nhds_unique (symmetricHasSum hb.hasSum) h) ▸ hb.hasSum

def absoluteBandSum (f : ℝ → ℂ) (N : ℕ) :=
  ∑ n ∈ frequencyBand N, ‖FourierTransform f n‖

theorem p121_l31 (f : ℝ → ℂ) {N M : ℕ} (h : N ≤ M) :
    PeriodicDistance (partialFourierMap f M) (partialFourierMap f N) ≤
      absoluteBandSum f M - absoluteBandSum f N := by
  rw [p109_l35]
  change PeriodicSup (fourierSum M f - fourierSum N f) ≤ _
  apply periodicSupLe
  intro x
  rw [Pi.sub_apply,fourierSum,fourierSum,trigSumAt,trigSumAt,
    absoluteBandSum,absoluteBandSum,← Finset.sum_sdiff_eq_sub (bandMonotone h),
    ← Finset.sum_sdiff_eq_sub (bandMonotone h)]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro n _
  rw [norm_mul,character,definition_5_3_1,harmonic,imaginaryExp,normImaginaryExp,mul_one]

abbrev BilateralFourierTailBound := @p121_l31

theorem p121_l28 (hs : Summable (fun n => ‖FourierTransform f n‖)) :
    ∃ F : PeriodicMap, UniformLimitIn dist (fun N => fourierSum N f) (values F) := by
  have hc : CauchySeq (absoluteBandSum f) :=
    (symmetricHasSum hs.hasSum).cauchySeq
  have hu : CauchyIn PeriodicDistance (partialFourierMap f) := by
    intro ε hε
    obtain ⟨K,hK⟩ := Metric.cauchySeq_iff.mp hc ε hε
    have h (m n : ℕ) (hm : m ≥ K) (hn : n ≥ K) (he : m ≤ n) :
        PeriodicDistance (partialFourierMap f n) (partialFourierMap f m) < ε := by
      have ht := hK n hn m hm
      rw [Real.dist_eq] at ht
      exact (p121_l31 f he).trans_lt ((le_abs_self _).trans_lt ht)
    refine ⟨K,fun m hm n hn => ?_⟩
    rcases le_total n m with he|he
    · exact h n m hn hm he
    · rw [exercise_5_1_3.1.symm]
      exact h m n hm hn he
  obtain ⟨F,hF⟩ := exercise_5_1_3.2 _ hu
  refine ⟨F,(proposition_3_4_4 (distLaws ℂ) (fun n => (partialFourierMap f n).val) F.val).mp ?_⟩
  intro ε hε
  obtain ⟨N,_,hN⟩ := hF ε hε
  exact ⟨N+1,by omega,fun n hn => hN n (by omega)⟩

abbrev BilateralFourierMTest := @p121_l28

theorem p121_l44 (hf : ContinuousPeriodic f) {F : PeriodicMap}
    (ht : UniformLimitIn dist (fun N => fourierSum N f) (values F)) :
    F = asPeriodic hf := by
  have hm := exercise_5_2_6_a (partialFourierMap f) F ht
  exact proposition_1_1_20 exercise_5_2_4 hm (extendedFourierConvergence hf)

abbrev IdentifyFourierUniformLimit := @p121_l44

theorem theorem_5_5_3 (hf : ContinuousPeriodic f)
    (hs : Summable (fun n => ‖FourierTransform f n‖)) :
    UniformLimitIn dist (fun N => fourierSum N f) f := by
  obtain ⟨F,hF⟩ := p121_l28 hs
  rw [p121_l44 hf hF] at hF
  exact hF

abbrev AbsoluteFourierUniformConvergence := @theorem_5_5_3

theorem p121_l60 (hf : ContinuousPeriodic f)
    (hs : Summable (fun n => ‖FourierTransform f n‖)) :
    Tendsto (fun N => PeriodicSup (f-fourierSum N f)) atTop (𝓝 0) := by
  have ht := theorem_5_5_3 hf hs
  have hu : ConvergesIn PeriodicDistance 1 (partialFourierMap f) (asPeriodic hf) :=
    (proposition_3_4_4 (distLaws ℂ) (fun n => (partialFourierMap f n).val)
      (asPeriodic hf).val).mpr ht
  have hv := (p053_l03 exercise_5_1_3.1 ..).1.mp hu
  simp_rw [exercise_5_1_3.1.symm _ (asPeriodic hf),p109_l35] at hv
  exact hv

abbrev FourierUniformNormLimit := @p121_l60

end

end Tao.Analysis2.Chapter05
