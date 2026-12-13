import Bruckner.ElementaryRealAnalysis.Chapter09.BaireContinuity
import Bruckner.ElementaryRealAnalysis.Chapter09.PointwiseExamplesSeries
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformCauchy
import Mathlib.Topology.Algebra.Order.Field

/-! §9.3. The sequence of positive powers starts with `x`. Rates and
supremum estimates use the actual exponent, not the shifted sequence index. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Filter
open scoped Topology

theorem p569_l38 :
    (∃ (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ), (∀ n, ContinuousOn (F n) (Icc 0 1)) ∧
      PointwiseLimitOn F f (Icc 0 1) ∧ ¬ ContinuousOn f (Icc 0 1) ∧
      ¬ UniformLimitOn F f (Icc 0 1)) ∧
    ∀ (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (D : Set ℝ), ∀ x ∈ D,
      (∀ n, ContinuousOn (F n) D) → UniformLimitOn F f D →
        (∀ n, Tendsto (F n) (𝓝[D \ {x}] x) (𝓝 (F n x))) ∧
        Tendsto (fun n => F n x) atTop (𝓝 (f x)) ∧
        Tendsto f (𝓝[D \ {x}] x) (𝓝 (f x)) := by
  refine ⟨p608_l20, ?_⟩
  intro F f D x hx hc hu
  have hp := (p565_l31.1 F f D) hu
  exact ⟨(p565_l35 hx hc hp).1, hp x hx,
    continuousWithinAt_sdiff_self.mpr (p608_l23 hc hu x hx)⟩

abbrev UniformApproximationAllowsContinuityLimitInterchange := p569_l38

theorem p569_l42 :
    Tendsto (fun x : ℝ => limUnder atTop (fun n : ℕ => x ^ (n + 1)))
      (𝓝[<] 1) (𝓝 0) ∧
    Tendsto (fun n : ℕ => limUnder (𝓝[<] (1 : ℝ)) (fun x => x ^ (n + 1)))
      atTop (𝓝 1) ∧ (0 : ℝ) ≠ 1 := by
  refine ⟨tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr ?_, zero_ne_one⟩
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from zero_lt_one)] with x hx
    have ht := example_9_4.2.1 x ⟨hx.1.le, hx.2.le⟩
    rw [show PowerEndpointLimit x = 0 from if_neg hx.2.ne] at ht
    exact ht.limUnder_eq.symm
  · intro n
    have ht : Tendsto (fun x : ℝ => x ^ (n + 1)) (𝓝[<] 1) (𝓝 1) := by
      simpa only [one_pow] using
        ((continuous_pow (n + 1) : Continuous (fun x : ℝ => x ^ (n + 1))).tendsto 1).mono_left
          (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    exact ht.limUnder_eq.symm

abbrev PowerLimitsAtOneInOppositeOrders := p569_l42

theorem example_9_8 :
    PointwiseLimitOn (fun n x => x ^ (n + 1)) (fun _ => 0) (Ico 0 1) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ∀ n : ℕ,
        |x| ^ n < ε ↔ Real.log ε / Real.log x < (n : ℝ) := by
  constructor
  · intro x hx
    have h := example_9_4.2.1 x ⟨hx.1, hx.2.le⟩
    rwa [show PowerEndpointLimit x = 0 from if_neg hx.2.ne] at h
  · intro x hx ε hε n
    rw [abs_of_pos hx.1, ← Real.log_lt_log_iff (pow_pos hx.1 n) hε, Real.log_pow,
      div_lt_iff_of_neg (Real.log_neg hx.1 hx.2)]

abbrev PointwisePowerDecayAndExactLogThreshold := example_9_8

theorem p569_l60 {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    Tendsto (fun x => Real.log ε / Real.log x) (𝓝[>] 0) (𝓝 0) ∧
      StrictMonoOn (fun x => Real.log ε / Real.log x) (Ioo 0 1) := by
  refine ⟨Real.tendsto_log_nhdsGT_zero.const_div_atBot _, ?_⟩
  intro x hx y hy hxy
  have hi := one_div_lt_one_div_of_neg_of_lt (Real.log_neg hy.1 hy.2)
    (Real.log_lt_log hx.1 hxy)
  simpa only [← mul_div_assoc, mul_one] using
    mul_lt_mul_of_neg_left hi (Real.log_neg hε hε')

abbrev LogarithmicCutoffIncreasesFromZero := @p569_l60

/-- Equation (2) cannot hold for every positive tolerance: take `ε = 1`. -/
theorem p569_l64_counterexample :
    ¬ Tendsto (fun x => Real.log 1 / Real.log x) (𝓝[<] 1) atTop := by
  simpa only [Real.log_one, zero_div] using
    (not_tendsto_const_atTop (0 : ℝ) (𝓝[<] (1 : ℝ)))

abbrev UnitToleranceDoesNotGiveInfiniteCutoff := p569_l64_counterexample

theorem p569_l64_corrected {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    Tendsto (fun x => Real.log ε / Real.log x) (𝓝[<] 1) atTop := by
  have ht : Tendsto Real.log (𝓝[<] 1) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from zero_lt_one)] with x hx
      exact Real.log_neg hx.1 hx.2
  simpa only [div_eq_mul_inv, Pi.inv_apply] using
    ht.inv_tendsto_nhdsLT_zero.const_mul_atBot_of_neg (Real.log_neg hε hε')

abbrev SubunitToleranceCutoffDivergesAtOne := @p569_l64_corrected

theorem p570_l24 (n : ℕ) :
    ∃ x ∈ Ioo (0 : ℝ) 1, 1 / 10 ≤ |x ^ n| := by
  have hp : (0 : ℝ) < 1 / 10 := by norm_num
  have ht := p569_l64_corrected hp (by norm_num)
  obtain ⟨x, hx, hn⟩ := ((show ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Ioo (0 : ℝ) 1 from
    Ioo_mem_nhdsLT zero_lt_one).and (ht.eventually_ge_atTop (n : ℝ))).exists
  refine ⟨x, hx, ?_⟩
  rw [abs_pow]
  exact not_lt.mp (fun h => hn.not_gt ((example_9_8.2 x hx _ hp n).mp h))

abbrev EveryPowerMissesTheTenthToleranceSomewhere := p570_l24

theorem p570_l27 :
    PointwiseLimitOn (fun n x => x ^ (n + 1)) (fun _ => 0) (Ioo 0 1) ∧
      ¬ UniformLimitOn (fun n x => x ^ (n + 1)) (fun _ => 0) (Ioo 0 1) := by
  refine ⟨fun x hx => example_9_8.1 x ⟨hx.1.le, hx.2⟩, fun h => ?_⟩
  obtain ⟨N, hN⟩ := (definition_9_9_iff ..).mp h (1 / 10) (by norm_num)
  obtain ⟨x, hx, hb⟩ := p570_l24 (N + 1)
  exact hb.not_gt (by simpa only [sub_zero] using hN N le_rfl x hx)

abbrev PointwiseButNotUniformPowersOnOpenUnitInterval := p570_l27

/-- The historical discussion concerns series with continuous terms, not
just integrable terms. Use the successive differences of the tents of §9.2. -/
theorem p571_l15 :
    (∀ k, ContinuousOn (TelescopingTerms MovingTent k) (Icc 0 1)) ∧
      PointwiseSeriesOn (TelescopingTerms MovingTent) (fun _ => 0) (Icc 0 1) ∧
      Chapter08.HasRiemannIntegral (fun _ => 0) 0 1 0 ∧
      ∃ A : ℕ → ℝ,
        (∀ k, Chapter08.HasRiemannIntegral (TelescopingTerms MovingTent k) 0 1 (A k)) ∧
        Chapter03.OrderedSum A 1 ∧ ¬ Chapter03.OrderedSum A 0 := by
  refine ⟨?_, p562_l35_interchange⟩
  intro k
  cases k with
  | zero => exact example_9_6.1 0
  | succ j => exact (example_9_6.1 (j + 1)).sub (example_9_6.1 j)

abbrev ContinuousSeriesCanFailTermwiseIntegration := p571_l15

theorem p571_l16 :
    ∃ (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ), (∀ n, ContinuousOn (F n) (Icc 0 1)) ∧
      PointwiseSeriesOn F f (Icc 0 1) ∧ ¬ ContinuousOn f (Icc 0 1) ∧
      ¬ UniformSeriesOn F f (Icc 0 1) := by
  obtain ⟨hc, hp, hd⟩ := p562_l27
  let F := TelescopingTerms (fun n x => x ^ (n + 1))
  refine ⟨F, PowerEndpointLimit, hc, hp, hd, fun hu =>
    hd (p608_l23 (G := FunctionPartialSum F) ?_ hu)⟩
  exact fun n => continuousOn_finsetSum (f := F) (Finset.range n) (fun k _ => hc k)

abbrev ContinuousSeriesCanHaveADiscontinuousSum := p571_l16

theorem p571_l19 :
    PointwiseLimitOn (fun n x => x ^ (n + 1)) PowerEndpointLimit (Icc 0 1) ∧
      ¬ UniformLimitOn (fun n x => x ^ (n + 1)) PowerEndpointLimit (Icc 0 1) :=
  ⟨example_9_4.2.1, p565_l31.2⟩

abbrev EndpointIncludedPowersAreStillNotUniform := p571_l19

theorem p571_l23 {η x : ℝ} (hx : x ∈ Ico 0 η) {n : ℕ} (hn : n ≠ 0) :
    0 ≤ x ^ n ∧ x ^ n < η ^ n :=
  ⟨pow_nonneg hx.1 n, pow_lt_pow_left₀ hx.2 hx.1 hn⟩

abbrev PositivePowersStrictlyBelowRightEndpointBound := @p571_l23

theorem example_9_10 {η : ℝ} (hη : 0 < η) (hη' : η < 1) :
    UniformLimitOn (fun n x => x ^ (n + 1)) (fun _ => 0) (Icc 0 η) := by
  refine (definition_9_9_iff ..).mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((example_9_8.1 η ⟨hη.le, hη'⟩).eventually (gt_mem_nhds hε))
  refine ⟨N, fun n hn x hx => ?_⟩
  rw [sub_zero, abs_of_nonneg (pow_nonneg hx.1 _)]
  exact (pow_le_pow_left₀ hx.1 hx.2 (n + 1)).trans_lt (hN n hn)

abbrev UniformPowerDecayBelowOneByEndpointEstimate := @example_9_10

private theorem powerDifference {η : ℝ} (hη' : η < 1) {m n : ℕ} (hmn : m ≤ n)
    {x : ℝ} (hx : x ∈ Icc 0 η) : |x ^ n - x ^ m| ≤ η ^ m := by
  have h := pow_le_pow_of_le_one hx.1 (hx.2.trans hη'.le) hmn
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
  exact (sub_le_self _ (pow_nonneg hx.1 n)).trans (pow_le_pow_left₀ hx.1 hx.2 m)

theorem p573_l21 {η : ℝ} (hη : 0 < η) (hη' : η < 1) {m n : ℕ} (hmn : m ≤ n) :
    sSup ((fun x => |x ^ n - x ^ m|) '' Icc (0 : ℝ) η) ≤ η ^ m := by
  refine csSup_le ((nonempty_Icc.mpr hη.le).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact powerDifference hη' hmn hx

abbrev SupremumPowerDifferenceBound := @p573_l21

theorem p574_l04 {η ε : ℝ} (hη : 0 < η) (hη' : η < 1) (hε : 0 < ε)
    {N : ℕ} (hN : Real.log ε / Real.log η < (N : ℝ)) {m n : ℕ}
    (hm : N ≤ m) (hn : m ≤ n) {x : ℝ} (hx : x ∈ Icc 0 η) :
    |x ^ n - x ^ m| ≤ η ^ m ∧ η ^ m < ε := by
  have he := (example_9_8.2 η ⟨hη, hη'⟩ ε hε N).mpr hN
  rw [abs_of_pos hη] at he
  exact ⟨powerDifference hη' hn hx, (pow_le_pow_of_le_one hη.le hη'.le hm).trans_lt he⟩

abbrev LogCutoffControlsAllPowerDifferences := @p574_l04

theorem example_9_13 {η : ℝ} (hη : 0 < η) (hη' : η < 1) :
    UniformlyCauchyOn (fun n x => x ^ (n + 1)) (Icc 0 η) ∧
      UniformLimitOn (fun n x => x ^ (n + 1)) (fun _ => 0) (Icc 0 η) := by
  have hc : UniformlyCauchyOn (fun n x => x ^ (n + 1)) (Icc 0 η) := by
    refine (definition_9_11_iff ..).mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.log ε / Real.log η)
    refine ⟨N, fun m hm n hn x hx => ?_⟩
    rcases le_total n m with h | h
    · have hb := p574_l04 hη hη' hε hN (hn.trans (Nat.le_succ n)) (Nat.succ_le_succ h) hx
      exact hb.1.trans_lt hb.2
    · rw [abs_sub_comm]
      have hb := p574_l04 hη hη' hε hN (hm.trans (Nat.le_succ m)) (Nat.succ_le_succ h) hx
      exact hb.1.trans_lt hb.2
  obtain ⟨f, hf⟩ := (theorem_9_12 ..).mpr hc
  refine ⟨hc, TendstoUniformlyOn.congr_right hf ?_⟩
  intro x hx
  exact tendsto_nhds_unique (hf.tendsto_at hx) (example_9_8.1 x ⟨hx.1, hx.2.trans_lt hη'⟩)

abbrev UniformPowerDecayByCauchyCriterion := @example_9_13

end Bruckner.ElementaryRealAnalysis.Chapter09
