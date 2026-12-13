import Bruckner.ElementaryRealAnalysis.Chapter05.ContinuityRelative
import Bruckner.ElementaryRealAnalysis.Chapter09.BaireContinuity
import Bruckner.ElementaryRealAnalysis.Chapter09.FunctionLimits
import Bruckner.ElementaryRealAnalysis.Chapter09.PointwiseExamples
import Mathlib.Topology.UniformSpace.Dini

/-! §9.4, PDF 586–589. All continuity is relative to the displayed set.
In the power sequence, index zero represents the first positive power. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Filter
open scoped Topology

variable {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {I : Set ℝ} {x a b : ℝ}

theorem p586_l07 :
    ∃ (G : ℕ → ℝ → ℝ) (g : ℝ → ℝ), (∀ n, ContinuousOn (G n) (Icc 0 1)) ∧
      PointwiseLimitOn G g (Icc 0 1) ∧ ¬ ContinuousOn g (Icc 0 1) ∧
      ¬ UniformLimitOn G g (Icc 0 1) :=
  p608_l20

abbrev PointwiseContinuityObstructionOnUnitInterval := p586_l07

theorem p586_l19 (f g : ℝ → ℝ) (y x : ℝ) :
    |f y - f x| ≤ |f y - g y| + |g y - g x| + |g x - f x| := by
  linarith only [abs_sub_le (f y) (g y) (f x), abs_sub_le (g y) (g x) (f x)]

abbrev ThreeStepContinuityBound := p586_l19

theorem p587_l06 (hu : UniformLimitOn F f I) (hx : x ∈ I)
    (hc : ∀ n, ContinuousWithinAt (F n) I x) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, (∀ n ≥ N, ∀ y ∈ I, |F n y - f y| < ε / 3) ∧
      (∀ y ∈ I, |f y - f x| < |F N y - F N x| + 2 / 3 * ε) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ I, |y - x| < δ → |F N y - F N x| < ε / 3) ∧
      |F N x - f x| < ε / 3 := by
  have hthird : 0 < ε / 3 := by positivity
  obtain ⟨N, hN⟩ := (definition_9_9_iff F f I).mp hu _ hthird
  refine ⟨N, hN, ?_, (Chapter05.definition_5_32 hx _).mp (hc N) _ hthird, hN N le_rfl x hx⟩
  intro y hy
  have h := p586_l19 f (F N) y x
  rw [abs_sub_comm (f y) (F N y)] at h
  linarith only [h, hN N le_rfl y hy, hN N le_rfl x hx]

abbrev OneApproximantForAllThreeContinuitySteps := @p587_l06

theorem theorem_9_22 {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {I : Set ℝ} {x : ℝ}
    (hu : UniformLimitOn F f I) (hx : x ∈ I) (hc : ∀ n, ContinuousWithinAt (F n) I x) :
    ContinuousWithinAt f I x := by
  apply (Chapter05.definition_5_32 hx f).mpr
  intro ε hε
  obtain ⟨N, _, hbound, ⟨δ, hδ, hclose⟩, _⟩ := p587_l06 hu hx hc hε
  refine ⟨δ, hδ, fun y hy hyx => ?_⟩
  linarith only [hbound y hy, hclose y hy hyx]

abbrev UniformLimitContinuousAtCommonContinuityPoint := @theorem_9_22

theorem theorem_9_22_on (hu : UniformLimitOn F f I) (hc : ∀ n, ContinuousOn (F n) I) :
    ContinuousOn f I :=
  p608_l23 hc hu

abbrev UniformLimitOfContinuousFunctionsOnInterval := @theorem_9_22_on

theorem p587_l14 (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (D : Set ℝ) :
    UniformSeriesOn F f D ↔ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ D,
      |(∑ k ∈ Finset.range n, F k y) - f y| < ε :=
  definition_9_9_iff (FunctionPartialSum F) f D

abbrev UniformSeriesByOneThresholdForPartialSums := p587_l14

theorem corollary_9_23 (hu : UniformSeriesOn F f I) (hc : ∀ n, ContinuousOn (F n) I) :
    ContinuousOn f I := by
  apply theorem_9_22_on (F := FunctionPartialSum F) hu
  intro n
  exact continuousOn_finsetSum (f := F) (Finset.range n) fun k _ => hc k

abbrev UniformlyConvergentSeriesOfContinuousFunctions := @corollary_9_23

theorem theorem_9_24 (hc : ∀ n, ContinuousOn (F n) (Icc a b))
    (hdec : ∀ y ∈ Icc a b, ∀ n, F (n + 1) y ≤ F n y)
    (hp : PointwiseLimitOn F f (Icc a b)) (hf : ContinuousOn f (Icc a b)) :
    UniformLimitOn F f (Icc a b) :=
  Antitone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc hc
    (fun y hy => antitone_nat_of_succ_le (hdec y hy)) hf hp

abbrev DiniForDecreasingSequencesOnClosedIntervals := @theorem_9_24

private theorem endpointJump {c : ℝ} (hc : c ≠ 0) :
    ¬ ContinuousWithinAt (fun t : ℝ => if t = 1 then c else 0) (Icc 0 1) 1 := by
  intro h
  haveI : (𝓝[Ico (0 : ℝ) 1] 1).NeBot := right_nhdsWithin_Ico_neBot zero_lt_one
  have ht : Tendsto (fun t : ℝ => if t = 1 then c else 0) (𝓝[Ico 0 1] 1) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hy => (if_neg hy.2.ne).symm)
  have he := tendsto_nhds_unique (h.mono Ico_subset_Icc_self).tendsto ht
  exact hc (by simpa using he)

theorem example_9_25 :
    let G : ℕ → ℝ → ℝ := fun n t => t ^ (n + 1)
    (∀ n, ContinuousOn (G n) (Icc 0 1)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Antitone (fun n => G n t)) ∧
      PointwiseLimitOn G PowerEndpointLimit (Icc 0 1) ∧
      ¬ ContinuousWithinAt PowerEndpointLimit (Icc 0 1) 1 ∧
      ¬ UniformLimitOn G PowerEndpointLimit (Icc 0 1) ∧
      ∀ d : ℝ, 0 < d → d < 1 → UniformLimitOn G (fun _ => 0) (Icc 0 d) := by
  intro G
  obtain ⟨hc, hp, hd⟩ := example_9_4
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Antitone (fun n => G n t) :=
    fun _ _ h => pow_le_pow_of_le_one ht.1 ht.2 (Nat.add_le_add_right h 1)
  refine ⟨hc, hm, hp, hd, fun hu => hd (theorem_9_22 hu (right_mem_Icc.mpr zero_le_one)
    (fun n => hc n 1 (right_mem_Icc.mpr zero_le_one))), ?_⟩
  intro d _ hd'
  refine theorem_9_24 (F := G) (fun n => continuousOn_pow (n + 1)) ?_ ?_ continuousOn_const
  · exact fun t ht n => hm t ⟨ht.1, ht.2.trans hd'.le⟩ (Nat.le_succ n)
  · intro t ht
    have h : t < 1 := ht.2.trans_lt hd'
    simpa only [PowerEndpointLimit, p563_l19, if_neg h.ne] using hp t ⟨ht.1, h.le⟩

abbrev UnitPowersFailUniformityOnlyAtRightEndpoint := example_9_25

theorem exercise_9_4_1 :
    ∃ G : ℕ → ℝ → ℝ, (∀ n, ¬ ContinuousWithinAt (G n) (Icc 0 1) 1) ∧
      UniformLimitOn G (fun _ => 0) (Icc 0 1) ∧
      ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Icc 0 1) := by
  let G (n : ℕ) (t : ℝ) := if t = 1 then 1 / ((n : ℝ) + 1) else 0
  refine ⟨G, fun n => endpointJump (c := 1 / ((n : ℝ) + 1)) (by positivity),
    (definition_9_9_iff _ _ _).mpr ?_,
    continuousOn_const⟩
  intro ε hε
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ht
  refine ⟨N, fun n hn t _ => ?_⟩
  by_cases h : t = 1
  · simp only [G, if_pos h, sub_zero, abs_of_pos (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)]
    exact hN n hn
  · simpa [G, h] using hε

abbrev ShrinkingDiscontinuitiesCanConvergeUniformly := exercise_9_4_1

theorem exercise_9_4_2 (n : ℕ) :
    (1 : ℝ) ^ (n + 1) = PowerEndpointLimit 1 ∧ ContinuousAt (fun t : ℝ => t ^ (n + 1)) 1 ∧
      ∀ δ : ℝ, 0 < δ → ∃ t ∈ Ico (0 : ℝ) 1, |t - 1| < δ ∧
        1 / 2 < |t ^ (n + 1) - PowerEndpointLimit t| := by
  refine ⟨by simp [PowerEndpointLimit, p563_l19], (continuous_pow (n + 1)).continuousAt, ?_⟩
  intro δ hδ
  haveI : (𝓝[Ico (0 : ℝ) 1] 1).NeBot := right_nhdsWithin_Ico_neBot zero_lt_one
  have ht : Tendsto (fun t : ℝ => t ^ (n + 1)) (𝓝[Ico 0 1] 1) (𝓝 1) := by
    have h : Continuous (fun t : ℝ => t ^ (n + 1)) := continuous_pow (n + 1)
    simpa using (h.continuousWithinAt (s := Ico 0 1) (x := 1)).tendsto
  have hclose : ∀ᶠ t in 𝓝[Ico (0 : ℝ) 1] 1, dist t 1 < δ :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (1 : ℝ) hδ)
  obtain ⟨t, htI, htδ, hlarge⟩ := (eventually_mem_nhdsWithin.and
    (hclose.and (ht.eventually (lt_mem_nhds (show (1 : ℝ) / 2 < 1 by norm_num))))).exists
  refine ⟨t, htI, by simpa only [Real.dist_eq] using htδ, ?_⟩
  rw [show PowerEndpointLimit t = 0 from if_neg htI.2.ne, sub_zero]
  exact lt_of_lt_of_le hlarge (le_abs_self _)

abbrev NoPowerApproximatesTheJumpEvenNearOne := exercise_9_4_2

theorem exercise_9_4_3 (hc : ∀ n, UniformContinuousOn (F n) (Ioo a b))
    (hu : UniformLimitOn F f (Ioo a b)) : UniformContinuousOn f (Ioo a b) :=
  TendstoUniformlyOn.uniformContinuousOn hu (Frequently.of_forall hc)

abbrev UniformLimitKeepsUniformContinuityOnOpenIntervals := @exercise_9_4_3

end Bruckner.ElementaryRealAnalysis.Chapter09
