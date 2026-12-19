import Hunter.AnIntroductionToRealAnalysis.Chapter01.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Cauchy

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter01

open Filter Set Topology

theorem definition_1_9 (u : ℕ → ℝ) :
    CauchySeq u ↔ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧
      ∀ m n : ℕ, N < m + 1 → N < n + 1 → |u m - u n| < ε := by
  rw [Metric.cauchySeq_iff]
  simp only [Real.dist_eq]
  constructor
  · intro h ε hε
    obtain ⟨k, hk⟩ := h ε hε
    exact ⟨k + 1, Nat.succ_pos k, fun m n hm hn => hk m (by omega) n (by omega)⟩
  · intro h ε hε
    obtain ⟨k, _, hk⟩ := h ε hε
    exact ⟨k, fun m hm n hn => hk m n (by omega) (by omega)⟩

abbrev TailOscillation := definition_1_9

theorem theorem_1_10 (u : ℕ → ℝ) :
    (∃ a, Tendsto u atTop (𝓝 a)) ↔ CauchySeq u :=
  ⟨fun ⟨_, h⟩ => h.cauchySeq, cauchySeq_tendsto_of_complete⟩

abbrev RealCauchyCriterion := theorem_1_10

theorem example_1_11 {u : ℕ → ℚ}
    (h : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (Real.sqrt 2))) :
    CauchySeq u ∧ ¬ ∃ q : ℚ, Tendsto u atTop (𝓝 q) := by
  constructor
  · simpa only [Metric.cauchySeq_iff, Rat.dist_cast] using h.cauchySeq
  · rintro ⟨q, hq⟩
    have h' : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (q : ℝ)) :=
      (Rat.continuous_coe_real.tendsto q).comp hq
    exact irrational_sqrt_two.ne_rat q (tendsto_nhds_unique h h')

abbrev RationalLimitObstruction := @example_1_11

theorem p007_l14 : CompleteSpace ℝ ∧ ¬ CompleteSpace ℚ := by
  refine ⟨inferInstance, fun h => ?_⟩
  letI : CompleteSpace ℚ := h
  obtain ⟨u, _, _, hu⟩ := Real.exists_seq_rat_strictMono_tendsto (Real.sqrt 2)
  obtain ⟨hc, hn⟩ := example_1_11 (u := u) hu
  exact hn (cauchySeq_tendsto_of_complete hc)

abbrev MetricCompletenessContrast := p007_l14

lemma counting_tendsto : Tendsto counting atTop atTop :=
  tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
    (tendsto_natCast_atTop_atTop (R := ℝ))

lemma reciprocal_tendsto : Tendsto reciprocal atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

end Hunter.AnIntroductionToRealAnalysis.Chapter01
