import Bruckner.ElementaryRealAnalysis.Chapter09.UniformContinuityDini
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Topology.Sequences

/-! Exercises 9.4.11–12. Continuous convergence tests a full sequence of
points. To use it on a subsequence we fill every omitted index with the limit. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Filter
open scoped Topology

variable {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {I : Set ℝ} {a b : ℝ}

abbrev exercise_9_4_11_definition (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ x ∈ I, ∀ u : ℕ → ℝ, (∀ n, u n ∈ I) → Tendsto u atTop (𝓝 x) →
    Tendsto (fun n => F n (u n)) atTop (𝓝 (f x))

abbrev ContinuousConvergenceOn := exercise_9_4_11_definition

theorem exercise_9_4_11_uniform (hc : ∀ n, ContinuousOn (F n) I) (hu : UniformLimitOn F f I) :
    ContinuousConvergenceOn F f I := by
  intro x hx u huI ht
  exact TendstoUniformlyOn.tendsto_comp hu (theorem_9_22_on hu hc x hx)
    (tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall huI⟩)

abbrev UniformGivesContinuousConvergenceWithoutCompactness := @exercise_9_4_11_uniform

private theorem continuousSubsequence (h : ContinuousConvergenceOn F f I)
    {x : ℝ} (hx : x ∈ I) {u : ℕ → ℝ} (hu : ∀ k, u k ∈ I)
    (ht : Tendsto u atTop (𝓝 x)) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Tendsto (fun k => F (φ k) (u k)) atTop (𝓝 (f x)) := by
  let v := Function.extend φ u (fun _ => x)
  have hv (k : ℕ) : v (φ k) = u k := hφ.injective.extend_apply _ _ k
  have hout (n : ℕ) (hn : ¬ ∃ k, φ k = n) : v n = x := Function.extend_apply' _ _ _ hn
  have hmem (n : ℕ) : v n ∈ I := by
    by_cases hn : ∃ k, φ k = n
    · obtain ⟨k, rfl⟩ := hn
      rw [hv]
      exact hu k
    · rwa [hout n hn]
  have hvlim : Tendsto v atTop (𝓝 x) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨K, hK⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht ε hε)
    refine eventually_atTop.mpr ⟨φ K, fun n hn => ?_⟩
    by_cases he : ∃ k, φ k = n
    · obtain ⟨k, rfl⟩ := he
      rw [hv]
      exact hK k (hφ.le_iff_le.mp hn)
    · rwa [hout n he, dist_self]
  simpa only [Function.comp_def, hv] using (h x hx v hmem hvlim).comp hφ.tendsto_atTop

private theorem continuousCompact (hI : IsCompact I) (h : ContinuousConvergenceOn F f I) :
    UniformLimitOn F f I := by
  have hp : PointwiseLimitOn F f I :=
    fun x hx => h x hx (fun _ => x) (fun _ => hx) tendsto_const_nhds
  refine UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto ?_ hp
  apply (definition_9_11_iff F I).mpr
  intro ε hε
  by_contra! hbad
  choose m hm n hn y hy hsep using hbad
  obtain ⟨φ, hφ, hmφ⟩ := strictMono_subseq_of_id_le hm
  obtain ⟨ψ, hψ, hnψ⟩ := strictMono_subseq_of_id_le
    (u := n ∘ φ) (fun k => (hφ.id_le k).trans (hn (φ k)))
  obtain ⟨x, hx, σ, hσ, ht⟩ := hI.tendsto_subseq (x := y ∘ (φ ∘ ψ))
    (fun k => hy (φ (ψ k)))
  have hmem (k : ℕ) : (y ∘ (φ ∘ ψ) ∘ σ) k ∈ I := hy (φ (ψ (σ k)))
  have h₁ := continuousSubsequence h hx hmem ht ((hmφ.comp hψ).comp hσ)
  have h₂ := continuousSubsequence h hx hmem ht (hnψ.comp hσ)
  have hle : ε ≤ |f x - f x| := ge_of_tendsto (h₁.sub h₂).abs
    (Eventually.of_forall fun k => hsep (φ (ψ (σ k))))
  exact hε.not_ge (by simpa using hle)

theorem exercise_9_4_11 (hc : ∀ n, ContinuousOn (F n) (Icc a b)) :
    ContinuousConvergenceOn F f (Icc a b) ↔ UniformLimitOn F f (Icc a b) :=
  ⟨continuousCompact isCompact_Icc, exercise_9_4_11_uniform hc⟩

abbrev ContinuousConvergenceIffUniformOnClosedInterval := @exercise_9_4_11

private theorem scaledContinuous (n : ℕ) : ContinuousOn (ScaledPower n) (Icc 0 1) :=
  (continuousOn_pow (n + 1)).div_const ((n : ℝ) + 1)

theorem exercise_9_4_12_a : UniformLimitOn ScaledPower (fun _ => 0) (Icc 0 1) := by
  apply (definition_9_9_iff _ _ _).mpr
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn x hx => ?_⟩
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  rw [sub_zero, abs_of_nonneg (show 0 ≤ ScaledPower n x from
    div_nonneg (pow_nonneg hx.1 _) hpos.le)]
  have hden : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := add_le_add (Nat.cast_le.mpr hn) le_rfl
  exact (div_le_div₀ zero_le_one (pow_le_one₀ (n := n + 1) hx.1 hx.2)
    (by positivity) hden).trans_lt hN

abbrev ScaledPowersUniformByDirectEstimate := exercise_9_4_12_a

theorem exercise_9_4_12_b : UniformLimitOn ScaledPower (fun _ => 0) (Icc 0 1) := by
  refine theorem_9_24 scaledContinuous ?_ example_9_5.2.1 continuousOn_const
  intro x hx n
  have hden : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 1 :=
    add_le_add (Nat.cast_le.mpr (Nat.le_succ n)) le_rfl
  exact div_le_div₀ (pow_nonneg hx.1 (n + 1))
    (pow_le_pow_of_le_one hx.1 hx.2 (Nat.le_succ (n + 1))) (by positivity) hden

abbrev ScaledPowersUniformByDini := exercise_9_4_12_b

theorem exercise_9_4_12_c : UniformLimitOn ScaledPower (fun _ => 0) (Icc 0 1) := by
  refine exercise_9_4_6 scaledContinuous ?_ example_9_5.2.1 continuousOn_const
  intro n x hx y _ hxy
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1 hxy (n + 1)) (by positivity)

abbrev ScaledPowersUniformBySpatialMonotonicity := exercise_9_4_12_c

theorem exercise_9_4_12_d : UniformLimitOn ScaledPower (fun _ => 0) (Icc 0 1) := by
  apply (exercise_9_4_11 scaledContinuous).mp
  intro _ _ u hu _
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  exact tendsto_bdd_div_atTop_nhds_zero (f := fun n => u n ^ (n + 1))
    (Eventually.of_forall fun n => pow_nonneg (hu n).1 _)
    (Eventually.of_forall fun n => pow_le_one₀ (hu n).1 (hu n).2) ht

abbrev ScaledPowersUniformByContinuousConvergence := exercise_9_4_12_d

end Bruckner.ElementaryRealAnalysis.Chapter09
