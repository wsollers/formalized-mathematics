import Bruckner.ElementaryRealAnalysis.Chapter06.UniformBounds
import Mathlib.Topology.Algebra.Order.Field

/-! Whole-interval obstructions for Exercises 6.4.6, 6.9.3 and 6.9.4. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set Filter Chapter04
open scoped Topology

theorem exercise_6_4_6_counterexample :
    ∃ (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ),
      (∀ n : ℕ, 0 < n → ContinuousOn (F n) (Icc (0 : ℝ) 1)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n : ℕ => F (n + 1) x) atTop (𝓝 (f x))) ∧
      ¬ ContinuousOn f (Icc (0 : ℝ) 1) ∧ ¬ GloballyBoundedOn f (Icc (0 : ℝ) 1) := by
  let F := fun (n : ℕ) (x : ℝ) => x / (x * x + 1 / (n : ℝ))
  have hu : ¬ GloballyBoundedOn (fun x : ℝ => x⁻¹) (Icc 0 1) := by
    rintro ⟨M, hM⟩
    obtain ⟨k, hk⟩ := exists_nat_gt M
    have hp : 0 < (k : ℝ) + 1 := Nat.cast_add_one_pos k
    have hx : 1 / ((k : ℝ) + 1) ∈ Icc (0 : ℝ) 1 :=
      ⟨(one_div_pos.mpr hp).le, (div_le_one hp).mpr (le_add_of_nonneg_left (Nat.cast_nonneg k))⟩
    have hb : |(1 / ((k : ℝ) + 1))⁻¹| ≤ M := hM _ hx
    rw [one_div, inv_inv, abs_of_pos hp] at hb
    exact (hk.trans (lt_add_one _)).not_ge hb
  refine ⟨F, fun x => x⁻¹, ?_, ?_, fun hc => hu (p383_l21 hc), hu⟩
  · intro n hn
    have hd : Continuous (fun x : ℝ => x * x + 1 / (n : ℝ)) :=
      (continuous_id.mul continuous_id).add continuous_const
    have hp (x : ℝ) : 0 < x * x + 1 / (n : ℝ) :=
      add_pos_of_nonneg_of_pos (mul_self_nonneg x) (one_div_pos.mpr (Nat.cast_pos.mpr hn))
    exact (continuous_id.div hd fun x => (hp x).ne').continuousOn
  · intro x _
    by_cases hx : x = 0
    · subst x
      simpa [F] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    have ht : Tendsto (fun n : ℕ => 1 / (↑(n + 1) : ℝ)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr tendsto_one_div_atTop_nhds_zero_nat
    have hd : Tendsto (fun n : ℕ => x * x + 1 / (↑(n + 1) : ℝ)) atTop (𝓝 (x * x)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := x * x)).add ht
    have h := (tendsto_const_nhds (x := x)).div hd (mul_ne_zero hx hx)
    rw [div_mul_cancel_right₀ hx x] at h
    exact h

abbrev PointwiseLimitCanBeDiscontinuousAndUnbounded := exercise_6_4_6_counterexample

/- Each valley vanishes at `1/n` but grows without bound at every fixed point,
including zero. Its shifted reciprocal is a moving peak of height one. -/
private noncomputable def movingValley (n : ℕ) (x : ℝ) : ℝ :=
  (n : ℝ) * |(n : ℝ) * x - 1|

private theorem movingValleyContinuous (n : ℕ) : Continuous (movingValley n) := by
  unfold movingValley
  exact continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const).abs

private theorem movingValleyLimit (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => movingValley (n + 1) x) atTop atTop := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  apply (tendsto_add_atTop_iff_nat (f := fun n => movingValley n x) 1).mpr
  rcases hx.eq_or_lt with he | hp
  · subst x
    simpa [movingValley] using ht
  refine tendsto_atTop_mono' atTop ?_ ht
  filter_upwards [(ht.atTop_mul_const hp).eventually (eventually_ge_atTop (1 + 1 : ℝ))] with n hn
  have h : 1 ≤ (n : ℝ) * x - 1 := le_sub_iff_add_le.mpr hn
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (h.trans (le_abs_self _))

private theorem movingValleyZero (N : ℕ) :
    ∃ x ∈ Icc (0 : ℝ) 1, movingValley (N + 1) x = 0 := by
  have hp : 0 < (↑(N + 1) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  have h1 : 1 ≤ (↑(N + 1) : ℝ) := by
    rw [Nat.cast_add_one]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  refine ⟨1 / (↑(N + 1) : ℝ), ⟨(one_div_pos.mpr hp).le, (div_le_one hp).mpr h1⟩, ?_⟩
  rw [movingValley, mul_one_div_cancel hp.ne', sub_self, abs_zero, mul_zero]

theorem exercise_6_9_3_counterexample :
    ∃ F : ℕ → ℝ → ℝ,
      (∀ n : ℕ, 0 < n → ContinuousOn (F n) (Icc (0 : ℝ) 1)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n : ℕ => F (n + 1) x) atTop (𝓝 0)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ x ∈ Icc (0 : ℝ) 1, ε ≤ |F n x| := by
  let F := fun (n : ℕ) (x : ℝ) => (movingValley n x + 1)⁻¹
  refine ⟨F, ?_, ?_, 1, zero_lt_one, ?_⟩
  · intro n _
    have hp (x : ℝ) : 0 < movingValley n x + 1 :=
      add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) zero_lt_one
    have hc : Continuous (fun x => movingValley n x + 1) :=
      (movingValleyContinuous n).add continuous_const
    exact (hc.inv₀ fun x => (hp x).ne').continuousOn
  · intro x hx
    have ht : Tendsto (fun n : ℕ => movingValley (n + 1) x + 1) atTop atTop :=
      tendsto_atTop_mono (fun _ => (lt_add_one _).le) (movingValleyLimit x hx.1)
    exact ht.inv_tendsto_atTop
  · intro N
    obtain ⟨x, hx, hzero⟩ := movingValleyZero N
    refine ⟨N + 1, Nat.le_succ N, x, hx, ?_⟩
    simp [F, hzero]

abbrev NullSequenceCanKeepFullHeightPeaks := exercise_6_9_3_counterexample

theorem exercise_6_9_4_counterexample :
    ∃ F : ℕ → ℝ → ℝ,
      (∀ n : ℕ, 0 < n → ContinuousOn (F n) (Icc (0 : ℝ) 1)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n : ℕ => F (n + 1) x) atTop atTop) ∧
      ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ x ∈ Icc (0 : ℝ) 1, F n x ≤ M := by
  refine ⟨movingValley, fun n _ => (movingValleyContinuous n).continuousOn,
    fun x hx => movingValleyLimit x hx.1, 1, zero_lt_one, ?_⟩
  intro N
  obtain ⟨x, hx, hzero⟩ := movingValleyZero N
  exact ⟨N + 1, Nat.le_succ N, x, hx, hzero.le.trans zero_le_one⟩

abbrev PointwiseDivergenceCanKeepMovingZeros := exercise_6_9_4_counterexample

end Bruckner.ElementaryRealAnalysis.Chapter06
