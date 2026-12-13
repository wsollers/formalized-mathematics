import Bruckner.ElementaryRealAnalysis.Chapter03.ChallengeComparison
import Bruckner.ElementaryRealAnalysis.Chapter03.TrigonometricSums

/-! Exercises 3.12.6–7: trigonometric sums and second differences. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset Real
open scoped Topology
noncomputable section

abbrev p231_l32 (c : ℝ) (a b : ℕ → ℝ) (x s : ℝ) : Prop :=
  Tendsto (fun n => c / 2 + ∑ k ∈ range n,
    (a k * cos (((k : ℝ) + 1) * x) + b k * sin (((k : ℝ) + 1) * x))) atTop (𝓝 s)

abbrev TrigonometricSeriesSum := p231_l32

theorem exercise_3_12_6_a (x : ℝ) :
    let u := fun k : ℕ => sin (((k : ℝ) + 1) * x) / ((k : ℝ) + 1) ^ 2
    (∃ s, OrderedSum u s) ∧ ∃ t, OrderedSum (fun k => |u k|) t := by
  intro u
  have hu : Summable (fun k => |u k|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_)
      ChallengeComparison.squares
    unfold u
    rw [abs_div, abs_of_nonneg (sq_nonneg ((k : ℝ) + 1))]
    exact div_le_div_of_nonneg_right (abs_sin_le_one _) (sq_nonneg _)
  have hs : Summable u := Summable.of_norm_bounded hu fun k => (Real.norm_eq_abs _).le
  exact ⟨⟨_, hs.hasSum.tendsto_sum_nat⟩, ⟨_, hu.hasSum.tendsto_sum_nat⟩⟩

abbrev SineOverSquaresConvergesEverywhere := exercise_3_12_6_a

theorem note_63 (x : ℝ) :
    ∃ M : ℝ, ∀ n : ℕ, |∑ k ∈ range n, sin (((k : ℝ) + 1) * x)| ≤ M := by
  by_cases hx : sin (x / 2) = 0
  · refine ⟨0, fun n => ?_⟩
    rw [(exercise_3_2_11_limit x n hx).1, abs_zero]
  · refine ⟨2 / |2 * sin (x / 2)|, fun n => ?_⟩
    rw [exercise_3_2_11 x n hx, abs_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    exact (add_le_add (abs_cos_le_one _) (abs_cos_le_one _)).trans (by norm_num)

abbrev UniformInLengthBoundForSinePrefixes := note_63

theorem exercise_3_12_6_b (x : ℝ) :
    ∃ s, OrderedSum (fun k => sin (((k : ℝ) + 1) * x) / ((k : ℝ) + 1)) s := by
  let b (k : ℕ) := 1 / ((k : ℝ) + 1)
  have hb : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he (k : ℕ) : |b (k + 1) - b k| = b k - b (k + 1) := by
    rw [abs_sub_comm, abs_of_nonneg]
    apply sub_nonneg.mpr
    unfold b
    exact one_div_le_one_div_of_le (by positivity)
      (add_le_add (Nat.cast_le.mpr (Nat.le_succ k)) le_rfl)
  have hv : ∃ v, OrderedSum (fun k => |b (k + 1) - b k|) v := by
    refine ⟨b 0, ?_⟩
    unfold OrderedSum definition_3_6
    simpa only [he, sum_range_sub', sub_zero] using hb.const_sub (b 0)
  obtain ⟨M, hM⟩ := note_63 x
  simpa only [b, mul_one_div] using exercise_3_12_2 hM hv hb

abbrev HarmonicSineSeriesConvergesEverywhere := exercise_3_12_6_b

theorem exercise_3_12_6_c {a b : ℕ → ℝ}
    (h : ∃ s, OrderedSum (fun k => |a k| + |b k|) s) (c x : ℝ) :
    (∃ s, TrigonometricSeriesSum c a b x s) ∧
      ∃ t, Tendsto (fun n => |c / 2| + ∑ k ∈ range n,
        |a k * cos (((k : ℝ) + 1) * x) + b k * sin (((k : ℝ) + 1) * x)|) atTop (𝓝 t) := by
  let u (k : ℕ) := a k * cos (((k : ℝ) + 1) * x) + b k * sin (((k : ℝ) + 1) * x)
  have hs := (ChallengeComparison.nonneg
    (fun k => add_nonneg (abs_nonneg (a k)) (abs_nonneg (b k)))).mp h
  have hu : Summable (fun k => |u k|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) hs
    unfold u
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
      (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))
  have hv : Summable u := Summable.of_norm_bounded hu fun k => (Real.norm_eq_abs _).le
  exact ⟨⟨_, hv.hasSum.tendsto_sum_nat.const_add (c / 2)⟩,
    ⟨_, hu.hasSum.tendsto_sum_nat.const_add |c / 2|⟩⟩

abbrev AbsoluteConvergenceOfTrigonometricSeries := @exercise_3_12_6_c

theorem exercise_3_12_7 {a : ℕ → ℝ} (ha : Antitone a) (hp : ∀ k, 0 < a k)
    (hz : Tendsto a atTop (𝓝 0)) (hb : ∀ k, 0 ≤ a k - 2 * a (k + 1) + a (k + 2)) :
    OrderedSum (fun k => ((k : ℝ) + 1) * (a k - 2 * a (k + 1) + a (k + 2))) (a 0) := by
  let d (k : ℕ) := a k - a (k + 1)
  let s (n : ℕ) := ∑ k ∈ range n, ((k : ℝ) + 1) * (a k - 2 * a (k + 1) + a (k + 2))
  have hd (k : ℕ) : 0 ≤ d k := sub_nonneg.mpr (ha k.le_succ)
  have hm : Antitone d := by
    apply antitone_nat_of_succ_le
    intro k
    unfold d
    linarith [hb k]
  have hdz : Tendsto d atTop (𝓝 0) := by
    simpa only [d, Function.comp_def, sub_zero] using hz.sub (hz.comp (tendsto_add_atTop_nat 1))
  have he (n : ℕ) : s n = a 0 - a n - n * d n := by
    induction n with
    | zero => simp [s]
    | succ n ih =>
      rw [show s (n + 1) = s n + ((n : ℝ) + 1) * (a n - 2 * a (n + 1) + a (n + 2))
        from sum_range_succ _ n, ih, Nat.cast_succ]
      unfold d
      ring
  have hsm : Monotone s := by
    apply monotone_nat_of_le_succ
    intro n
    unfold s
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hb n))
  have hle (n : ℕ) : s n ≤ a 0 := by
    rw [he]
    exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg n) (hd n))).trans (sub_le_self _ (hp n).le)
  have hbd : BddAbove (Set.range s) := ⟨a 0, by rintro _ ⟨n, rfl⟩; exact hle n⟩
  have hs := tendsto_atTop_ciSup hsm hbd
  have lower (j : ℕ) : a 0 - a j ≤ ⨆ n, s n := by
    have ht := ((hdz.const_mul (j : ℝ)).const_sub (a 0 - a j))
    rw [mul_zero, sub_zero] at ht
    refine le_of_tendsto_of_tendsto ht hs ?_
    filter_upwards [eventually_ge_atTop j] with n hn
    have hblock : ((n : ℝ) - j) * d n ≤ a j - a n := by
      calc
        _ = ∑ _k ∈ Ico j n, d n := by
          rw [sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hn]
        _ ≤ ∑ k ∈ Ico j n, d k := sum_le_sum fun k hk => hm (mem_Ico.mp hk).2.le
        _ = _ := by rw [sum_Ico_eq_sub _ hn]; simp only [d, sum_range_sub']; ring
    rw [he]
    linarith
  have htop := le_of_tendsto' (hz.const_sub (a 0)) lower
  rw [sub_zero] at htop
  have hval : (⨆ n, s n) = a 0 := le_antisymm (le_of_tendsto' hs hle) htop
  rw [hval] at hs
  exact hs

abbrev WeightedSecondDifferencesRecoverFirstTerm := @exercise_3_12_7

abbrev note_64 := @exercise_3_12_7
abbrev Putnam1948SecondDifferences := @note_64

end
end Bruckner.ElementaryRealAnalysis.Chapter03
