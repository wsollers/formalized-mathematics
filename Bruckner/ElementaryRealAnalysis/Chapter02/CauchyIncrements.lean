import Bruckner.ElementaryRealAnalysis.Chapter02.Cauchy
import Mathlib.Analysis.PSeries

/-! # §2.12 · Fixed lags versus uniform tail control (PDF 108–109, 123)

The harmonic sum at index `n` contains `n + 1` summands.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

open Filter Topology

noncomputable def harmonicPrefix (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), 1 / (i + 1 : ℝ)

theorem note_2_12_5 :
    Tendsto harmonicPrefix atTop atTop ∧
    (∀ n : ℕ, harmonicPrefix (n + 1) - harmonicPrefix n = 1 / ((n : ℝ) + 1 + 1)) ∧
    Tendsto (fun n => harmonicPrefix (n + 1) - harmonicPrefix n) atTop (𝓝 0) ∧
    ¬ CauchySeq harmonicPrefix := by
  have ht : Tendsto harmonicPrefix atTop atTop :=
    Real.tendsto_sum_range_one_div_nat_succ_atTop.comp (tendsto_add_atTop_nat 1)
  have hstep (n : ℕ) :
      harmonicPrefix (n + 1) - harmonicPrefix n = 1 / ((n : ℝ) + 1 + 1) := by
    unfold harmonicPrefix
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
  refine ⟨ht, hstep, ?_, ?_⟩
  · simp_rw [hstep]
    have h : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      h.comp (tendsto_add_atTop_nat 1)
  · intro hc
    obtain ⟨l, hl⟩ := (theorem_2_41 _).mpr hc
    exact not_tendsto_nhds_of_tendsto_atTop ht l hl

abbrev HarmonicPrefixesEscapeWithVanishingSteps := note_2_12_5

private theorem vanishingLag (s : ℕ → ℝ)
    (h : Tendsto (fun n => s (n + 1) - s n) atTop (𝓝 0)) (p : ℕ) :
    Tendsto (fun n => s (n + p) - s n) atTop (𝓝 0) := by
  induction p with
  | zero => simpa using (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop (α := ℕ)))
  | succ p ih =>
    have he (n : ℕ) : s (n + p.succ) - s n =
        (s (n + p + 1) - s (n + p)) + (s (n + p) - s n) := by
      exact (sub_add_sub_cancel _ _ _).symm
    simp_rw [he]
    simpa only [Function.comp_apply, zero_add] using (h.comp (tendsto_add_atTop_nat p)).add ih

private theorem lagCriterion (s : ℕ → ℝ) (hs : CauchySeq s) (ε : ℝ) (he : 0 < ε) (p : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, |s (n + p) - s n| < ε := by
  obtain ⟨N, hN⟩ := (p107_l05 s).mp hs ε he
  exact ⟨N, fun n hn => hN (n + p) (by omega) n hn⟩

theorem exercise_2_12_5 :
    (∀ s : ℕ → ℝ, CauchySeq s → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, |s (n + 1) - s n| < ε) ∧
    (∃ s : ℕ → ℝ, (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |s (n + 1) - s n| < ε) ∧
      ¬ CauchySeq s) := by
  refine ⟨fun s hs ε he => lagCriterion s hs ε he 1, harmonicPrefix, ?_, note_2_12_5.2.2.2⟩
  simpa only [Metric.tendsto_atTop, Real.dist_eq, sub_zero] using note_2_12_5.2.2.1

abbrev VanishingStepsStrictlyWeakerThanCauchy := exercise_2_12_5

theorem exercise_2_12_6 :
    (∀ s : ℕ → ℝ, CauchySeq s → ∀ ε : ℝ, 0 < ε → ∀ p : ℕ, 0 < p →
      ∃ N : ℕ, ∀ n ≥ N, |s (n + p) - s n| < ε) ∧
    (∃ s : ℕ → ℝ, (∀ ε : ℝ, 0 < ε → ∀ p : ℕ, 0 < p →
      ∃ N : ℕ, ∀ n ≥ N, |s (n + p) - s n| < ε) ∧ ¬ CauchySeq s) := by
  refine ⟨fun s hs ε he p _ => lagCriterion s hs ε he p, harmonicPrefix, ?_, note_2_12_5.2.2.2⟩
  intro ε he p _
  have h := Metric.tendsto_atTop.mp (vanishingLag harmonicPrefix note_2_12_5.2.2.1 p) ε he
  simpa only [Real.dist_eq, sub_zero] using h

abbrev FixedLagConditionStrictlyWeakerThanCauchy := exercise_2_12_6

end Bruckner.ElementaryRealAnalysis.Chapter02
