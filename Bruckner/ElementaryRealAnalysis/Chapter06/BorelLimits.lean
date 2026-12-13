import Bruckner.ElementaryRealAnalysis.Chapter06.Borel

/-! Exercise 6.6.7 and Note 158. In each of `m`, `r`, `n`, position zero
stands for the book's index one. Simultaneously shifting `r` and `n`
preserves the tail condition `r ≤ n`. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set Filter
open scoped Topology

theorem p417_l16 {α y : ℝ} (hy : α < y) :
    ∃ m : ℕ, α + 1 / ((m : ℝ) + 1) ≤ y := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hy)
  exact ⟨m, by linarith only [hm]⟩

abbrev PositiveDifferenceAdmitsWeakReciprocalMargin := @p417_l16

-- At the chosen threshold itself, convergence need not give a strict tail bound.
theorem p417_l19_counterexample :
    ∃ (u : ℕ → ℝ) (y α : ℝ) (m : ℕ), Tendsto u atTop (𝓝 y) ∧ α < y ∧
      α + 1 / ((m : ℝ) + 1) ≤ y ∧
      ¬ ∃ r : ℕ, ∀ n ≥ r, α + 1 / ((m : ℝ) + 1) < u n := by
  refine ⟨fun _ => 1, 1, 0, 0, tendsto_const_nhds, zero_lt_one, by norm_num, ?_⟩
  rintro ⟨r, hr⟩
  have h := hr r le_rfl
  norm_num at h

abbrev WeakLimitMarginDoesNotForceStrictTail := p417_l19_counterexample

theorem note_158_corrected {u : ℕ → ℝ} {y α : ℝ}
    (hu : Tendsto u atTop (𝓝 y)) (hy : α < y) :
    ∃ m : ℕ, α + 1 / ((m : ℝ) + 1) < y ∧
      ∃ r : ℕ, ∀ n ≥ r, α + 1 / ((m : ℝ) + 1) < u n := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hy)
  have h : α + 1 / ((m : ℝ) + 1) < y := by linarith only [hm]
  exact ⟨m, h, eventually_atTop.mp (hu.eventually_const_lt h)⟩

abbrev StrictLimitMarginGivesStrictTail := @note_158_corrected

theorem exercise_6_6_7 {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) (α : ℝ) :
    {x | α < g x} =
      ⋃ m : ℕ, ⋃ r : ℕ, ⋂ n ≥ r, {x | α + 1 / ((m : ℝ) + 1) ≤ f n x} := by
  ext x
  apply Iff.symm
  constructor
  · intro hx
    obtain ⟨m, r, hr⟩ := mem_iUnion₂.mp hx
    have htail : ∀ᶠ n in atTop, α + 1 / ((m : ℝ) + 1) ≤ f n x :=
      eventually_atTop.mpr ⟨r, mem_iInter₂.mp hr⟩
    have hp : 0 < 1 / ((m : ℝ) + 1) := by positivity
    exact (lt_add_of_pos_right α hp).trans_le (ge_of_tendsto (h x) htail)
  · intro hx
    obtain ⟨m, _, r, hr⟩ := note_158_corrected (h x) hx
    exact mem_iUnion₂.mpr ⟨m, r, mem_iInter₂.mpr fun n hn => (hr n hn).le⟩

abbrev PointwiseLimitSuperlevelAsUnionOfTailIntersections := @exercise_6_6_7

theorem p417_l21 {f : ℕ → ℝ → ℝ} (hc : ∀ n, Continuous (f n)) (α : ℝ) (m n : ℕ) :
    IsClosed {x | α + 1 / ((m : ℝ) + 1) ≤ f n x} :=
  isClosed_le continuous_const (hc n)

abbrev ContinuousWeakSuperlevelsAreClosed := @p417_l21

theorem exercise_6_6_7_continuous {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hc : ∀ n, Continuous (f n)) (α : ℝ) :
    IsFσ {x | α < g x} := by
  rw [exercise_6_6_7 h α]
  exact IsFσ.iUnion fun m => IsFσ.iUnion fun _ =>
    IsFσ.of_isClosed (isClosed_iInter fun n => isClosed_iInter fun _ => p417_l21 hc α m n)

abbrev PointwiseContinuousLimitHasFSigmaStrictSuperlevels := @exercise_6_6_7_continuous

theorem note_158 {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hc : ∀ n, Continuous (f n)) (α : ℝ) :
    (∀ m n : ℕ, IsClosed {x | α + 1 / ((m : ℝ) + 1) ≤ f n x}) ∧
      IsFσ {x | α < g x} :=
  ⟨p417_l21 hc α, exercise_6_6_7_continuous h hc α⟩

abbrev ClosedThresholdsYieldFSigmaSuperlevels := @note_158

end Bruckner.ElementaryRealAnalysis.Chapter06
