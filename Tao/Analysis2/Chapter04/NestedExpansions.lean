import Tao.Analysis2.Chapter04.PowerExpansion

/-! Exercise 4.2.8 (PDF 85–86). For a smaller open interval contained
in the original one, bound the displacement between centers. -/

namespace Tao.Analysis2.Chapter04

open Set

variable {a b r s : ℝ}

theorem exercise_4_2_8_a (hs : 0 < s) (h : centered b s ⊆ centered a r) :
    |a-b| ≤ r-s ∧ |a-b| < r := by
  have ordered : b-s < b+s := by linarith
  obtain ⟨left, right⟩ := (Ioo_subset_Ioo_iff ordered).mp h
  have displacement : |a-b| ≤ r-s := by
    apply abs_le.mpr
    constructor
    · linarith only [right]
    · linarith only [left]
  exact ⟨displacement, displacement.trans_lt (sub_lt_self r hs)⟩

abbrev DistanceBetweenCenters := @exercise_4_2_8_a

/-- Past some index all terms have magnitude below one. The sum
of the finitely many earlier magnitudes bounds each of them. -/
lemma boundedNumericalTerms {u : ℕ → ℝ} (series : Chapter03.NumericalSeriesConverges u) :
    ∃ C > 0, ∀ n, |u n| ≤ C := by
  obtain ⟨N, small⟩ := Filter.eventually_atTop.1
    (Metric.tendsto_nhds.mp (numericalTermsTendToZero series) 1 zero_lt_one)
  let initial := ∑ i ∈ Finset.range N, |u i|
  have nonnegative : 0 ≤ initial := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨initial + 1, by positivity, fun n => ?_⟩
  rcases lt_or_ge n N with before | after
  · have bound : |u n| ≤ initial :=
      Finset.single_le_sum (f := fun i => |u i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr before)
    exact bound.trans (le_add_of_nonneg_right zero_le_one)
  · have bound := small n after
    rw [Real.dist_eq, sub_zero] at bound
    exact bound.le.trans (le_add_of_nonneg_left nonnegative)

variable {ε : ℝ} {E : Set ℝ} {f : ℝ → ℝ} {c : ℕ → ℝ}

theorem exercise_4_2_8_b (h : Expansion E f a r c) (hε : 0 < ε) (he : ε < r) :
    ∃ C > 0, ∀ n, |c n| ≤ C * (r-ε)⁻¹^n := by
  have positive := sub_pos.mpr he
  have inside : a+(r-ε) ∈ centered a r := by constructor <;> linarith [h.1]
  obtain ⟨C, positiveC, bound⟩ := boundedNumericalTerms
    (u := terms a c (a+(r-ε))) ⟨_, h.2.2.2 _ inside⟩
  refine ⟨C, positiveC, fun n => ?_⟩
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos positive _)]
  simpa [terms, PowerTerm, definition_4_1_1, abs_mul, abs_pow, abs_of_pos positive] using bound n

abbrev OriginalCoefficientBound := @exercise_4_2_8_b

end Tao.Analysis2.Chapter04
