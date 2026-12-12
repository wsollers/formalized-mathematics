import Abbott.UnderstandingAnalysis.Chapter02.SeriesCounterexamples

namespace Abbott.UnderstandingAnalysis.Chapter02

noncomputable def OddReciprocalTerms (n : ℕ+) : ℝ := 1/(n:ℝ)-EvenReciprocalTerms n

theorem OddReciprocalDivergent : ¬ ConvergentSeries OddReciprocalTerms := by
  intro h
  have hh := ConvergentSeriesSub _ _ h (ConvergentSeriesScale _ (1/2) theorem_P086L087.1)
  have he : (fun n => OddReciprocalTerms n-(1/2)*AlternatingTerm (fun k : ℕ+ => 1/(k:ℝ)) n)=
      fun n : ℕ+ => (1/2)/(n:ℝ) := by
    funext n
    simp only [OddReciprocalTerms,EvenReciprocalTerms,AlternatingSigns,AlternatingTerm,pow_add,pow_one]
    ring
  rw [he] at hh
  exact ScaledHarmonicDivergent (1/2) (by norm_num) hh

theorem EvenOddReciprocalMinimum (n : ℕ+) : min (EvenReciprocalTerms n) (OddReciprocalTerms n)=0 := by
  have hsign : AlternatingSigns n=1 ∨ AlternatingSigns n= -1 := neg_one_pow_eq_or ℝ (n:ℕ)
  rcases hsign with h|h
  · have he : EvenReciprocalTerms n=1/(n:ℝ) := by
      dsimp [EvenReciprocalTerms]
      rw [h]
      ring
    simp [OddReciprocalTerms,he]
  · simp [EvenReciprocalTerms,OddReciprocalTerms,h]

theorem exercise_2_7_11_i : ∃ a b : ℕ+ → ℝ,
    (∀ n,0 ≤ a n ∧ 0 ≤ b n) ∧ ¬ ConvergentSeries a ∧ ¬ ConvergentSeries b ∧
    ConvergentSeries (fun n => min (a n) (b n)) := by
  refine ⟨EvenReciprocalTerms,OddReciprocalTerms,?_,EvenReciprocalDivergent,OddReciprocalDivergent,?_⟩
  · intro n
    exact ⟨(EvenReciprocalBounds n).1,sub_nonneg.mpr (EvenReciprocalBounds n).2⟩
  · have he : (fun n => min (EvenReciprocalTerms n) (OddReciprocalTerms n))=fun _ => (0:ℝ) :=
      funext EvenOddReciprocalMinimum
    rw [he]
    exact SummableConvergentSeries _ summable_zero
abbrev TwoDivergentNonnegativeSeriesCanHaveConvergentMinimum := exercise_2_7_11_i

end Abbott.UnderstandingAnalysis.Chapter02
