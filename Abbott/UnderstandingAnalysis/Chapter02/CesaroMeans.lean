import Abbott.UnderstandingAnalysis.Chapter02.ShuffledSequences
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

noncomputable def CesaroMean (a : ℕ+ → ℝ) (n : ℕ+) : ℝ :=
  (∑ k ∈ Finset.range (n:ℕ), a ⟨k+1,by omega⟩)/(n:ℝ)

theorem exercise_2_3_11_a (a : ℕ+ → ℝ) (L : ℝ) (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (CesaroMean a) atTop (𝓝 L) := by
  have h := (ha.comp PositiveSuccTendsto).cesaro.comp PositiveValTendsto
  convert h using 1
  funext n
  dsimp [CesaroMean]
  ring
abbrev CesaroMeansPreserveSequenceLimits := exercise_2_3_11_a

theorem AlternatingFiniteSumFormula (n : ℕ) :
    (∑ k ∈ Finset.range n, (-1:ℝ)^(k+1)) = ((-1:ℝ)^n-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring

theorem AlternatingFiniteSumBound (n : ℕ) :
    |∑ k ∈ Finset.range n, (-1:ℝ)^(k+1)| ≤ 1 := by
  rw [AlternatingFiniteSumFormula,abs_div]
  norm_num only [abs_of_pos (by norm_num : (0:ℝ)<2)]
  have ht := abs_sub ((-1:ℝ)^n) 1
  simp only [abs_pow,abs_neg,abs_one,one_pow] at ht
  linarith

theorem exercise_2_3_11_b : Divergent AlternatingSigns ∧
    Tendsto (CesaroMean AlternatingSigns) atTop (𝓝 0) := by
  refine ⟨AlternatingSignsDivergent,?_⟩
  rw [definition_2_2_3]
  intro ε hε
  obtain ⟨N,hN⟩ := (definition_2_2_3 _ _).1 PositiveReciprocalTendstoZero ε hε
  refine ⟨N,fun n hn => ?_⟩
  have hh := hN n hn
  have hb := AlternatingFiniteSumBound (n:ℕ)
  rw [sub_zero,CesaroMean,abs_div,abs_of_pos (by positivity : (0:ℝ)<n)]
  have he : (∑ k ∈ Finset.range (n:ℕ), AlternatingSigns ⟨k+1,by omega⟩) =
      ∑ k ∈ Finset.range (n:ℕ), (-1:ℝ)^(k+1) := by rfl
  rw [he]
  apply (div_le_div_of_nonneg_right hb (by positivity)).trans_lt
  simpa using hh
abbrev CesaroMeansCanConvergeForDivergentSequence := exercise_2_3_11_b

end Abbott.UnderstandingAnalysis.Chapter02
