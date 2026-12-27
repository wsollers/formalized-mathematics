import Tao.Analysis2.Chapter04.NegativeSquareSeries
import Tao.Analysis2.Chapter04.HarmonicEndpoints

/-! Exercise 4.7.9, PDF 105. Before applying Abel’s theorem, prove
convergence of the alternating series of odd reciprocals at one. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Filter Topology

def oddReciprocal (n : ℕ) : ℝ := 1 / (2*(n:ℝ)+1)

theorem oddReciprocalPositive (n : ℕ) : 0 ≤ oddReciprocal n := by
  unfold oddReciprocal
  positivity

theorem oddReciprocalAntitone : Antitone oddReciprocal := by
  intro n m ordered
  apply one_div_le_one_div_of_le (by positivity)
  gcongr

theorem exercise_4_7_9_alternating : Chapter03.NumericalSeriesConverges oddCoefficient := by
  have evenIndices : Tendsto (fun i : ℕ => 2*i) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => by omega) tendsto_id
  have vanishes : Tendsto oddReciprocal atTop (𝓝 0) := by
    have limit := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp evenIndices
    unfold oddReciprocal
    simpa [Function.comp_def] using limit
  obtain ⟨L, limit⟩ := alternatingConvergence oddReciprocalPositive oddReciprocalAntitone vanishes
  -- The alternating test of §4.1 starts with a negative term.
  have reverseSigns : oddCoefficient = fun n => -(oddReciprocal n * (-1)^(n+1)) := by
    funext n
    rw [oddCoefficient, oddReciprocal, pow_succ, div_eq_mul_inv, one_div]
    ring
  rw [reverseSigns]
  refine ⟨-L, ?_⟩
  simpa only [Finset.sum_neg_distrib] using limit.neg

abbrev AlternatingOddSeriesConverges := exercise_4_7_9_alternating

end

end Tao.Analysis2.Chapter04
