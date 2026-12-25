import Tao.Analysis2.Chapter04.FiniteSummationByParts

/-! Abel’s theorem (PDF 87). Subtract the endpoint sum D from the
partial sum of the first N coefficients, including the empty sum. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Filter Topology

variable {d : ℕ → ℝ} {D : ℝ}

def remainder (d : ℕ → ℝ) (D : ℝ) (N : ℕ) := (∑ n ∈ Finset.range N, d n) - D

theorem p087_l81 (hd : NumericalSeriesSumsTo d D) :
    remainder d D 0 = -D ∧ Tendsto (remainder d D) atTop (𝓝 0) ∧
    ∀ n, d n = remainder d D (n+1) - remainder d D n := by
  refine ⟨by simp [remainder], ?_, fun n => ?_⟩
  · have limit := hd.sub_const D
    rw [sub_self] at limit
    exact limit
  · rw [remainder, remainder, Finset.sum_range_succ]
    ring

abbrev EndpointRemainders := @p087_l81

end

end Tao.Analysis2.Chapter04
