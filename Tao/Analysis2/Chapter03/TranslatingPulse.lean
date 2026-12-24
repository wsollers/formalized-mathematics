import Tao.Analysis2.Chapter03.StepArea

/-! The moving bump of Example 3.2.6 (PDF 58, lines 4–17). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Set Filter Topology

def movingBump (n : ℕ) : ℝ → ℝ := (Icc (n : ℝ) (n + 1)).indicator (fun _ => 1)

def SymmetricIntegral (f : ℝ → ℝ) (L : ℝ) :=
  ∀ ε > 0, ∃ M : ℝ, 0 < M ∧ ∀ N ≥ M, ∃ A, RiemannArea f (-N) N A ∧ |A - L| < ε

theorem p058_l04 :
    (∀ n, SymmetricIntegral (movingBump n) 1) ∧
    PointwiseIn RealDistance movingBump (fun _ => 0) ∧
    SymmetricIntegral (fun _ => 0) 0 ∧ (1 : ℝ) ≠ 0 := by
  refine ⟨?_, ?_, ?_, one_ne_zero⟩
  · intro n ε positive
    refine ⟨(n : ℝ) + 1, by positivity, fun N containsRight => ⟨1, ?_, by simpa using positive⟩⟩
    have containsLeft : -N ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have unitArea := RiemannArea.rectangle containsLeft (lt_add_one _).le containsRight 1
    simpa [movingBump] using unitArea
  · intro x
    apply convergenceBridge.mpr
    apply tendsto_const_nhds.congr'
    obtain ⟨M, beyond⟩ := exists_nat_gt x
    filter_upwards [eventually_ge_atTop M] with n late
    have leftOfSupport : x < (n : ℝ) := beyond.trans_le (by exact_mod_cast late)
    exact (indicator_of_notMem (fun member => leftOfSupport.not_ge member.1) _).symm
  · intro ε positive
    refine ⟨1, zero_lt_one, fun N large => ⟨0, ?_, by simpa using positive⟩⟩
    exact RiemannArea.zero (by linarith)

abbrev MovingBumpLosesArea := p058_l04

end
end Tao.Analysis2.Chapter03
