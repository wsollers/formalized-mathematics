import Tao.Analysis2.Chapter05.FourierCoefficients

/-! Fourier inversion for trigonometric polynomials, PDF 115.
Corollary 5.3.6 identifies the coefficients on the original
frequency interval and makes every additional term vanish. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Filter Topology

def continuousFourierSum (M : ℕ) (f : ContinuousPeriodicFunction) : ℝ → ℂ :=
  trigSum M (ContinuousFourierTransform f)

/-- The original finite sum and every larger symmetric sum give f.
The bilateral series also sums to f since every finite set containing
the original frequencies already gives that same function. -/
theorem p115_l03 {f : ContinuousPeriodicFunction} {N : ℕ} {c : ℤ → ℂ}
    (expansion : f.val = trigSum N c) :
    (∀ M ≥ N, continuousFourierSum M f = f.val) ∧
    HasSum (fun n : ℤ => characterTerm
      (ContinuousPeriodicInner f (characterFunction n)) n) f.val := by
  have same : f = trigSumFunction N c := Subtype.ext expansion
  have coefficients : ContinuousFourierTransform f = truncated N c := by
    rw [same, transformOfTrigSum]
  have stabilizes (M : ℕ) (large : N ≤ M) : continuousFourierSum M f = f.val := by
    rw [continuousFourierSum, coefficients, padTrigSum large c, ← expansion]
  refine ⟨stabilizes, ?_⟩
  let term := fun n : ℤ => characterTerm (ContinuousFourierTransform f n) n
  change Tendsto (fun s : Finset ℤ => ∑ n ∈ s, term n) atTop (𝓝 f.val)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (frequencyBand N)] with s contains
  have finite : ∑ n ∈ frequencyBand N, term n = f.val := stabilizes N le_rfl
  refine finite.symm.trans (Finset.sum_subset contains ?_)
  intro n _ outside
  funext x
  simp [term, coefficients, characterTerm, truncated, outside]

abbrev FiniteFourierInversion := @p115_l03

end

end Tao.Analysis2.Chapter05
