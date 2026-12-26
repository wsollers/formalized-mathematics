import Tao.Analysis2.Chapter04.ComplexFunctionLimits
import Tao.Analysis2.Chapter04.ShiftedCoefficients

/-! PDF 100. Reduce ordered complex series to the real and imaginary parts.
Apply the real power series theorem to the series of moduli inside the disk. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Filter Topology

variable {u : ℕ → ℂ} {z : ℂ}

def complexSumsTo (u : ℕ → ℂ) (z : ℂ) :=
  Tendsto (fun k => ∑ i ∈ Finset.range k, u i) atTop (𝓝 z)

/-- Taking either component commutes with every finite partial sum.
Use the two-coordinate limit criterion on this sequence of partial sums. -/
theorem p100_l53 (u : ℕ → ℂ) (z : ℂ) : complexSumsTo u z ↔
    NumericalSeriesSumsTo (fun n => (u n).re) z.re ∧
    NumericalSeriesSumsTo (fun n => (u n).im) z.im := by
  rw [complexSumsTo, complexLimitByParts]
  simp only [Complex.re_sum, Complex.im_sum, NumericalSeriesSumsTo]

abbrev ComplexSeriesByComponents := p100_l53

theorem complexTermsNull (h : complexSumsTo u z) :
    Tendsto (fun n => ‖u n‖) atTop (𝓝 0) := by
  unfold complexSumsTo at h
  have ht := ((h.comp (tendsto_add_atTop_nat 1)).sub h).norm
  simpa only [Function.comp_def,Finset.sum_range_succ,add_sub_cancel_left,sub_self,
    norm_zero,Pi.sub_apply] using ht

/-- Each component is bounded by the modulus. Combine the two
ordered sums to obtain a complex limit. -/
lemma complexSumOfSummableNorm (absolute : Summable (fun n => ‖u n‖)) :
    ∃ L, complexSumsTo u L := by
  have realSum : Summable (fun n => (u n).re) := by
    apply Summable.of_norm_bounded absolute
    intro n
    rw [Real.norm_eq_abs]
    exact abs_le.mpr (lemma_4_6_11_parts (u n)).1
  have imaginarySum : Summable (fun n => (u n).im) := by
    apply Summable.of_norm_bounded absolute
    intro n
    rw [Real.norm_eq_abs]
    exact abs_le.mpr (lemma_4_6_11_parts (u n)).2.1
  refine ⟨complexPair (∑' n, (u n).re) (∑' n, (u n).im), (p100_l53 _ _).mpr ?_⟩
  exact ⟨realSum.hasSum.tendsto_sum_nat, imaginarySum.hasSum.tendsto_sum_nat⟩

def coefficientNorms (c : ℕ → ℂ) (n : ℕ) := ‖c n‖

def complexPowerTerms (a : ℂ) (c : ℕ → ℂ) (z : ℂ) (n : ℕ) := c n * (z-a)^n

theorem normPowerTerms (a : ℂ) (c : ℕ → ℂ) (z : ℂ) (n : ℕ) :
    ‖complexPowerTerms a c z n‖ = terms 0 (coefficientNorms c) ‖z-a‖ n := by
  simp [complexPowerTerms,terms,PowerTerm,definition_4_1_1,coefficientNorms]

theorem p100_l53_inside {c : ℕ → ℂ} {a z : ℂ}
    (h : ENNReal.ofReal ‖z-a‖ < Radius (coefficientNorms c)) :
    Summable (fun n => ‖complexPowerTerms a c z n‖) ∧
      ∃ L, complexSumsTo (complexPowerTerms a c z) L := by
  have realSeries := theorem_4_1_6_b (a := 0) (x := ‖z-a‖) (c := coefficientNorms c)
    (by simpa using h)
  have absolute : Summable (fun n => ‖complexPowerTerms a c z n‖) := by
    simp only [normPowerTerms]
    exact summableOfAbsoluteSeries realSeries
  exact ⟨absolute, complexSumOfSummableNorm absolute⟩

abbrev ComplexConvergenceInsideRadius := @p100_l53_inside

end

end Tao.Analysis2.Chapter04
