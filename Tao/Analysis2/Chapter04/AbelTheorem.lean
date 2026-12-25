import Tao.Analysis2.Chapter04.AbelLimit

/-! Theorem 4.3.1 (PDF 86–89). Combine the normalized right endpoint
limit with reflection of the coefficients at the left endpoint. -/

namespace Tao.Analysis2.Chapter04

open Chapter03 Set Filter Topology

variable {c : ℕ → ℝ} {R : ℝ}

/-- Inside the interval the series converges to the sum function.
At either endpoint only convergence of the corresponding ordered
series is required. The two endpoint hypotheses are independent. -/
theorem theorem_4_3_1 (a : ℝ) (hR : 0 < R) (hr : Radius c = ENNReal.ofReal R) :
    (∀ x ∈ centered a R, NumericalSeriesSumsTo (terms a c x) (PowerSeriesSum a c x)) ∧
    (NumericalSeriesConverges (terms a c (a+R)) →
      Tendsto (PowerSeriesSum a c) (𝓝[centered a R] (a+R)) (𝓝 (PowerSeriesSum a c (a+R)))) ∧
    (NumericalSeriesConverges (terms a c (a-R)) →
      Tendsto (PowerSeriesSum a c) (𝓝[centered a R] (a-R)) (𝓝 (PowerSeriesSum a c (a-R)))) := by
  refine ⟨fun x inside => p080_l49 ?_, ?_, ?_⟩
  · change ENNReal.ofReal |x-a| < Radius c
    rw [hr, ENNReal.ofReal_lt_ofReal_iff hR]
    exact memCentered.mp inside
  · rintro ⟨L, endpointSum⟩
    rw [sumOfConvergentTerms endpointSum]
    apply theorem_4_3_1_right hR
    unfold terms PowerTerm definition_4_1_1 at endpointSum
    rwa [add_sub_cancel_left] at endpointSum
  · rintro ⟨L, endpointSum⟩
    rw [sumOfConvergentTerms endpointSum]
    apply theorem_4_3_1_left hR
    unfold terms PowerTerm definition_4_1_1 at endpointSum
    rwa [sub_right_comm a R a, sub_self, zero_sub] at endpointSum

abbrev AbelTheorem := @theorem_4_3_1

end Tao.Analysis2.Chapter04
