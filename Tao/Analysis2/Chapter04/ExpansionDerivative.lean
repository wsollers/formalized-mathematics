import Tao.Analysis2.Chapter04.DerivativeOnSmallerIntervals
import Tao.Analysis2.Chapter04.PowerExpansion

/-! Local continuity and differentiability of a real analytic function
(PDF 82). Restrict the two conclusions of Theorem 4.1.6(c,d) to the
interval on which the expansion represents the function. -/

namespace Tao.Analysis2.Chapter04

open Set

variable {a x r : ℝ} {c : ℕ → ℝ} {E : Set ℝ} {f : ℝ → ℝ}

lemma Expansion.agreesWithSum (h : Expansion E f a r c) :
    EqOn f (PowerSeriesSum a c) (centered a r) :=
  fun y hy => (sumOfConvergentTerms (h.2.2.2 y hy)).symm

theorem Expansion.derivative (h : Expansion E f a r c) (hx : x ∈ centered a r) :
    HasDerivAt f (PowerSeriesSum a (derivativeCoefficients c) x) x := by
  apply (theorem_4_1_6_d (h.inside hx)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact h.agreesWithSum hy

theorem p082_l26 (h : RealAnalyticAt E f a) :
    ∃ r > 0, centered a r ⊆ E ∧ ContinuousOn f (centered a r) ∧
      DifferentiableOn ℝ f (centered a r) := by
  obtain ⟨r, c, expansion⟩ := h
  have subset : centered a r ⊆ convergenceInterval a c := fun _ hx => expansion.inside hx
  have continuous := ((theorem_4_1_6_c a c).mono subset).congr expansion.agreesWithSum
  refine ⟨r, expansion.1, expansion.2.1, continuous, ?_⟩
  intro x hx
  exact (expansion.derivative hx).differentiableAt.differentiableWithinAt

abbrev LocalContinuityAndDifferentiability := @p082_l26

end Tao.Analysis2.Chapter04
