import Tao.Analysis2.Chapter04.ExpansionDerivative
import Tao.Analysis2.Chapter04.IteratedDerivative

/-! Proposition 4.2.6 (PDF 82–83) and Exercise 4.2.3 (PDF 85).
Induct on the order, using Theorem 4.1.6(d) on the same open interval
at every step. Compute the coefficients first as products and then as
factorial quotients. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter Topology

variable {a x r : ℝ} {c : ℕ → ℝ} {E : Set ℝ} {f : ℝ → ℝ}

theorem Expansion.restrict (h : Expansion E f a r c) :
    Expansion (centered a r) f a r c := ⟨h.1,Subset.rfl,h.2.2⟩

theorem Expansion.hasSlope (h : Expansion E f a r c) (hx : x ∈ centered a r) :
    RelativeSlope E f x (PowerSeriesSum a (derivativeCoefficients c) x) :=
  relativeSlopeOfNeighborhood (mem_of_superset (Ioo_mem_nhds hx.1 hx.2) h.2.1) (h.derivative hx)

theorem Expansion.derive (h : Expansion E f a r c) :
    Expansion E (derivWithin f E) a r (derivativeCoefficients c) := by
  apply expansionOfSums h.1 h.2.1
  intro x hx
  have absolute : Chapter03.AbsolutelyConvergentNumericalSeries
      (terms a (derivativeCoefficients c) x) := by
    have bound := derivativeSeriesAbsolute a (abs_nonneg _) (h.inside hx)
    unfold Chapter03.AbsolutelyConvergentNumericalSeries at bound ⊢
    simpa [terms, PowerTerm, definition_4_1_1, abs_mul, abs_pow] using bound
  have neighborhood : E ∈ 𝓝 x := mem_of_superset (Ioo_mem_nhds hx.1 hx.2) h.2.1
  rw [derivWithin_of_mem_nhds neighborhood, (h.derivative hx).deriv]
  exact orderedPowerSeriesSum (numericalConvergenceOfAbsolute absolute)

theorem Expansion.iterate (h : Expansion E f a r c) (k : ℕ) :
    Expansion E (DerivativeOn E f k) a r (derivativeCoefficients^[k] c) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [(p082_l34 _ _ k).2.2.1,Function.iterate_succ_apply']
    exact ih.derive

theorem iteratedCoefficients (c : ℕ → ℝ) (k n : ℕ) :
    derivativeCoefficients^[k] c n = c (n+k) * ∏ j ∈ Finset.range k, ((n+j+1:ℕ):ℝ) := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply,ih,derivativeCoefficients,Finset.prod_range_succ]
    rw [Nat.add_assoc n k 1]
    ring

theorem risingProduct (n k : ℕ) :
    (∏ j ∈ Finset.range k, ((n+j+1:ℕ):ℝ)) =
      ((n+k).factorial:ℝ)/(n.factorial:ℝ) := by
  induction k with
  | zero => simp [Nat.factorial_ne_zero]
  | succ k ih =>
    rw [Finset.prod_range_succ,ih,← Nat.add_assoc,Nat.factorial_succ]
    push_cast
    ring

def derivedCoefficient (c : ℕ → ℝ) (k n : ℕ) :=
  c (n+k) * (((n+k).factorial:ℝ)/(n.factorial:ℝ))

theorem derivativeCoefficientFormula (c : ℕ → ℝ) (k : ℕ) :
    derivativeCoefficients^[k] c = derivedCoefficient c k :=
  funext fun n => by rw [iteratedCoefficients,risingProduct,derivedCoefficient]

theorem proposition_4_2_6 (h : Expansion E f a r c) (k : ℕ) :
    DifferentiableTimes (centered a r) f k ∧
    Expansion (centered a r) (DerivativeOn (centered a r) f k) a r
      (fun n => c (n+k) * ∏ j ∈ Finset.range k, ((n+j+1:ℕ):ℝ)) ∧
    Expansion (centered a r) (DerivativeOn (centered a r) f k) a r (derivedCoefficient c k) := by
  have expansion := h.restrict.iterate k
  refine ⟨fun j _ _ hx => ⟨_,(h.restrict.iterate j).hasSlope hx⟩,?_,?_⟩
  · rw [← funext (iteratedCoefficients c k)]
    exact expansion
  · rw [← derivativeCoefficientFormula c k]
    exact expansion

abbrev DifferentiatedExpansion := @proposition_4_2_6
abbrev exercise_4_2_3 := @proposition_4_2_6
abbrev VerifyDifferentiatedExpansion := @exercise_4_2_3

/-- Corollary 4.2.7 (PDF 83). For every center use the same induction
as in Proposition 4.2.6, retaining E as the ambient domain. At each
step the open expansion interval is a neighborhood in E, so the
derivative relative to E agrees there with the ordinary derivative. -/
theorem corollary_4_2_7 (h : RealAnalyticOn E f) :
    SmoothOn E f ∧ ∀ k, RealAnalyticOn E (DerivativeOn E f k) := by
  have atEveryCenter (k : ℕ) (a : ℝ) (member : a ∈ E) :
      RealAnalyticAt E (DerivativeOn E f k) a := by
    obtain ⟨radius, coefficients, expansion⟩ := h.2 a member
    exact ⟨radius, _, expansion.iterate k⟩
  constructor
  · intro k j _ a member
    obtain ⟨radius, coefficients, expansion⟩ := atEveryCenter j a member
    have inside : a ∈ centered a radius := memCentered.mpr (by simpa using expansion.1)
    exact ⟨_, expansion.hasSlope inside⟩
  · exact fun k => ⟨h.1, atEveryCenter k⟩

abbrev AnalyticFunctionsSmoothWithAnalyticDerivatives := @corollary_4_2_7

end

end Tao.Analysis2.Chapter04
