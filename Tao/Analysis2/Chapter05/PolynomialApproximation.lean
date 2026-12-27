import Tao.Analysis2.Chapter03.WeierstrassApproximation

/-! Chapter 5, PDF 107, lines 3–5. Polynomial approximation on a compact interval. -/

namespace Tao.Analysis2.Chapter05

open Chapter03 Set

theorem p107_l03 {a b ε : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hε : 0 < ε) :
    ∃ P, PolynomialOn (Icc a b) P ∧ ∀ x ∈ Icc a b, |P x - f x| ≤ ε :=
  theorem_3_8_3 hf hε

abbrev CompactIntervalPolynomialApproximation := @p107_l03

/-- In the opening example, a single interval containing the support works
for every tolerance. The polynomial extends to the line, while the error
estimate is on that fixed interval, as in Theorem 3.8.3. -/
theorem approximateOnSupportingInterval {f : ℝ → ℝ}
    (continuous : Continuous f) (supported : CompactlySupported f) :
    ∃ a b, a < b ∧ SupportedOn a b f ∧
      ∀ ε : ℝ, 0 < ε → ∃ P : ℝ → ℝ, PolynomialOn univ P ∧
        ∀ x ∈ Icc a b, |P x - f x| < ε := by
  obtain ⟨a, b, ordered, support⟩ := enlargeToProperInterval supported
  refine ⟨a, b, ordered, support, ?_⟩
  intro ε positive
  obtain ⟨P, polynomial, estimate⟩ :=
    p107_l03 (a := a) (b := b) continuous.continuousOn (half_pos positive)
  obtain ⟨p, agrees⟩ := polynomialBridge.mp polynomial
  refine ⟨fun x => p.eval x, polynomialBridge.mpr ⟨p, fun _ _ => rfl⟩, ?_⟩
  intro x inside
  rw [← agrees inside]
  exact (estimate x inside).trans_lt (half_lt_self positive)

end Tao.Analysis2.Chapter05
