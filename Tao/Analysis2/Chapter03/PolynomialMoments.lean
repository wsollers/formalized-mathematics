import Tao.Analysis2.Chapter03.PolynomialCoefficients

/-! Exercise 3.8.8, first step of the hint (PDF 78).
The polynomial is a finite linear combination of monomials.
This implication only needs the given monomial integrals. -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Set

variable {a b A : ℝ} {f g : ℝ → ℝ}

lemma RiemannArea.congr (area : RiemannArea f a b A)
    (same : EqOn f g (Icc a b)) : RiemannArea g a b A := by
  obtain ⟨M, bound⟩ := area.bounded
  refine ⟨area.ordered, ⟨M, fun x hx => by rw [← same hx]; exact bound x hx⟩, ?_, ?_⟩
  · have lower : {s | ∃ h, StepArea h a b s ∧ ∀ x ∈ Icc a b, h x ≤ g x} =
        {s | ∃ h, StepArea h a b s ∧ ∀ x ∈ Icc a b, h x ≤ f x} := by
      ext s
      simp only [mem_setOf_eq]
      exact exists_congr fun h => and_congr_right fun _ =>
        forall_congr' fun x => forall_congr' fun hx => by rw [same hx]
    rw [lower]
    exact area.lower
  · have upper : {s | ∃ h, StepArea h a b s ∧ ∀ x ∈ Icc a b, g x ≤ h x} =
        {s | ∃ h, StepArea h a b s ∧ ∀ x ∈ Icc a b, f x ≤ h x} := by
      ext s
      simp only [mem_setOf_eq]
      exact exists_congr fun h => and_congr_right fun _ =>
        forall_congr' fun x => forall_congr' fun hx => by rw [same hx]
    rw [upper]
    exact area.upper

/-- Negative coefficients interchange lower and upper sums. -/
lemma RiemannArea.scale (area : RiemannArea f a b A) (r : ℝ) :
    RiemannArea (fun y => r * f y) a b (r*A) := by
  let scaled := fun y => r * f y
  have bounded : ∃ M, ∀ y ∈ Icc a b, |scaled y| ≤ M := by
    obtain ⟨K, bound⟩ := area.bounded
    refine ⟨|r| * K, fun y hy => ?_⟩
    rw [show scaled y = r * f y from rfl, abs_mul]
    exact mul_le_mul_of_nonneg_left (bound y hy) (abs_nonneg _)
  obtain ⟨lower, upper, order⟩ := darbouxBounds area.ordered bounded
  have bounds : r*A ≤ lowerDarboux scaled a b ∧ upperDarboux scaled a b ≤ r*A := by
    rcases lt_trichotomy r 0 with negative | zero | positive
    · rw [mul_comm r A, ← div_le_iff_of_neg negative, ← le_div_iff_of_neg negative]
      constructor
      · apply area.upper.2
        rintro t ⟨h, step, above⟩
        apply (div_le_iff_of_neg negative).mpr
        rw [mul_comm]
        exact lower.1 ⟨_, step.scale r, fun y hy =>
          mul_le_mul_of_nonpos_left (above y hy) negative.le⟩
      · apply area.lower.2
        rintro s ⟨h, step, below⟩
        apply (le_div_iff_of_neg negative).mpr
        rw [mul_comm]
        exact upper.1 ⟨_, step.scale r, fun y hy =>
          mul_le_mul_of_nonpos_left (below y hy) negative.le⟩
    · subst r
      have vanish : scaled = fun _ => 0 := by simp [scaled]
      rw [vanish] at lower upper
      rw [zero_mul, vanish]
      exact ⟨(RiemannArea.zero area.ordered).lower.2 lower.1,
        (RiemannArea.zero area.ordered).upper.2 upper.1⟩
    · rw [mul_comm r A, ← le_div_iff₀ positive, ← div_le_iff₀ positive]
      constructor
      · apply area.lower.2
        rintro s ⟨h, step, below⟩
        apply (le_div_iff₀ positive).mpr
        rw [mul_comm]
        exact lower.1 ⟨_, step.scale r, fun y hy =>
          mul_le_mul_of_nonneg_left (below y hy) positive.le⟩
      · apply area.upper.2
        rintro t ⟨h, step, above⟩
        apply (div_le_iff₀ positive).mpr
        rw [mul_comm]
        exact upper.1 ⟨_, step.scale r, fun y hy =>
          mul_le_mul_of_nonneg_left (above y hy) positive.le⟩
  rw [le_antisymm (order.trans bounds.2) bounds.1] at lower
  rw [le_antisymm bounds.2 (bounds.1.trans order)] at upper
  exact ⟨area.ordered, bounded, lower, upper⟩

theorem exercise_3_8_8_hint (moments : ∀ n : ℕ, RiemannArea (fun x => f x*x^n) 0 1 0)
    {P : ℝ → ℝ} (polynomial : PolynomialOn (Icc 0 1) P) :
    RiemannArea (fun x => f x*P x) 0 1 0 := by
  obtain ⟨n, c, formula⟩ := polynomial
  have integral := finiteSumArea zero_le_one (Finset.range (n+1))
    (fun k x => c k * (f x*x^k)) (fun k => c k*0) (fun k => (moments k).scale (c k))
  simp only [mul_zero, Finset.sum_const_zero] at integral
  apply integral.congr
  intro x hx
  dsimp only
  rw [formula hx, expansion, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

abbrev VanishingPolynomialMoments := @exercise_3_8_8_hint

end

end Tao.Analysis2.Chapter03
