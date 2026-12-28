import Zorich.MathematicalAnalysis2.Chapter10.DescentCycloidCoordinates

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

-- PDF 111:11–13. For nonzero scale the zero-depth parameter
-- values are exactly the integral multiples of a full turn.
theorem cycloidDepthZero {a : ℝ} (nonzero : a ≠ 0) (t : ℝ) :
    cycloidDepth a t = 0 ↔ ∃ k : ℤ, t = k * (2 * Real.pi) := by
  rw [cycloidDepth, mul_eq_zero, or_iff_right nonzero, sub_eq_zero, eq_comm,
    Real.cos_eq_one_iff]
  exact exists_congr fun _ => eq_comm

-- Replace the old parameter by t + t₀. Periodicity removes
-- t₀ in the trigonometric terms. Its linear contribution is
-- absorbed into the horizontal translation.
theorem cycloidParameterShift {a t₀ : ℝ} (nonzero : a ≠ 0)
    (release : cycloidDepth a t₀ = 0) (b t : ℝ) :
    cycloidDepth a (t + t₀) = cycloidDepth a t ∧
    cycloidHorizontal a b (t + t₀) = cycloidHorizontal a (b + a * t₀) t := by
  obtain ⟨k, rfl⟩ := (cycloidDepthZero nonzero t₀).mp release
  unfold cycloidDepth cycloidHorizontal
  rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  exact ⟨rfl, by ring⟩

-- The new parameter zero labels P₀ = (0,0), and every other
-- point is retained under the same translation of the parameter.
theorem p111_l11 {a b t₀ : ℝ} (nonzero : a ≠ 0) (release : cycloidDepth a t₀ = 0)
    (origin : cycloidHorizontal a b t₀ = 0) :
    (∃ k : ℤ, t₀ = k * (2 * Real.pi)) ∧
    ∃ shift : ℝ, cycloidDepth a 0 = 0 ∧ cycloidHorizontal a shift 0 = 0 ∧
      ∀ t, cycloidDepth a (t + t₀) = cycloidDepth a t ∧
        cycloidHorizontal a b (t + t₀) = cycloidHorizontal a shift t := by
  have translated := cycloidParameterShift nonzero release b
  have start := translated 0
  rw [zero_add, release, origin] at start
  exact ⟨(cycloidDepthZero nonzero t₀).mp release, b + a * t₀,
    start.1.symm, start.2.symm, translated⟩

abbrev CycloidParameterAtRelease := @p111_l11

end
end Zorich.MathematicalAnalysis2.Chapter10
