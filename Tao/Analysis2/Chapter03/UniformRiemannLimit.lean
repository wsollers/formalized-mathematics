import Tao.Analysis2.Chapter03.DarbouxComparison

/-! Theorem 3.6.1 (PDF 67–68). The Darboux gap vanishes, so the lower
integral gives both the integral of the limit and the limit of the integrals. -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Set

variable {a b : ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}

/-- Riemann area on the set [a,b]. If b < a the set is empty. -/
def ClosedIntervalArea (f : ℝ → ℝ) (a b L : ℝ) : Prop :=
  if a ≤ b then RiemannArea f a b L else L = 0

theorem theorem_3_6_1 (h : ∀ n, 0 < n → ClosedIntervalArea (F n) a b (s n))
    (ht : UniformOnSet (Icc a b) F f) :
    ∃ A, ClosedIntervalArea f a b A ∧ ConvergesIn RealDistance 1 s A := by
  by_cases ordered : a ≤ b
  · simp only [ClosedIntervalArea, if_pos ordered] at h ⊢
    have bounded := p067_l19 h ht
    obtain ⟨lower, upper, order⟩ := darbouxBounds ordered bounded
    have equal : upperDarboux f a b = lowerDarboux f a b := by
      refine le_antisymm ?_ order
      by_contra! gap
      obtain ⟨δ, positive, small⟩ := exists_pos_mul_lt (sub_pos.mpr gap) (2 * (b-a))
      have estimate := (p067_l62 h ht positive).2
      linarith only [small, estimate]
    rw [equal] at upper
    refine ⟨lowerDarboux f a b, ⟨ordered, bounded, lower, upper⟩, ?_⟩
    intro ε positive
    obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt positive (b-a)
    obtain ⟨N, hN, error⟩ := p067_l75 h ht hδ
    refine ⟨N, by omega, fun n hn => ?_⟩
    change |s n - lowerDarboux f a b| ≤ ε
    rw [mul_comm] at small
    exact (error n hn).trans small.le
  · simp only [ClosedIntervalArea, if_neg ordered] at h ⊢
    refine ⟨0, rfl, fun ε positive => ⟨1, le_rfl, fun n hn => ?_⟩⟩
    rw [h n hn, example_1_1_4.self]
    exact positive.le

abbrev UniformLimitIntegral := @theorem_3_6_1
abbrev p068_l11 := @theorem_3_6_1
abbrev InterchangeUniformLimitAndIntegral := @p068_l11

end

end Tao.Analysis2.Chapter03
