import Tao.Analysis2.Chapter03.UniformRiemannLimit

/-! Theorem 3.7.1 (PDF 70). Express the increment from the base point by
the integral of the derivative, with the sign determined by the order. -/

namespace Tao.Analysis2.Chapter03

open Set

variable {a b x₀ : ℝ} {F D : ℕ → ℝ → ℝ}

/-- The derivative is relative to the interval. Each point, including
an endpoint, must be a limit of other points in the interval. -/
def IntervalPrimitive (a b : ℝ) (d f : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc a b, x ∈ closure (Icc a b \ {x}) ∧ HasDerivWithinAt f (d x) (Icc a b) x

lemma RiemannArea.singleton (g : ℝ → ℝ) (x : ℝ) : RiemannArea g x x 0 := by
  have area : StepArea g x x (0 * (x-x)) :=
    .constant le_rfl fun y hy => False.elim ((lt_irrefl x) (hy.1.trans hy.2))
  rw [zero_mul] at area
  apply area.riemann
  refine ⟨|g x|, fun y hy => ?_⟩
  rw [le_antisymm hy.2 hy.1]

lemma IntervalPrimitive.increment {d f : ℝ → ℝ} (hd : IntervalPrimitive a b d f)
    (hc : ContinuousOn d (Icc a b)) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (ordered : x ≤ y) : ClosedIntervalArea d x y (f y - f x) := by
  rw [ClosedIntervalArea, if_pos ordered]
  rcases ordered.eq_or_lt with rfl | proper
  · rw [sub_self]
    exact RiemannArea.singleton _ _
  have subset : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  exact RiemannArea.ofDerivativeWithin proper (hc.mono subset) fun t ht =>
    (hd t (subset ht)).2.mono subset

theorem p070_l21 (hd : ∀ n, 0 < n → IntervalPrimitive a b (D n) (F n))
    (hc : ∀ n, 0 < n → ContinuousOn (D n) (Icc a b)) (hx₀ : x₀ ∈ Icc a b)
    (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : x ∈ Icc a b) :
    (x₀ ≤ x → ClosedIntervalArea (D n) x₀ x (F n x - F n x₀)) ∧
    (x ≤ x₀ → ClosedIntervalArea (D n) x x₀ (-(F n x - F n x₀))) := by
  refine ⟨(hd n hn).increment (hc n hn) hx₀ hx, fun before => ?_⟩
  rw [neg_sub]
  exact (hd n hn).increment (hc n hn) hx hx₀ before

abbrev OrientedDerivativeIntegrals := @p070_l21

end Tao.Analysis2.Chapter03
