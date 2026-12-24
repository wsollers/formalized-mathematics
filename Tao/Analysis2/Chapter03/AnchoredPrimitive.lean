import Tao.Analysis2.Chapter03.OrientedIntegrals
import Tao.Analysis2.Chapter03.UniformContinuityLimits

/-! Theorem 3.7.1 (PDF 70). Integrate the limiting derivative from a to
the argument and subtract the same integral at the base point. -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Set

variable {a b x₀ L : ℝ} {F D : ℕ → ℝ → ℝ} {g : ℝ → ℝ}

theorem p070_l39 (hc : ∀ n, 0 < n → ContinuousOn (D n) (Icc a b))
    (ht : UniformOnSet (Icc a b) D g) : ContinuousOn g (Icc a b) := by
  apply continuousOn_iff_continuous_restrict.mpr
  apply continuousBridge.mp
  exact corollary_3_3_2 example_1_1_4 ht (fun n hn =>
    continuousBridge.mpr (continuousOn_iff_continuous_restrict.mp (hc n hn)))

abbrev LimitingDerivativeContinuous := @p070_l39

def p070_l42 (a x₀ L : ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  L - lowerDarboux g a x₀ + lowerDarboux g a x

abbrev AnchoredPrimitive := p070_l42

theorem anchoredValue (a x₀ L : ℝ) (g : ℝ → ℝ) : AnchoredPrimitive a x₀ L g x₀ = L := by
  rw [AnchoredPrimitive,p070_l42,sub_add_cancel]

/-- Integrate on a subinterval using the uniform limit theorem. -/
theorem limitDerivativeArea (hd : ∀ n, 0 < n → IntervalPrimitive a b (D n) (F n))
    (hc : ∀ n, 0 < n → ContinuousOn (D n) (Icc a b)) (ht : UniformOnSet (Icc a b) D g)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (ordered : x ≤ y) :
    RiemannArea g x y (lowerDarboux g x y) ∧
    ConvergesIn RealDistance 1 (fun n => F n y - F n x) (lowerDarboux g x y) := by
  have restricted : UniformOnSet (Icc x y) D g := by
    intro ε positive
    obtain ⟨N, hN, near⟩ := ht ε positive
    refine ⟨N, hN, fun n hn z => ?_⟩
    exact near n hn ⟨z, Icc_subset_Icc hx.1 hy.2 z.property⟩
  obtain ⟨A, area, limit⟩ := theorem_3_6_1 (F := D) (s := fun n => F n y - F n x)
    (fun n hn => (p070_l21 hd hc hx n hn y hy).1 ordered) restricted
  rw [ClosedIntervalArea, if_pos ordered] at area
  have equal : A = lowerDarboux g x y :=
    area.lower.unique (darbouxBounds ordered area.bounded).1
  rw [← equal]
  exact ⟨area, limit⟩

/-- Both lower integrals used in the definition are Riemann integrals. -/
theorem anchoredIntegrals (hd : ∀ n, 0 < n → IntervalPrimitive a b (D n) (F n))
    (hc : ∀ n, 0 < n → ContinuousOn (D n) (Icc a b)) (ht : UniformOnSet (Icc a b) D g)
    (hx₀ : x₀ ∈ Icc a b) {x : ℝ} (hx : x ∈ Icc a b) :
    RiemannArea g a x₀ (lowerDarboux g a x₀) ∧
    RiemannArea g a x (lowerDarboux g a x) := by
  have left : a ∈ Icc a b := ⟨le_rfl, hx₀.1.trans hx₀.2⟩
  exact ⟨(limitDerivativeArea hd hc ht left hx₀ hx₀.1).1,
    (limitDerivativeArea hd hc ht left hx hx.1).1⟩

end

end Tao.Analysis2.Chapter03
