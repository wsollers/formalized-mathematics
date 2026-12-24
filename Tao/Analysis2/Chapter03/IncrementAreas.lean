import Tao.Analysis2.Chapter03.AnchoredPrimitive
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.MetricSpace.Pseudo.Real

/-! Theorem 3.7.1. Compare integrals on the segment joining two points.
At a point of continuity this also identifies the derivative of the primitive. -/

namespace Tao.Analysis2.Chapter03

open Set

variable {a b A B δ x y : ℝ} {d g f u : ℝ → ℝ}

private lemma compareAreas (first : RiemannArea d a b A) (second : RiemannArea g a b B)
    (close : ∀ z ∈ Icc a b, d z - g z ≤ δ) : A - B ≤ δ * (b-a) := by
  have bound : A - δ * (b-a) ≤ B := by
    apply sub_le_iff_le_add.mpr
    apply first.lower.2
    rintro t ⟨v, step, below⟩
    have shifted : t + -δ * (b-a) ≤ B := by
      apply second.lower.1
      refine ⟨_, step.addConstant (-δ), fun z hz => ?_⟩
      linarith [below z hz, close z hz]
    linarith
  linarith

def IncrementAreas (a b : ℝ) (d f : ℝ → ℝ) :=
  ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → RiemannArea d x y (f y - f x)

lemma IncrementAreas.compare (first : IncrementAreas a b d f)
    (second : IncrementAreas a b g u) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (close : ∀ z ∈ uIcc x y, |d z - g z| ≤ δ) :
    |(f y - f x) - (u y - u x)| ≤ δ * |y-x| := by
  have ordered (p q : ℝ) (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) (pq : p ≤ q)
      (near : ∀ z ∈ Icc p q, |d z - g z| ≤ δ) :
      |(f q - f p) - (u q - u p)| ≤ δ * (q-p) := by
    have left := first p hp q hq pq
    have right := second p hp q hq pq
    have below := compareAreas right left (δ := δ)
      (fun z hz => by linarith only [(abs_le.mp (near z hz)).1])
    exact abs_le.mpr ⟨by linarith only [below],
      compareAreas left right (fun z hz => (abs_le.mp (near z hz)).2)⟩
  rcases le_total x y with before | after
  · rw [uIcc_of_le before] at close
    rw [abs_of_nonneg (sub_nonneg.mpr before)]
    exact ordered x y hx hy before close
  · rw [uIcc_of_ge after] at close
    rw [abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr after)]
    rw [show (f y - f x) - (u y - u x) = -((f x - f y) - (u x - u y)) by ring, abs_neg]
    exact ordered y x hy hx after close

lemma IncrementAreas.constant (a b c : ℝ) :
    IncrementAreas a b (fun _ => c) (fun z => c*z) := by
  intro x _ y _ ordered
  rw [← mul_sub]
  have step : StepArea (fun _ => c) x y (c * (y-x)) := .constant ordered fun _ _ => rfl
  exact step.riemann ⟨|c|, fun _ _ => le_rfl⟩

lemma IncrementAreas.derivative (increments : IncrementAreas a b d f)
    (hx : x ∈ Icc a b) (continuous : ContinuousWithinAt d (Icc a b) x) :
    HasDerivWithinAt f (d x) (Icc a b) x := by
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε positive
  obtain ⟨δ, radius, controls⟩ := Metric.continuousWithinAt_iff.mp continuous _ (half_pos positive)
  refine ⟨δ, radius, fun y hy near => ?_⟩
  have distinct : y ≠ x := hy.2
  have bound := increments.compare (IncrementAreas.constant a b (d x)) hx hy.1
    (δ := ε/2) (fun z hz => by
      have close : dist z x < δ := by
        rw [dist_comm]
        exact (Real.dist_left_le_of_mem_uIcc hz).trans_lt (by rwa [dist_comm])
      have estimate := controls (ordConnected_Icc.uIcc_subset hx hy.1 hz) close
      simpa only [Real.dist_eq] using estimate.le)
  rw [Real.dist_eq, slope_def_field,
    show (f y - f x)/(y-x) - d x = ((f y - f x) - (d x*y - d x*x))/(y-x) by
      field_simp [sub_ne_zero.mpr distinct], abs_div]
  exact lt_of_le_of_lt ((div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr distinct))).mpr bound)
    (half_lt_self positive)

end Tao.Analysis2.Chapter03
