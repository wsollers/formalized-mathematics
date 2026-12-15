import Zoerich.MathematicalAnalysis1.Chapter04.Global
import Zoerich.MathematicalAnalysis1.Chapter05.Differential
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.FieldSimp

namespace Zoerich.MathematicalAnalysis1.AppendixB
noncomputable section
open Function Filter Topology Set

variable {a b x r : ℝ} {f : ℝ → ℝ}

-- B.3. Bisection may finish early, so the order is an upper error bound.
theorem p588_l34 (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hs : f a * f b < 0) :
    let s := fun n : ℕ => (Chapter04.halve f)^[n] (a,b)
    ∃ c ∈ Icc a b, f c = 0 ∧ ∀ n : ℕ,
      |((s n).1 + (s n).2)/2 - c| ≤ (b-a)/2 * (1/2:ℝ)^n := by
  intro s
  obtain ⟨_, widths, c, inside, _, _, _, zero⟩ := Chapter04.p180_l17 hab hf hs
  refine ⟨c, inside 0, zero, fun n => abs_le.mpr ?_⟩
  have hc : c ∈ Icc (s n).1 (s n).2 := inside n
  have hw : (s n).2 - (s n).1 ≤ (b-a)*(1/2:ℝ)^n := widths n
  constructor <;> linarith [hc.1, hc.2]
abbrev BisectionMidpointAccuracy := @p588_l34

def p588_l45 (f : ℝ → ℝ) (x : ℝ) := x - f x / deriv f x
abbrev NewtonStep := @p588_l45

-- The analytical check works also with a specified one-sided tangent.
theorem p588_l43 {d : ℝ} (hd : d ≠ 0) (y : ℝ) :
    Chapter05.TangentGraph f x d y = 0 ↔ y = x - f x / d := by
  unfold Chapter05.TangentGraph Chapter05.definition_5_1_4
  rw [eq_sub_iff_add_eq, add_comm y, ← eq_sub_iff_add_eq, div_eq_iff hd]
  rw [add_eq_zero_iff_eq_neg, show -(d * (y-x)) = (x-y) * d by ring]
abbrev TangentAxisIntersection := @p588_l43

theorem p588_l44 (u d : ℕ → ℝ) (hu : u 0 = x)
    (hf : ∀ n, HasDerivAt f (d n) (u n)) (hd : ∀ n, d n ≠ 0) :
    (∀ n, Chapter05.TangentGraph f (u n) (d n) (u (n+1)) = 0) ↔
      ∀ n : ℕ, u n = (NewtonStep f)^[n] x := by
  have step (n : ℕ) :
      Chapter05.TangentGraph f (u n) (d n) (u (n+1)) = 0 ↔
        u (n+1) = NewtonStep f (u n) := by
    rw [p588_l43 (hd n)]
    unfold NewtonStep p588_l45
    rw [(hf n).deriv]
  constructor
  · intro h n
    induction n with
    | zero => exact hu
    | succ n ih => rw [(step n).mp (h n), ih, iterate_succ_apply']
  · intro h n
    apply (step n).mpr
    rw [h (n+1), h n, iterate_succ_apply']
abbrev TangentConstructionIffNewtonOrbit := @p588_l44

private theorem convexSquareOffset (a b c : ℝ) :
    ConvexOn ℝ (Icc a b) (fun y : ℝ => y^2 - c) := by
  have h : ConvexOn ℝ univ (fun y : ℝ => y^2) := Even.convexOn_pow even_two
  exact (h.subset (subset_univ _) (convex_Icc a b)).sub (concaveOn_const c (convex_Icc a b))

private theorem squareRate (c y : ℝ) :
    HasDerivAt (fun t : ℝ => t^2 - c) (2*y) y := by
  simpa using (hasDerivAt_pow 2 y).sub_const c

-- Without a starting-side condition, even the first step can fail.
theorem p588_l37_obstruction :
    let g := fun y : ℝ => y^2 - 1
    ConvexOn ℝ (Icc 0 2) g ∧ Differentiable ℝ g ∧ g 0 * g 2 < 0 ∧
      (0 : ℝ) ∈ Icc (0:ℝ) 2 ∧ (∀ y, Chapter05.TangentGraph g 0 (deriv g 0) y ≠ 0) ∧
      (1/4 : ℝ) ∈ Icc (0:ℝ) 2 ∧ deriv g (1/4) ≠ 0 ∧ NewtonStep g (1/4) ∉ Icc (0:ℝ) 2 := by
  intro g
  have d (y : ℝ) : deriv g y = 2*y := (squareRate 1 y).deriv
  refine ⟨convexSquareOffset _ _ _, fun y => (squareRate 1 y).differentiableAt,
    by norm_num [g], by norm_num, ?_, by norm_num, by rw [d]; norm_num, ?_⟩
  · intro y
    rw [d]
    norm_num [Chapter05.TangentGraph, Chapter05.definition_5_1_4, g]
  · unfold NewtonStep p588_l45
    rw [d]
    norm_num [g]
abbrev HorizontalTangentAndEscapingStep := @p588_l37_obstruction

-- Start on the increasing side of a simple zero of a convex function.
theorem p588_l37_corrected (hrx : r ≤ x) (hr : f r = 0) (hp : 0 < deriv f r)
    (hc : ConvexOn ℝ (Icc r x) f) (hd : ∀ y ∈ Icc r x, DifferentiableAt ℝ f y) :
    let u := fun n : ℕ => (NewtonStep f)^[n] x
    (∀ n, u n ∈ Icc r x ∧ 0 < deriv f (u n) ∧ u (n+1) ≤ u n) ∧
      Tendsto u atTop (𝓝 r) := by
  intro u
  have left : r ∈ Icc r x := ⟨le_rfl, hrx⟩
  have right : x ∈ Icc r x := ⟨hrx, le_rfl⟩
  have mono := hc.monotoneOn_deriv hd
  have pos (y) (hy : y ∈ Icc r x) := hp.trans_le (mono left hy hy.1)
  have step (y) (hy : y ∈ Icc r x) :
      NewtonStep f y ∈ Icc r y ∧
        NewtonStep f y - r ≤ (1 - deriv f r / deriv f x) * (y-r) := by
    rcases hy.1.eq_or_lt with eq | lt
    · subst y
      simp [NewtonStep, p588_l45, hr]
    have l := hc.deriv_le_slope left hy lt (hd r left)
    have h := hc.slope_le_deriv left hy lt (hd y hy)
    rw [slope_def_field, hr, sub_zero, le_div_iff₀ (sub_pos.mpr lt)] at l
    rw [slope_def_field, hr, sub_zero, div_le_iff₀ (sub_pos.mpr lt)] at h
    have fy : 0 ≤ f y := (mul_pos hp (sub_pos.mpr lt)).le.trans l
    have high := (div_le_iff₀ (pos y hy)).mpr (h.trans_eq (mul_comm _ _))
    have low : deriv f r / deriv f x * (y-r) ≤ f y / deriv f y := by
      rw [div_mul_eq_mul_div]
      exact div_le_div₀ fy l (pos y hy) (mono hy right hy.2)
    unfold NewtonStep p588_l45
    refine ⟨⟨by linarith, sub_le_self _ (div_nonneg fy (pos y hy).le)⟩, ?_⟩
    rw [sub_mul, one_mul]
    linarith
  have recu (n : ℕ) : u (n+1) = NewtonStep f (u n) := iterate_succ_apply' _ _ _
  have mem (n : ℕ) : u n ∈ Icc r x := by
    induction n with
    | zero => exact right
    | succ n ih =>
      rw [recu]
      exact Icc_subset_Icc le_rfl ih.2 (step _ ih).1
  refine ⟨fun n => ⟨mem n, pos _ (mem n), by rw [recu]; exact (step _ (mem n)).1.2⟩, ?_⟩
  let q := 1 - deriv f r / deriv f x
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_one (pos x right)).mpr (mono left right hrx))
  have hq' : q < 1 := sub_lt_self _ (div_pos hp (pos x right))
  have bound (n : ℕ) : u n - r ≤ q^n * (x-r) := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      rw [recu, pow_succ', mul_assoc]
      exact (step _ (mem n)).2.trans (mul_le_mul_of_nonneg_left ih hq)
  have t : Tendsto (fun n : ℕ => r + q^n * (x-r)) atTop (𝓝 r) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const (x-r)).const_add r
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun n => (mem n).1) (fun n => by linarith [bound n])
abbrev ConvexNewtonFromIncreasingSide := @p588_l37_corrected

-- Even at a simple zero, unscaled decimal-place doubling need not hold.
theorem p588_l40_obstruction :
    let g := fun y : ℝ => y^2 - (1/1000:ℝ)^2
    let z : ℝ := 1/1000
    let y : ℝ := 1/100
    ConvexOn ℝ (Icc 0 1) g ∧ Differentiable ℝ g ∧ g 0 * g 1 < 0 ∧
      g z = 0 ∧ deriv g z ≠ 0 ∧ y ∈ Icc (0:ℝ) 1 ∧ deriv g y ≠ 0 ∧
      |y-z| < (1/10:ℝ)^2 ∧ (1/10:ℝ)^4 < |NewtonStep g y - z| := by
  intro g z y
  have d (t : ℝ) : deriv g t = 2*t := (squareRate _ t).deriv
  refine ⟨convexSquareOffset _ _ _, fun t => (squareRate _ t).differentiableAt,
    by norm_num [g], by norm_num [g, z], by rw [d]; norm_num [z], by norm_num [y],
    by rw [d]; norm_num [y], by norm_num [y,z], ?_⟩
  unfold NewtonStep p588_l45
  rw [d]
  norm_num [g, y, z]
abbrev DecimalDoublingFailsAtSimpleRoot := @p588_l40_obstruction

-- At a multiple zero even a local quadratic estimate can fail.
theorem p588_l41_obstruction :
    let g := fun y : ℝ => y^2
    ConvexOn ℝ univ g ∧ Differentiable ℝ g ∧ g 0 = 0 ∧
      ∀ C ε : ℝ, 0 < C → 0 < ε → ∃ y ∈ Ioo (0:ℝ) ε,
        deriv g y ≠ 0 ∧ NewtonStep g y = y/2 ∧ C*y^2 < |NewtonStep g y| := by
  intro g
  refine ⟨Even.convexOn_pow even_two, fun y => (hasDerivAt_pow 2 y).differentiableAt,
    by norm_num [g], ?_⟩
  intro C ε hC hε
  let y := min (ε/2) (1/(4*C))
  have hy : 0 < y := lt_min (by positivity) (by positivity)
  have small : y < ε := (min_le_left _ _).trans_lt (by linarith)
  have bound : y * (4*C) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 4*C)).mp (min_le_right _ _)
  have d : deriv g y = 2*y := by simpa [g] using (hasDerivAt_pow 2 y).deriv
  have step : NewtonStep g y = y/2 := by
    unfold NewtonStep p588_l45
    rw [d]
    change y - y^2 / (2*y) = _
    field_simp
    <;> ring
  refine ⟨y, ⟨hy, small⟩, by rw [d]; positivity, step, ?_⟩
  rw [step, abs_of_pos (by positivity : 0 < y/2)]
  nlinarith [mul_le_mul_of_nonneg_right bound hy.le]
abbrev MultipleZeroDefeatsQuadraticBound := @p588_l41_obstruction

end
end Zoerich.MathematicalAnalysis1.AppendixB
