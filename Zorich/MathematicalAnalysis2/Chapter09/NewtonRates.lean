import Zorich.MathematicalAnalysis2.Chapter09.Newton
import Zorich.MathematicalAnalysis1.Chapter05.TaylorProblems

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Function Filter Topology
open Zorich.MathematicalAnalysis1 Zorich.MathematicalAnalysis1.AppendixB

variable {f : ℝ → ℝ} {a b x r : ℝ}

-- PDF 57:15–18. From either side the first tangent meets the axis
-- on or to the right of the root. It may still overshoot b.
theorem p057_l15 (convex : ConvexOn ℝ (Icc a b) f)
    (positive : ∀ t ∈ Icc a b, 0 < deriv f t) (root : r ∈ Icc a b)
    (zero : f r = 0) (start : x ∈ Icc a b) : r ≤ NewtonStep f x := by
  rcases le_or_gt r x with right | left
  · exact ((example_9_7_3_corrected convex positive root zero ⟨right, start.2⟩).1 1).1.1
  have slope := convex.deriv_le_slope start root left
    (differentiableAt_of_deriv_ne_zero (positive x start).ne')
  rw [slope_def_field, zero, le_div_iff₀ (sub_pos.mpr left)] at slope
  unfold NewtonStep p588_l45
  rw [le_sub_comm, div_le_iff₀ (positive x start)]
  linarith

-- A start from the left is also allowed if its first intercept stays
-- in the interval. The two-cycle in Example 3 shows why this matters.
theorem exercise_9_7_3_a_corrected (convex : ConvexOn ℝ (Icc a b) f)
    (positive : ∀ t ∈ Icc a b, 0 < deriv f t) (opposite : f a * f b < 0)
    (start : x ∈ Icc a b) (stays : NewtonStep f x ≤ b) :
    let u := fun n : ℕ => (NewtonStep f)^[n] x
    ∃ r ∈ Icc a b, f r = 0 ∧ (∀ y ∈ Icc a b, f y = 0 → y = r) ∧
      (∀ n, u (n+1) ∈ Icc r (u 1) ∧ u (n+2) ≤ u (n+1)) ∧ Tendsto u atTop (𝓝 r) := by
  intro u
  obtain ⟨r, root, zero, unique, _⟩ := p055_l26 (start.1.trans start.2) positive opposite
  have first : NewtonStep f x ∈ Icc r b := ⟨p057_l15 convex positive root zero start, stays⟩
  obtain ⟨steps, limit⟩ := example_9_7_3_corrected convex positive root zero first
  exact ⟨r, root, zero, unique, fun n => ⟨(steps n).1, (steps n).2.2⟩,
    (tendsto_add_atTop_iff_nat (f := u) 1).mp limit⟩

-- Along the decreasing tail, the derivative tends to the derivative
-- at the root. Use monotonicity and Darboux to rule out a jump.
private theorem derivativeAlongTail {u : ℕ → ℝ} (convex : ConvexOn ℝ (Icc a b) f)
    (positive : ∀ t ∈ Icc a b, 0 < deriv f t) (root : r ∈ Icc a b)
    (inside : ∀ n, u n ∈ Icc r b) (limit : Tendsto u atTop (𝓝 r)) :
    Tendsto (fun n => deriv f (u n)) atTop (𝓝 (deriv f r)) := by
  have differentiable (t : ℝ) (ht : t ∈ Icc a b) :=
    differentiableAt_of_deriv_ne_zero (positive t ht).ne'
  have mono := convex.monotoneOn_deriv differentiable
  have mem (n) : u n ∈ Icc a b := ⟨root.1.trans (inside n).1, (inside n).2⟩
  have endpoint : b ∈ Icc a b := right_mem_Icc.mpr (root.1.trans root.2)
  refine tendsto_order.mpr ⟨fun c less => Eventually.of_forall fun n =>
    less.trans_le (mono root (mem n) (inside n).1), ?_⟩
  intro c larger
  rcases lt_or_ge (deriv f b) c with small | large
  · exact Eventually.of_forall fun n => (mono (mem n) endpoint (inside n).2).trans_lt small
  let d := (deriv f r + c)/2
  have between : d ∈ Icc (deriv f r) (deriv f b) := by
    unfold d
    constructor <;> linarith
  obtain ⟨s, hs, value⟩ := (Chapter05.exercise_5_3_7_a differentiable).out
    ⟨r, root, rfl⟩ ⟨b, endpoint, rfl⟩ between
  have right : r < s := by
    by_contra! left
    have bound := mono hs root left
    unfold d at value
    linarith
  filter_upwards [limit.eventually (gt_mem_nhds right)] with n smaller
  exact (mono (mem n) hs smaller.le).trans_lt (by rw [value]; unfold d; linarith)

-- PDF 57:19. Each error after the first is at most a computable
-- fraction of the preceding one. These fractions tend to zero, even
-- when an iterate lands exactly at the root.
theorem exercise_9_7_3_b_corrected (convex : ConvexOn ℝ (Icc a b) f)
    (positive : ∀ t ∈ Icc a b, 0 < deriv f t) (root : r ∈ Icc a b)
    (zero : f r = 0) (start : x ∈ Icc a b) (stays : NewtonStep f x ≤ b) :
    let u := fun n : ℕ => (NewtonStep f)^[n+1] x
    let q := fun n => 1 - deriv f r / deriv f (u n)
    (∀ n, 0 ≤ q n ∧ q n ≤ q 0 ∧ q 0 < 1) ∧
      (∀ n, 0 ≤ u (n+1) - r ∧ u (n+1) - r ≤ q n * (u n - r)) ∧
      (∀ n, u n - r ≤ (q 0)^n * (u 0 - r)) ∧ Tendsto q atTop (𝓝 0) := by
  intro u q
  have first : NewtonStep f x ∈ Icc r b := ⟨p057_l15 convex positive root zero start, stays⟩
  obtain ⟨steps, limit⟩ := example_9_7_3_corrected convex positive root zero first
  have inside (n) : u n ∈ Icc r b := ⟨(steps n).1.1, (steps n).1.2.trans stays⟩
  have mem (n) : u n ∈ Icc a b := ⟨root.1.trans (inside n).1, (inside n).2⟩
  have differentiable (t : ℝ) (ht : t ∈ Icc a b) :=
    differentiableAt_of_deriv_ne_zero (positive t ht).ne'
  have mono := convex.monotoneOn_deriv differentiable
  have rate := positive r root
  have term (n) := positive (u n) (mem n)
  have bounds (n) : 0 ≤ q n ∧ q n ≤ q 0 ∧ q 0 < 1 := by
    exact ⟨sub_nonneg.mpr ((div_le_one (term n)).mpr (mono root (mem n) (inside n).1)),
      sub_le_sub_left (div_le_div_of_nonneg_left rate.le (term n)
        (mono (mem n) (mem 0) (steps n).1.2)) _, sub_lt_self _ (div_pos rate (term 0))⟩
  have step (n) : 0 ≤ u (n+1) - r ∧ u (n+1) - r ≤ q n * (u n - r) := by
    refine ⟨sub_nonneg.mpr (inside _).1, ?_⟩
    have next : u (n+1) = NewtonStep f (u n) := iterate_succ_apply' _ _ _
    rw [next]
    rcases (inside n).1.eq_or_lt with exactRoot | beyond
    · simp [← exactRoot, NewtonStep, p588_l45, zero]
    have slope := convex.deriv_le_slope root (mem n) beyond (differentiable r root)
    rw [slope_def_field, zero, sub_zero, le_div_iff₀ (sub_pos.mpr beyond)] at slope
    have lower := div_le_div_of_nonneg_right slope (term n).le
    unfold NewtonStep p588_l45 q
    rw [sub_mul, one_mul, div_mul_eq_mul_div]
    linarith
  refine ⟨bounds, step, ?_, ?_⟩
  · intro n
    induction n with
    | zero => simp
    | succ n previous =>
      rw [pow_succ', mul_assoc]
      exact (step n).2.trans (mul_le_mul (bounds n).2.1 previous
        (sub_nonneg.mpr (inside n).1) (bounds 0).1)
  have derivative := derivativeAlongTail convex positive root inside limit
  have ratio := (tendsto_const_nhds (x := deriv f r)).div derivative rate.ne'
  simpa only [q, Pi.div_apply, div_self rate.ne', sub_self] using ratio.const_sub 1

abbrev FirstNewtonStepAboveRoot := @p057_l15
abbrev NewtonConvergesIfFirstStepStays := @exercise_9_7_3_a_corrected
abbrev NewtonGeometricAndSuperlinearBounds := @exercise_9_7_3_b_corrected

end
end Zorich.MathematicalAnalysis2.Chapter09
