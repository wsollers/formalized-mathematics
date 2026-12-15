import Zoerich.MathematicalAnalysis1.AppendixB.Tangents
import Zoerich.MathematicalAnalysis1.Chapter01.Composition
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Zoerich.MathematicalAnalysis1.AppendixB
noncomputable section
open Function Filter Topology Set Real

-- B.3. Work directly with x^m - a so that both signs are testable.
private theorem powerRate (m : ℕ) (a x : ℝ) :
    HasDerivAt (fun t : ℝ => t^m - a) ((m:ℝ) * x^(m-1)) x :=
  (hasDerivAt_pow m x).sub_const a

theorem p589_l04_obstruction :
    let f := fun x : ℝ => x^3 - 8
    f 2 = 0 ∧ deriv f 2 ≠ 0 ∧ NewtonStep f 2 = 2 ∧
      NewtonStep f 2 ≠ 1/3 * ((3-1)*2 - 8/2^(3-1:ℕ)) := by
  intro f
  have d : deriv f 2 = 12 := (powerRate 3 8 2).deriv.trans (by norm_num)
  unfold NewtonStep p588_l45
  rw [d]
  norm_num [f]
abbrev PrintedPowerStepMovesCubeRoot := @p589_l04_obstruction

theorem p589_l04_corrected (m : ℕ) (hm : 0 < m) (a x : ℝ) (hx : x^(m-1) ≠ 0) :
    let f := fun t : ℝ => t^m - a
    deriv f x ≠ 0 ∧ NewtonStep f x =
      1/(m:ℝ) * (((m:ℝ)-1)*x + a/x^(m-1)) := by
  intro f
  have d : deriv f x = (m:ℝ)*x^(m-1) := (powerRate m a x).deriv
  have ne : (m:ℝ) ≠ 0 := by positivity
  refine ⟨by rw [d]; exact mul_ne_zero ne hx, ?_⟩
  unfold NewtonStep p588_l45
  rw [d]
  have power : x^m = x^(m-1)*x := by rw [← pow_succ, Nat.sub_add_cancel hm]
  dsimp only [f]
  rw [power]
  field_simp
  <;> ring
abbrev PowerNewtonPlusSign := @p589_l04_corrected

private theorem convexPower (a : ℝ) (m : ℕ) :
    ConvexOn ℝ (Ici 0) (fun t : ℝ => t^m - a) :=
  (convexOn_pow m).sub (concaveOn_const a (convex_Ici _))

-- Whichever side the initial guess is on, the first tangent puts us above the root.
theorem p589_l05 (m : ℕ) (hm : 0 < m) {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    let f := fun t : ℝ => t^m - a
    let u := fun n : ℕ => (NewtonStep f)^[n] x
    (∀ n : ℕ, 0 < u n ∧ u (n+1) =
      1/(m:ℝ) * (((m:ℝ)-1)*u n + a/(u n)^(m-1))) ∧
      Tendsto u atTop (𝓝 (a^((m:ℝ)⁻¹))) := by
  intro f u
  let r := a^((m:ℝ)⁻¹)
  have hr : 0 < r := rpow_pos_of_pos ha _
  have zero : f r = 0 := sub_eq_zero.mpr (rpow_inv_natCast_pow ha.le hm.ne')
  have d (y : ℝ) : DifferentiableAt ℝ f y := (powerRate m a y).differentiableAt
  have pos (y : ℝ) (hy : 0 < y) : 0 < deriv f y := by
    rw [show deriv f y = _ from (powerRate m a y).deriv]
    positivity
  have hc : ConvexOn ℝ (Ici 0) f := convexPower a m
  have support : f x ≤ (x-r) * deriv f x := by
    rcases lt_trichotomy r x with l | e | l
    · have h := hc.slope_le_deriv (mem_Ici.mpr hr.le) (mem_Ici.mpr hx.le) l (d x)
      rw [slope_def_field, zero, div_le_iff₀ (sub_pos.mpr l)] at h
      exact (by simpa only [sub_zero] using h : f x ≤ deriv f x * (x-r)).trans_eq (mul_comm _ _)
    · rw [← e, zero, sub_self, zero_mul]
    · have h := hc.deriv_le_slope (mem_Ici.mpr hx.le) (mem_Ici.mpr hr.le) l (d x)
      rw [slope_def_field, zero, le_div_iff₀ (sub_pos.mpr l)] at h
      rw [zero_sub, ← neg_sub x r, mul_neg, neg_le_neg_iff] at h
      exact h.trans_eq (mul_comm _ _)
  have first : r ≤ NewtonStep f x := by
    unfold NewtonStep p588_l45
    linarith [(div_le_iff₀ (pos x hx)).mpr support]
  obtain ⟨tail, t⟩ := p588_l37_corrected first zero (pos r hr)
    (hc.subset (fun _ hy => hr.le.trans hy.1) (convex_Icc _ _)) (fun y _ => d y)
  have positive (n : ℕ) : 0 < u n := by
    cases n with
    | zero => exact hx
    | succ n =>
      change 0 < (NewtonStep f)^[n+1] x
      rw [iterate_succ_apply]
      exact hr.trans_le (tail n).1.1
  constructor
  · intro n
    refine ⟨positive n, (iterate_succ_apply' (NewtonStep f) n x).trans ?_⟩
    exact (p589_l04_corrected m hm a (u n) (pow_ne_zero _ (positive n).ne')).2
  · apply (tendsto_add_atTop_iff_nat (f := u) 1).mp
    simpa only [u, iterate_succ_apply] using t
abbrev PositiveRadicalIteration := @p589_l05

theorem p589_l16_obstruction :
    let f := fun t : ℝ => t^2 - 2
    deriv f 1 = 2 ∧ NewtonStep f 1 = 3/2 ∧ NewtonStep f 1 ≠ (1 - 2/1)/2 := by
  intro f
  have d : deriv f 1 = 2 := by simpa [f] using (powerRate 2 2 1).deriv
  unfold NewtonStep p588_l45
  rw [d]
  norm_num [f]
abbrev PrintedSquareStepHasWrongSign := @p589_l16_obstruction

theorem p589_l16_corrected {x : ℝ} (hx : 0 < x) :
    let u := fun n : ℕ => (NewtonStep (fun t : ℝ => t^2 - 2))^[n] x
    (∀ n, 0 < u n ∧ u (n+1) = (u n + 2/u n)/2 ∧
      u (n+1) - √2 = (u n - √2)^2 / (2*u n)) ∧ Tendsto u atTop (𝓝 (√2)) := by
  intro u
  let g := fun y : ℝ => (y + 2/y)/2
  have rule := Chapter01.p039_l31 2 x (by norm_num) hx
  have eq (n : ℕ) : u n = g^[n] x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h : 0 < u n := ih.symm ▸ (show 0 < g^[n] x from (rule n).1)
      have e := (p589_l04_corrected 2 (by decide) 2 (u n) (pow_ne_zero _ h.ne')).2
      rw [show u (n+1) = NewtonStep (fun t : ℝ => t^2 - 2) (u n) from iterate_succ_apply' _ _ _,
        e, ih, iterate_succ_apply' g]
      norm_num [g]
      <;> ring
  constructor
  · intro n
    rw [eq (n+1), eq n]
    have p : 0 < g^[n] x := (rule n).1
    refine ⟨p, (rule n).2, ?_⟩
    rw [iterate_succ_apply' g]
    change (g^[n] x + 2/g^[n] x)/2 - √2 = _
    field_simp
    <;> nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  · rw [show u = fun n => g^[n] x from funext eq]
    exact Chapter01.p039_l41 2 x (by norm_num) hx
abbrev SquareRootTwoNewtonOrbit := @p589_l16_corrected

-- Compare guaranteed errors, not the distance to an accidentally exact midpoint.
theorem p588_l35 :
    let f := fun t : ℝ => t^2 - 2
    let u := fun n : ℕ => (NewtonStep f)^[n] (3/2)
    ConvexOn ℝ (Icc 0 2) f ∧ Differentiable ℝ f ∧ f 0 * f 2 < 0 ∧
      ∀ n : ℕ, |u n - √2| ≤ (1/2:ℝ)^(2^n:ℕ) ∧ (1/2:ℝ)^(2^n:ℕ) < (1/2:ℝ)^n := by
  intro f u
  have cv : ConvexOn ℝ (Icc 0 2) f :=
    (convexPower 2 2).subset (fun _ hy => hy.1) (convex_Icc _ _)
  refine ⟨cv, fun t => (powerRate 2 2 t).differentiableAt, by norm_num [f], ?_⟩
  have hs := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hr : 1 ≤ √2 := by nlinarith [sqrt_nonneg 2]
  have recu (n : ℕ) : 0 < u n ∧ u (n+1) - √2 = (u n - √2)^2 / (2*u n) := by
    have h := (p589_l16_corrected (by norm_num : (0:ℝ) < 3/2)).1 n
    exact ⟨h.1, h.2.2⟩
  have above (n : ℕ) : √2 ≤ u n := by
    cases n with
    | zero => change √2 ≤ (3/2:ℝ); nlinarith
    | succ n =>
      rw [← sub_nonneg, (recu n).2]
      exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (recu n).1.le)
  intro n
  refine ⟨?_, (pow_lt_pow_iff_right_of_lt_one₀ (by norm_num : (0:ℝ) < 1/2)
    (by norm_num)).mpr Nat.lt_two_pow_self⟩
  induction n with
  | zero =>
    rw [abs_of_nonneg (sub_nonneg.mpr (above 0))]
    change (3/2:ℝ) - √2 ≤ _
    norm_num
    <;> linarith
  | succ n ih =>
    rw [abs_of_nonneg (sub_nonneg.mpr (above (n+1))), (recu n).2,
      pow_succ (2:ℕ) n, pow_mul]
    exact (div_le_self (sq_nonneg _) (by linarith [above n] : 1 ≤ 2*u n)).trans
      (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ih 2)
abbrev QuadraticSpeedVersusHalving := @p588_l35

end
end Zoerich.MathematicalAnalysis1.AppendixB
