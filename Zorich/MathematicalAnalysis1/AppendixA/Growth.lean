import Zorich.MathematicalAnalysis1.Chapter05.Laws
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Zorich.MathematicalAnalysis1.AppendixA
noncomputable section
open Set Filter Topology Real

-- A.3. Neither an inconsistent nor an indeterminate scalar equation is lost.
theorem p580_l09 (a b x : ℝ) :
    a*x = b ↔ (a = 0 ∧ b = 0) ∨ (a ≠ 0 ∧ x = b/a) := by
  by_cases ha : a = 0
  · simp [ha, eq_comm]
  simp [ha, eq_div_iff ha, mul_comm]
abbrev ScalarBalanceCases := @p580_l09

theorem p580_l11 (x y : ℝ) :
    2*x + y = 1 ∧ x - y = 2 ↔ x = 1 ∧ y = -1 := by
  constructor
  · rintro ⟨h, k⟩
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    norm_num
abbrev TwoUnknownBalances := @p580_l11

theorem p580_l24 (one two : ℕ → ℕ) (h : one 0 = 1) (j : two 0 = 2)
    (r : ∀ n, one (n+1) = 2 * one n) (s : ∀ n, two (n+1) = 2 * two n) :
    (∀ n, one n = 2^n ∧ two n = one (n+1)) ∧
    two 59 = one 60 ∧ ∀ n < 59, two n < one 60 := by
  have step (n : ℕ) : one n = 2^n ∧ two n = one (n+1) := by
    induction n with
    | zero => exact ⟨h.trans (pow_zero _).symm, by rw [j, r 0, h, mul_one]⟩
    | succ n ih =>
      exact ⟨(r n).trans ((congrArg (2 * ·) ih.1).trans (pow_succ' 2 n).symm),
        (s n).trans ((congrArg (2 * ·) ih.2).trans (r (n+1)).symm)⟩
  refine ⟨step, (step 59).2, fun n hn => ?_⟩
  rw [(step n).2, (step (n+1)).1, (step 60).1]
  exact (pow_lt_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mpr (Nat.succ_lt_succ hn)
abbrev GlassFirstFilledAtFiftyNine := @p580_l24

variable {x : ℝ → ℝ} {k M t x₀ : ℝ}

-- (A.1). Existence and identification of every solution up to the observation time.
theorem example_a_3_1 (k x₀ : ℝ) :
    let X := fun t : ℝ => x₀ * exp (k*t)
    X 0 = x₀ ∧ (∀ t, HasDerivAt X (k*X t) t) ∧
      ∀ (x : ℝ → ℝ) (t : ℝ), 0 ≤ t → x 0 = x₀ →
        (∀ u ∈ Icc 0 t, HasDerivAt x (k*x u) u) → x t = X t := by
  refine ⟨by simp, fun t => ?_, fun x t ht h hx => ?_⟩
  · convert! (((hasDerivAt_id' t).const_mul k).exp.const_mul x₀) using 1
    ring
  · rw [Chapter05.p316_l32 ht hx, h]
abbrev BiomassInitialValueLaw := @example_a_3_1

-- The time argument may be suppressed, not the differentiability condition.
theorem p581_l04 (F : ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    (∀ t, HasDerivAt u (F t (u t)) t) ↔
      Differentiable ℝ u ∧ deriv u = fun t => F t (u t) := by
  constructor
  · exact fun h => ⟨fun t => (h t).differentiableAt, funext fun t => (h t).deriv⟩
  · rintro ⟨h, hd⟩ t
    simpa only [hd] using (h t).hasDerivAt
abbrev FirstOrderEquationNotation := @p581_l04

-- Problem 1. The ODE is an interpolation; a discrete doubling rule alone is not one.
theorem problem_a_3_1 (x₀ : ℝ) (hx : x₀ ≠ 0) :
    (∀ (x : ℝ → ℝ) (k : ℝ), x 0 = x₀ →
      (∀ u ∈ Icc (0:ℝ) 1, HasDerivAt x (k*x u) u) → (x 1 = 2*x₀ ↔ k = log 2)) ∧
    let X := fun t : ℝ => x₀ * exp (log 2*t)
    X 0 = x₀ ∧ (∀ t, HasDerivAt X (log 2*X t) t) ∧
      ∀ n : ℕ, X n = x₀ * 2^n := by
  have sol := example_a_3_1 (log 2) x₀
  refine ⟨fun x k h hd => ?_, sol.1, sol.2.1, fun n => ?_⟩
  · rw [Chapter05.p316_l32 zero_le_one hd, h, mul_one, mul_comm 2 x₀, mul_right_inj' hx]
    simpa only [exp_log (by norm_num : (0:ℝ) < 2)] using
      (exp_eq_exp (x := k) (y := log 2))
  · dsimp
    rw [mul_comm (log 2), exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 2)]
abbrev DoublingCultureCalibration := @problem_a_3_1

-- It is the per-unit rate that falls as resources are used up.
theorem p581_l22 (hk : 0 < k) (hM : 0 < M) :
    StrictAnti (fun y : ℝ => k*(1-y/M)) ∧
    ∀ y ∈ Icc 0 M, k*y*(1-y/M) ∈ Icc 0 (k*y) := by
  constructor
  · exact fun _ _ h => mul_lt_mul_of_pos_left
      (sub_lt_sub_left (div_lt_div_of_pos_right h hM) 1) hk
  · intro y hy
    have hky := mul_nonneg hk.le hy.1
    exact ⟨mul_nonneg hky (sub_nonneg.mpr ((div_le_one hM).mpr hy.2)),
      mul_le_of_le_one_right hky (sub_le_self _ (div_nonneg hy.1 hM.le))⟩
abbrev DecliningPerUnitRate := @p581_l22

-- Example 2. Normalize the unused capacity before multiplying the original rate.
theorem example_a_3_2 (hM : 0 < M) (k : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    HasDerivAt x (k*x t*((M-x t)/M)) t ↔ HasDerivAt x (k*x t*(1-x t/M)) t := by
  rw [sub_div, div_self hM.ne']
abbrev CapacityLimitedGrowth := @example_a_3_2

theorem p581_l36 (hk : 0 < k) (hM : 0 < M) :
    let F := fun x : ℝ => k*x*(1-x/M)
    Tendsto (fun x => F x/(k*x)) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto F (𝓝 M) (𝓝 0) ∧ F M = 0 := by
  have hc : Continuous (fun x : ℝ => 1-x/M) := by fun_prop
  have sat : k*M*(1-M/M) = 0 := by rw [div_self hM.ne']; ring
  refine ⟨?_, ?_, sat⟩
  · have lim : Tendsto (fun x : ℝ => 1-x/M) (𝓝[>] 0) (𝓝 1) := by
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    apply lim.congr'
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact (mul_div_cancel_left₀ _ (mul_pos hk hx).ne').symm
  · have cont : Continuous (fun x : ℝ => k*x*(1-x/M)) := by fun_prop
    simpa only [sat] using cont.tendsto M
abbrev DiluteAndSaturatedRates := @p581_l36

-- A common estimate for uniqueness here and terminal-speed bounds below.
lemma decreasingMagnitude {w d : ℝ → ℝ} (ht : 0 ≤ t)
    (h : ∀ u ∈ Icc 0 t, HasDerivAt w (d u) u)
    (hs : ∀ u ∈ Icc 0 t, w u*d u ≤ 0) : |w t| ≤ |w 0| := by
  have hd (u) (hu : u ∈ Icc 0 t) :
      HasDerivAt (fun z => w z ^ 2) (2 * (w u * d u)) u := by
    convert! (h u hu).pow 2 using 1
    norm_num <;> ring
  have ha : AntitoneOn (fun z => w z ^ 2) (Icc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [(hd u (interior_subset hu)).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hs u (interior_subset hu)))
  exact sq_le_sq.mp (ha ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)

-- The formula also covers the equilibria 0 and M, without dividing by either gap.
theorem p581_l39 (hk : 0 < k) (hM : 0 < M) (h₀ : x₀ ∈ Icc 0 M) :
    let X := fun t : ℝ => M*x₀ / (x₀ + (M-x₀)*exp (-(k*t)))
    X 0 = x₀ ∧ (∀ u, X u ∈ Icc 0 M ∧ HasDerivAt X (k*X u*(1-X u/M)) u) ∧
      ∀ (x : ℝ → ℝ) (t : ℝ), 0 ≤ t → x 0 = x₀ →
        (∀ u ∈ Icc 0 t, 0 ≤ x u ∧ HasDerivAt x (k*x u*(1-x u/M)) u) → x t = X t := by
  intro X
  have hx := h₀.1
  have hm := sub_nonneg.mpr h₀.2
  have den (u : ℝ) : 0 < x₀ + (M-x₀)*exp (-(k*u)) := by
    rcases hx.eq_or_lt with e | p
    · rw [← e, sub_zero, zero_add]
      exact mul_pos hM (exp_pos _)
    exact add_pos_of_pos_of_nonneg p (mul_nonneg hm (exp_pos _).le)
  have init : X 0 = x₀ := by
    simp [X, show x₀+(M-x₀) = M by ring, mul_div_cancel_left₀ _ hM.ne']
  have sol (u : ℝ) : X u ∈ Icc 0 M ∧ HasDerivAt X (k*X u*(1-X u/M)) u := by
    refine ⟨⟨div_nonneg (mul_nonneg hM.le hx) (den u).le, (div_le_iff₀ (den u)).mpr ?_⟩, ?_⟩
    · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (mul_nonneg hm (exp_pos _).le)) hM.le
    · have d := ((((hasDerivAt_id' u).const_mul k).neg.exp).const_mul (M-x₀)).const_add x₀
      have ne := (den u).ne'
      convert! (hasDerivAt_const u (M*x₀)).div d ne using 1
      dsimp [X]
      field_simp [ne, hM.ne'] <;> ring
  refine ⟨init, sol, fun x t ht hi h => ?_⟩
  let w := fun u => (x u-X u)*exp (-(k*u))
  let d := fun u => -(k/M)*(x u+X u)*w u
  have hw (u) (hu : u ∈ Icc 0 t) : HasDerivAt w (d u) u := by
    convert! ((h u hu).2.sub (sol u).2).mul (((hasDerivAt_id' u).const_mul k).neg.exp) using 1
    dsimp [w, d]; ring
  have bound : |w t| ≤ |w 0| := decreasingMagnitude ht hw (by
    intro u hu
    rw [show w u*d u = -(k/M)*(x u+X u)*(w u)^2 by dsimp [d]; ring]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_pos hk hM).le)
        (add_nonneg (h u hu).1 (sol u).1.1)) (sq_nonneg _))
  rw [show w 0 = 0 by simp [w, hi, init], abs_zero, abs_nonpos_iff] at bound
  exact sub_eq_zero.mp ((mul_eq_zero.mp bound).resolve_right (exp_ne_zero _))
abbrev LogisticInitialValueLaw := @p581_l39

-- Problem 2. A positive cooling coefficient gives a *negative* rate of excess.
theorem problem_a_3_2 {c : ℝ} (hc : 0 < c) (C T₀ : ℝ) :
    let T := fun u : ℝ => C + (T₀-C)*exp (-c*u)
    T 0 = T₀ ∧ (∀ u, HasDerivAt T (-c*(T u-C)) u) ∧
      (∀ (y : ℝ → ℝ) (t : ℝ), 0 ≤ t → y 0 = T₀ →
        (∀ u ∈ Icc 0 t, HasDerivAt y (-c*(y u-C)) u) → y t = T t) ∧
      Tendsto T atTop (𝓝 C) := by
  refine ⟨by simp, fun u => ?_, fun y t ht h hy => ?_, ?_⟩
  · convert! ((((hasDerivAt_id' u).const_mul (-c)).exp.const_mul (T₀-C)).const_add C) using 1
    ring
  · have e := Chapter05.p316_l32 (f := fun u => y u-C) (α := -c) ht
      (fun u hu => (hy u hu).sub_const C)
    change y t - C = (y 0-C)*exp (-c*t) at e
    change y t = C + (T₀-C)*exp (-c*t)
    rw [h] at e
    linarith
  · have lim := tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))
    simpa [Function.comp_def] using (lim.const_mul (T₀-C)).const_add C
abbrev ConstantAmbientCooling := @problem_a_3_2

end
end Zorich.MathematicalAnalysis1.AppendixA
