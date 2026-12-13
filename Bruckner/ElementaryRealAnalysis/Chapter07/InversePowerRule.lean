import Bruckner.ElementaryRealAnalysis.Chapter07.DerivativeAlgebraPowers
import Bruckner.ElementaryRealAnalysis.Chapter07.InversePower
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! §7.3.4. The power rule, with separate integer, root and exponential arguments. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Real Topology

theorem p440_l29 (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * x ^ n) x := by
  simpa only [Nat.add_sub_cancel] using exercise_7_3_5 (n + 1) (Nat.succ_pos n) x

abbrev PositiveIntegerPowersOnTheWholeLine := p440_l29

theorem p441_l05 {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ≠ 0) :
    x ^ (-(n : ℤ)) = 1 / x ^ n ∧
      HasDerivAt (fun t : ℝ => t ^ (-(n : ℤ))) (-(n : ℝ) * x ^ (-(n : ℤ) - 1)) x := by
  have hd := (hasDerivAt_const x (1 : ℝ)).fun_div (exercise_7_3_5 n hn x) (pow_ne_zero n hx)
  have hp : x ^ (n - 1) = x ^ n / x := (eq_div_iff hx).mpr (pow_sub_one_mul hn.ne' x)
  refine ⟨by rw [zpow_neg, zpow_natCast, one_div], ?_⟩
  have he : (fun t : ℝ => t ^ (-(n : ℤ))) = fun t => 1 / t ^ n := by
    funext t
    rw [zpow_neg, zpow_natCast, one_div]
  rw [he]
  refine hd.congr_deriv ?_
  rw [zpow_sub₀ hx, zpow_one, zpow_neg, zpow_natCast, hp]
  field_simp <;> ring

abbrev NegativePowersByTheQuotientRule := @p441_l05

theorem p441_l14 {x : ℝ} (_hx : x ≠ 0) :
    x ^ (0 : ℤ) = 1 ∧ HasDerivAt (fun t : ℝ => t ^ (0 : ℤ)) (0 * x ^ (-1 : ℤ)) x := by
  exact ⟨zpow_zero x, by simpa using hasDerivAt_const x (1 : ℝ)⟩

abbrev ZeroExponentAwayFromTheOrigin := @p441_l14

theorem example_7_13 {x : ℝ} (hx : 0 < x) :
    InvOn Real.sqrt (fun t => t ^ 2) (Ioi 0) (Ioi 0) ∧
      HasDerivAt Real.sqrt (1 / (2 * √x)) x ∧
      2 * √x * deriv Real.sqrt x = 1 ∧
      (1 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) - 1) = 1 / (2 * √x) ∧
      HasDerivAt (fun t : ℝ => t ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) - 1)) x := by
  have hi : InvOn Real.sqrt (fun t => t ^ 2) (Ioi 0) (Ioi 0) :=
    ⟨fun _ hy => Real.sqrt_sq (mem_Ioi.mp hy).le, fun _ hy => Real.sq_sqrt (mem_Ioi.mp hy).le⟩
  have hs := (example_7_2 (√x)).2
  have hn : 2 * √x ≠ 0 := mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hx).ne'
  have hd : HasDerivAt Real.sqrt (1 / (2 * √x)) x := by
    rw [one_div]
    exact HasDerivAt.of_local_left_inverse Real.continuous_sqrt.continuousAt hs hn
      (eventually_of_mem (Ioi_mem_nhds hx) fun _ hy => hi.2 hy)
  have hc : HasDerivAt ((fun t : ℝ => t ^ 2) ∘ Real.sqrt) 1 x :=
    (hasDerivAt_id x).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hx) fun _ hy => hi.2 hy)
  have he : (1 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) - 1) = 1 / (2 * √x) := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg hx.le,
      ← Real.sqrt_eq_rpow, one_div, one_div, mul_inv]
  refine ⟨hi, hd, ?_, he, ?_⟩
  · rw [hd.deriv]
    exact (hs.comp x hd).unique hc
  · rw [he, ← show Real.sqrt = fun t : ℝ => t ^ (1 / 2 : ℝ) from funext Real.sqrt_eq_rpow]
    exact hd

abbrev SquareRootByInvertingThePositiveSquare := @example_7_13

theorem example_7_13_endpoint :
    Real.sqrt 0 = 0 ∧ ¬ DifferentiableWithinAt ℝ Real.sqrt (Ici 0) 0 ∧
      Tendsto (fun t => (√t - Real.sqrt 0) / (t - 0)) (𝓝[Ici 0 \ {0}] 0) atTop := by
  have hm : MapsTo Real.sqrt (Ici 0) (Ici 0) := fun t _ => Real.sqrt_nonneg t
  have hi : RightInvOn Real.sqrt (fun t => t ^ 2) (Ici 0) := fun _ ht => Real.sq_sqrt ht
  have hf : HasDerivWithinAt (fun t : ℝ => t ^ 2) 0 (Ici 0) (Real.sqrt 0) := by
    simpa using (example_7_2 0).2.hasDerivWithinAt (s := Ici 0)
  have hv := exercise_7_3_19_vertical (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (uniqueDiffWithinAt_Ici 0)
    hm hi Real.continuous_sqrt.continuousAt.continuousWithinAt hf
  exact ⟨Real.sqrt_zero, hv.1, hv.2.1 Real.strictMonoOn_sqrt⟩

abbrev SquareRootAtZeroHasOnlyAnInfiniteInwardSlope := example_7_13_endpoint

theorem note_177 (m n : ℤ) (hn : n ≠ 0) {x : ℝ} (hx : 0 < x) :
    (x ^ (1 / (n : ℝ))) ^ n = x ∧ (x ^ ((m : ℝ) / n)) ^ n = x ^ m := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  constructor
  · rw [← Real.rpow_mul_intCast hx.le, div_mul_cancel₀ _ hn', Real.rpow_one]
  · rw [← Real.rpow_mul_intCast hx.le, div_mul_cancel₀ _ hn', Real.rpow_intCast]

abbrev RaiseRootAndRationalPowerToTheDenominator := note_177

/-- Reverse the chain rule for the integer power. Continuity and the nonzero outer
derivative justify solving for the inner derivative before differentiating the identity. -/
theorem exercise_7_3_21 (m n : ℤ) (hn : n ≠ 0) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t ^ ((m : ℝ) / n))
      (((m : ℝ) / n) * x ^ ((m : ℝ) / n - 1)) x ∧
      (n : ℝ) * (x ^ ((m : ℝ) / n)) ^ (n - 1) *
        deriv (fun t : ℝ => t ^ ((m : ℝ) / n)) x = (m : ℝ) * x ^ (m - 1) := by
  let F : ℝ → ℝ := fun t => t ^ ((m : ℝ) / n)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have ha : F x ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hb : F x ^ n = x ^ m := (note_177 m n hn hx).2
  have hc : ContinuousAt F x := Real.continuousAt_rpow_const x _ (Or.inl hx.ne')
  have hi : (fun u : ℝ => u ^ n) ∘ F =ᶠ[𝓝 x] (fun t : ℝ => t ^ m) :=
    eventually_of_mem (Ioi_mem_nhds hx) fun _ ht => (note_177 m n hn ht).2
  have ho := hasDerivAt_zpow n (F x) (Or.inl ha)
  have hp := hasDerivAt_zpow m x (Or.inl hx.ne')
  have hd := HasDerivAt.of_comp_left hc ho hp
    (mul_ne_zero hn' (zpow_ne_zero (n - 1) ha)) hi
  constructor
  · refine hd.congr_deriv ?_
    rw [zpow_sub₀ hx.ne' m 1, zpow_sub₀ ha n 1, zpow_one, zpow_one, hb,
      Real.rpow_sub_one hx.ne']
    have hm := zpow_ne_zero m hx.ne'
    change ((m : ℝ) * (x ^ m / x)) / ((n : ℝ) * (x ^ m / F x)) = (m : ℝ) / n * (F x / x)
    field_simp <;> ring
  · change (n : ℝ) * F x ^ (n - 1) * deriv F x = (m : ℝ) * x ^ (m - 1)
    rw [hd.deriv]
    exact (ho.comp x hd).unique (hp.congr_of_eventuallyEq hi)

abbrev DifferentiateTheIntegerPowerOfARationalPower := exercise_7_3_21

theorem theorem_7_14 (m n : ℤ) (hn : n ≠ 0) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t ^ ((m : ℝ) / n))
      (((m : ℝ) / n) * x ^ ((m : ℝ) / n - 1)) x :=
  (exercise_7_3_21 m n hn hx).1

abbrev RationalPowerRuleOnPositiveReals := theorem_7_14

theorem p441_l36 (q : ℚ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t ^ (q : ℝ)) ((q : ℝ) * x ^ ((q : ℝ) - 1)) x := by
  have hn : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  simpa only [Rat.cast_def, Int.cast_natCast] using theorem_7_14 q.num q.den hn hx

abbrev EveryRationalExponentByCanonicalFraction := p441_l36

theorem note_178 (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.log (1 / x) x ∧ x ^ p = Real.exp (p * Real.log x) := by
  exact ⟨example_7_12 hx, by rw [Real.rpow_def_of_pos hx, mul_comm]⟩

abbrev LogarithmAndExponentialRepresentationOfPowers := note_178

theorem exercise_7_3_22 (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t ^ p) (p * x ^ (p - 1)) x := by
  obtain ⟨hl, he⟩ := note_178 p hx
  have hd := (Real.hasDerivAt_exp (p * Real.log x)).comp x (hl.const_mul p)
  have hi : (fun t : ℝ => t ^ p) =ᶠ[𝓝 x] Real.exp ∘ (fun t => p * Real.log t) :=
    eventually_of_mem (Ioi_mem_nhds hx) fun _ ht => (note_178 p ht).2
  refine (hd.congr_of_eventuallyEq hi).congr_deriv ?_
  rw [← he, Real.rpow_sub_one hx.ne']
  ring

abbrev AllRealExponentsByTheExponentialChainRule := exercise_7_3_22

theorem p440_l26 (p : ℝ) {I : Set ℝ} {x : ℝ} (_hI : x ∈ I) (hx : 0 < x) :
    HasDerivWithinAt (fun t : ℝ => t ^ p) (p * x ^ (p - 1)) I x :=
  (exercise_7_3_22 p hx).hasDerivWithinAt

abbrev PowerRuleRestrictedToADomain := p440_l26

end Bruckner.ElementaryRealAnalysis.Chapter07
