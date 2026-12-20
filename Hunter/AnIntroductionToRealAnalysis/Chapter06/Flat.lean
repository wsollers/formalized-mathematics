import Hunter.AnIntroductionToRealAnalysis.Chapter06.Taylor
import Hunter.AnIntroductionToRealAnalysis.Chapter06.Exponential
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter06

open Filter Topology Set Polynomial Chapter04
open scoped Nat ENNReal ContDiff

abbrev p090_l49 := expNegInvGlue
abbrev Flat := p090_l49

def weight : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => X ^ 2 * (weight n - Polynomial.derivative (weight n))

theorem p090_l60 (n : ℕ) :
    iteratedDeriv n Flat = fun x => (weight n).eval x⁻¹ * Flat x := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (weight n) x).deriv

abbrev ReciprocalDerivativePolynomials := p090_l60

theorem proposition_6_23 : ContDiff ℝ ∞ Flat ∧ ∀ n, iteratedDeriv n Flat 0 = 0 :=
  ⟨expNegInvGlue.contDiff, fun n => by rw [p090_l60]; simp [Flat, p090_l49]⟩

abbrev InfiniteOrderContact := proposition_6_23

theorem p089_l56 (n : ℕ) :
    Tendsto (fun x => Flat x / x ^ n) (𝓝 0) (𝓝 0) ∧
      ∃ᶠ x in 𝓝 (0 : ℝ), Flat x ≠ 0 := by
  constructor
  · simpa [div_eq_mul_inv, mul_comm] using
      expNegInvGlue.tendsto_polynomial_inv_mul_zero (X ^ n)
  · intro h
    obtain ⟨x, hx, hn⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
        (h.filter_mono nhdsWithin_le_nhds)).exists
    exact hn (expNegInvGlue.pos_of_pos hx).ne'

abbrev FasterThanEveryPower := p089_l56

theorem p090_l70 (n : ℕ) :
    Tendsto (slope (iteratedDeriv n Flat) 0) (𝓝[<] 0) (𝓝 0) ∧
    Tendsto (slope (iteratedDeriv n Flat) 0) (𝓝[>] 0) (𝓝 0) := by
  have hd := (proposition_6_23.1.differentiable_iteratedDeriv n (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top n)) 0).hasDerivAt
  have he := proposition_6_23.2 (n + 1)
  rw [iteratedDeriv_succ] at he
  rw [he] at hd
  exact hasDerivAt_iff_tendsto_slope_left_right.mp hd

abbrev FlatOneSidedSlopes := p090_l70

theorem p091_l30 :
    TaylorData Flat 0 = 0 ∧ (∀ n, jet Flat n 0 = 0) ∧
    radius (TaylorData Flat 0) = ⊤ ∧ ∀ x, Ordered (atPoint (TaylorData Flat 0) 0 x) 0 := by
  have ht : TaylorData Flat 0 = 0 := by
    funext n
    simp [TaylorData, p089_l31, TaylorCoefficient, p057_l41, proposition_6_23.2]
  refine ⟨ht, ?_, (p077_l13 (by simp [ht])).1, fun x => ?_⟩
  · intro n
    funext x
    simp [jet, definition_4_34, TaylorCoefficient, p057_l41, proposition_6_23.2]
  · apply ordered_of_hasSum
    unfold atPoint Terms definition_6_1
    simp [ht]

abbrev EntireZeroTaylorSeries := p091_l30

theorem corollary_6_24 : ContDiff ℝ ∞ Flat ∧ ¬ AnalyticAt ℝ Flat 0 ∧
    ¬ AnalyticOnNhd ℝ Flat univ :=
  ⟨proposition_6_23.1, expNegInvGlue.not_analyticAt_zero,
    fun h => expNegInvGlue.not_analyticAt_zero (h 0 (mem_univ _))⟩

abbrev SmoothNotAnalytic := corollary_6_24

theorem p091_l35 (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ∃ ξ ∈ Ioo 0 x, Flat x =
      (weight (n + 1)).eval ξ⁻¹ * Real.exp (-ξ⁻¹) / (n + 1)! * x ^ (n + 1) := by
  have h := (p089_l05 Flat (-1) (x + 1)).mp proposition_6_23.1.contDiffOn (n + 1)
  obtain ⟨ξ, _, hi, he⟩ := theorem_4_41 (c := 0) (x := x) h
    ⟨by norm_num, by linarith⟩ ⟨by linarith, by linarith⟩
  have hξ := hi hx.ne
  rw [uIoo_of_le hx.le] at hξ
  refine ⟨ξ, hξ, ?_⟩
  rw [p091_l30.2.1, Pi.zero_apply, zero_add, sub_zero, p090_l60] at he
  have hξ' : Flat ξ = Real.exp (-ξ⁻¹) := if_neg (not_le.mpr hξ.1)
  dsimp only at he
  rwa [hξ'] at he

abbrev FlatLagrangeIdentity := @p091_l35

theorem p091_l40 (n : ℕ) : BddAbove (range fun x => |iteratedDeriv n Flat x|) := by
  let g := fun t : ℝ => |(weight n).eval t / Real.exp t|
  have hg : Continuous g := by
    have c : Continuous (fun t => (weight n).eval t) := continuous_iff_continuousAt.mpr
      fun t => ((weight n).hasDerivAt t).continuousAt
    exact (c.div Real.continuous_exp (fun t => (Real.exp_pos t).ne')).abs
  have ht : Tendsto g atTop (𝓝 0) := by simpa using (weight n).tendsto_div_exp_atTop.abs
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (K := Icc 0 N) hg.continuousOn
  refine ⟨max M 1, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [p090_l60]
  dsimp only
  by_cases h : x ≤ 0
  · rw [show Flat x = 0 from expNegInvGlue.zero_of_nonpos h, mul_zero, abs_zero]
    exact zero_le_one.trans (le_max_right _ _)
  have he : |(weight n).eval x⁻¹ * Flat x| = g x⁻¹ := by
    simp [g, Flat, p090_l49, expNegInvGlue, h, Real.exp_neg, div_eq_mul_inv]
  rw [he]
  rcases le_total N x⁻¹ with hn | hn
  · exact (hN _ hn).le.trans (le_max_right _ _)
  · exact (hM ⟨_, ⟨inv_nonneg.mpr (le_of_not_ge h), hn⟩, rfl⟩).trans (le_max_left _ _)

abbrev FlatDerivativesBounded := p091_l40

theorem p091_l41 (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ≥ (0 : ℝ), 0 ≤ Flat x ∧ Flat x ≤ C * x ^ (n + 1) := by
  refine ⟨(n + 1)! , by positivity, fun x hx => ⟨expNegInvGlue.nonneg x, ?_⟩⟩
  rcases hx.eq_or_lt with rfl | hp
  · simp [Flat, p090_l49]
  have h := p087_l78 (inv_pos.mpr hp) (n + 1)
  rw [p086_l58, inv_pow, ← one_div, div_div] at h
  have he : Flat x = (Real.exp x⁻¹)⁻¹ := by
    simp [Flat, p090_l49, expNegInvGlue, hp.not_ge, Real.exp_neg]
  rw [he, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  convert ((div_lt_iff₀ (by positivity)).mp h).le using 1
  <;> ring

abbrev FlatGlobalPowerBound := p091_l41

def symmetricFlat (x : ℝ) := Flat (x ^ 2)

theorem example_6_25 :
    (∀ x, symmetricFlat x = if x = 0 then 0 else Real.exp (-1 / x ^ 2)) ∧
      ContDiff ℝ ∞ symmetricFlat := by
  constructor
  · intro x
    by_cases h : x = 0
    · simp [h, symmetricFlat, Flat, p090_l49]
    simp [symmetricFlat, Flat, p090_l49, expNegInvGlue, h, (sq_pos_of_ne_zero h).not_ge,
      div_eq_mul_inv]
  · exact proposition_6_23.1.comp (contDiff_id.pow 2)

abbrev SmoothSymmetricExponential := example_6_25

end Hunter.AnIntroductionToRealAnalysis.Chapter06
