import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-! §7.13, Problems 16–17 (PDF 497, printed 475).
Notes 224–225 (PDF 506, printed 484) give the Putnam attributions. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open scoped ContDiff

private theorem flatOfRightZeros {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hz : ∀ ε : ℝ, 0 < ε → ∃ x, 0 < x ∧ x < ε ∧ g x = 0) (n : ℕ) :
    iteratedDeriv n g 0 = 0 := by
  have hd (k : ℕ) : Differentiable ℝ (iteratedDeriv k g) :=
    hg.differentiable_iteratedDeriv k (ENat.natCast_lt_of_coe_top_le_withTop le_rfl k)
  have atZero (k : ℕ)
      (h : ∀ ε : ℝ, 0 < ε → ∃ x, 0 < x ∧ x < ε ∧ iteratedDeriv k g x = 0) :
      iteratedDeriv k g 0 = 0 := by
    by_contra hn
    obtain ⟨ε, hε, hne⟩ := Metric.eventually_nhds_iff.mp
      ((hd k 0).continuousAt.eventually_ne hn)
    obtain ⟨x, hx, hxe, hxz⟩ := h ε hε
    exact hne (show dist x 0 < ε by simpa [Real.dist_eq, abs_of_pos hx] using hxe) hxz
  refine atZero n ?_
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hz
  | succ k ih =>
    intro ε hε
    obtain ⟨x, hx, hxe, hxz⟩ := ih ε hε
    obtain ⟨c, hc, hcz⟩ := exists_hasDerivAt_eq_zero (f' := deriv (iteratedDeriv k g))
      hx (hd k).continuous.continuousOn ((atZero k ih).trans hxz.symm)
      (fun t _ => (hd k t).hasDerivAt)
    exact ⟨c, hc.1, hc.2.trans hxe, by rw [iteratedDeriv_succ, hcz]⟩

variable {f : ℝ → ℝ}

/-- Problem 7.13.16. The samples determine the entire jet at zero, including order zero. -/
theorem exercise_7_13_16 (hf : ContDiff ℝ ∞ f)
    (hs : ∀ n : ℕ, 0 < n → f (1 / (n : ℝ)) = (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + 1))
    (k : ℕ) :
    iteratedDeriv (2 * k) f 0 = (-1 : ℝ) ^ k * ((2 * k).factorial : ℝ) ∧
      iteratedDeriv (2 * k + 1) f 0 = 0 := by
  let g := fun x : ℝ => (1 + x ^ 2) * f x - 1
  have hp : ContDiff ℝ ∞ (fun x : ℝ => x ^ 2) := contDiff_id.pow 2
  have hg : ContDiff ℝ ∞ g := ((contDiff_const.add hp).mul hf).sub contDiff_const
  have hz : ∀ ε : ℝ, 0 < ε → ∃ x, 0 < x ∧ x < ε ∧ g x = 0 := by
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hm : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    refine ⟨1 / ((n + 1 : ℕ) : ℝ), one_div_pos.mpr hm, by simpa using hn, ?_⟩
    have hq : ((n + 1 : ℕ) : ℝ) ^ 2 + 1 ≠ 0 := by positivity
    dsimp only [g]
    rw [hs (n + 1) (Nat.succ_pos n), ← mul_div_assoc, add_mul, one_mul, one_div,
      inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hm.ne'), div_self hq, sub_self]
  have hexpand : g = fun x : ℝ => f x + x ^ 2 * f x - 1 := by
    funext x
    dsimp only [g]
    ring
  -- In the Leibniz sum for x² f at zero only the index 2 can contribute.
  have hsum (m : ℕ) :
      iteratedDeriv m f 0 + (m.choose 2 : ℝ) * (Nat.factorial 2 : ℝ) *
        iteratedDeriv (m - 2) f 0 = if m = 0 then 1 else 0 := by
    have hflat := flatOfRightZeros hg hz m
    have hfm : ContDiffAt ℝ m f 0 :=
      (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)).contDiffAt
    have hpm : ContDiffAt ℝ m (fun x : ℝ => x ^ 2) 0 :=
      (hp.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)).contDiffAt
    have hc : ContDiffAt ℝ m (fun _ : ℝ => (1 : ℝ)) 0 := contDiffAt_const
    rw [hexpand, iteratedDeriv_fun_sub (hfm.add (hpm.mul hfm)) hc, iteratedDeriv_const,
      sub_eq_zero, iteratedDeriv_fun_add hfm (hpm.mul hfm), iteratedDeriv_fun_mul hpm hfm] at hflat
    simp only [iteratedDeriv_fun_pow_zero] at hflat
    rw [Finset.sum_eq_single 2] at hflat
    · simpa only [if_pos (show (2 : ℕ) = 2 from rfl), if_true] using hflat
    · intro i _ hi
      simp [hi]
    · intro h
      have hm : m < 2 :=
        lt_of_not_ge fun hle => h (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      simp [Nat.choose_eq_zero_of_lt hm]
  have step (m : ℕ) : iteratedDeriv (m + 2) f 0 =
      -(((m + 2).choose 2 : ℝ) * (Nat.factorial 2 : ℝ) * iteratedDeriv m f 0) := by
    rw [eq_neg_iff_add_eq_zero]
    simpa using hsum (m + 2)
  induction k with
  | zero =>
    constructor
    · simpa [Nat.choose] using hsum 0
    · simpa [Nat.choose] using hsum 1
  | succ k ih =>
    constructor
    · have hfac : ((2 * k + 2).choose 2 : ℝ) * ((2 * k).factorial : ℝ) *
          (Nat.factorial 2 : ℝ) = ((2 * k + 2).factorial : ℝ) := by
        exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial (2 * k) 2
      rw [Nat.mul_succ, step, ih.1, pow_succ, ← hfac]
      ring
    · rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, step, ih.2, mul_zero, neg_zero]

abbrev ReciprocalSamplesDetermineAllDerivatives := @exercise_7_13_16

/-- The four orders displayed in Problem 7.13.16. -/
theorem exercise_7_13_16_initial (hf : ContDiff ℝ ∞ f)
    (hs : ∀ n : ℕ, 0 < n → f (1 / (n : ℝ)) = (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + 1)) :
    deriv f 0 = 0 ∧ iteratedDeriv 2 f 0 = -2 ∧
      iteratedDeriv 3 f 0 = 0 ∧ iteratedDeriv 4 f 0 = 24 := by
  have h₂ : iteratedDeriv 2 f 0 = (-1 : ℝ) ^ 1 * (Nat.factorial 2 : ℝ) :=
    (exercise_7_13_16 hf hs 1).1
  have h₄ : iteratedDeriv 4 f 0 = (-1 : ℝ) ^ 2 * (Nat.factorial 4 : ℝ) :=
    (exercise_7_13_16 hf hs 2).1
  refine ⟨by simpa using (exercise_7_13_16 hf hs 0).2, ?_, (exercise_7_13_16 hf hs 1).2, ?_⟩
  · rw [h₂, show Nat.factorial 2 = 2 by rfl]
    norm_num
  · rw [h₄, show Nat.factorial 4 = 24 by rfl]
    norm_num

abbrev ReciprocalSamplesFirstFourDerivatives := @exercise_7_13_16_initial

abbrev note_224 := @exercise_7_13_16
abbrev Putnam1992ReciprocalSamples := @note_224

private theorem noPositiveWithNegativeCurvature {d e : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (d x) x) (he : ∀ x, HasDerivAt d (e x) x)
    (hp : ∀ x, 0 < f x) (hn : ∀ x, f x * e x < 0) : False := by
  have ha : StrictAnti d := strictAnti_of_hasDerivAt_neg he fun x =>
    lt_of_not_ge fun hx => (hn x).not_ge (mul_nonneg (hp x).le hx)
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  -- A positive function below each tangent on the whole line can have no nonzero slope.
  have tangent (x y : ℝ) : f y - f x ≤ d x * (y - x) := by
    rcases lt_trichotomy x y with h | rfl | h
    · obtain ⟨c, hmem, hval⟩ := exists_hasDerivAt_eq_slope f d h hc.continuousOn
        (fun t _ => hd t)
      have hlt := ha hmem.1
      rw [hval] at hlt
      exact ((div_lt_iff₀ (sub_pos.mpr h)).mp hlt).le
    · simp
    · obtain ⟨c, hmem, hval⟩ := exists_hasDerivAt_eq_slope f d h hc.continuousOn
        (fun t _ => hd t)
      have hlt := ha hmem.2
      rw [hval] at hlt
      linarith only [(lt_div_iff₀ (sub_pos.mpr h)).mp hlt]
  have hz (x : ℝ) : d x = 0 := by
    by_contra h
    have ht := tangent x (x - f x / d x)
    rw [sub_right_comm x (f x / d x) x, sub_self, zero_sub, mul_neg, mul_div_cancel₀ _ h] at ht
    linarith only [ht, hp (x - f x / d x)]
  exact (ha zero_lt_one).ne ((hz 1).trans (hz 0).symm)

private theorem someNonnegativeCurvatureProduct {d e : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (d x) x) (he : ∀ x, HasDerivAt d (e x) x) :
    ∃ x, 0 ≤ f x * e x := by
  by_contra h
  have hn (x : ℝ) : f x * e x < 0 := lt_of_not_ge fun hx => h ⟨x, hx⟩
  by_cases hp : ∀ x, 0 < f x
  · exact noPositiveWithNegativeCurvature hd he hp hn
  obtain ⟨a, ha⟩ := not_forall.mp hp
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hneg (x : ℝ) : f x < 0 := by
    refine lt_of_not_ge fun hx => ?_
    obtain ⟨c, hcz⟩ := intermediate_value_univ a x hc ⟨le_of_not_gt ha, hx⟩
    exact (hn c).ne (by rw [hcz, zero_mul])
  exact noPositiveWithNegativeCurvature (f := -f) (d := -d) (e := -e)
    (fun x => (hd x).neg) (fun x => (he x).neg) (fun x => neg_pos.mpr (hneg x))
    (fun x => by simpa only [Pi.neg_apply, neg_mul_neg] using hn x)

/-- Problem 7.13.17. The third derivative need only exist, not be continuous. -/
theorem exercise_7_13_17 (hf : Differentiable ℝ f) (hd : Differentiable ℝ (deriv f))
    (he : Differentiable ℝ (deriv (deriv f))) :
    ∃ ξ : ℝ, 0 ≤ f ξ * deriv f ξ * deriv (deriv f) ξ * deriv (deriv (deriv f)) ξ := by
  let u := fun x => f x * deriv (deriv f) x
  let v := fun x => deriv f x * deriv (deriv (deriv f)) x
  obtain ⟨a, ha⟩ : ∃ a, 0 ≤ u a := someNonnegativeCurvatureProduct
    (fun x => (hf x).hasDerivAt) (fun x => (hd x).hasDerivAt)
  obtain ⟨b, hb⟩ : ∃ b, 0 ≤ v b := someNonnegativeCurvatureProduct
    (fun x => (hd x).hasDerivAt) (fun x => (he x).hasDerivAt)
  -- Only the first pair is continuous. If its sign changes, its zero suffices.
  have h : ∃ x, 0 ≤ u x * v x := by
    by_cases h₀ : 0 ≤ u b
    · exact ⟨b, mul_nonneg h₀ hb⟩
    have hu : Continuous u := hf.continuous.mul he.continuous
    obtain ⟨c, hc⟩ := intermediate_value_univ b a hu ⟨(lt_of_not_ge h₀).le, ha⟩
    exact ⟨c, by simp [hc]⟩
  obtain ⟨ξ, hξ⟩ := h
  refine ⟨ξ, hξ.trans_eq ?_⟩
  dsimp only [u, v]
  ring

abbrev NonnegativeProductThroughThirdDerivative := @exercise_7_13_17

abbrev note_225 := @exercise_7_13_17
abbrev Putnam1998DerivativeProduct := @note_225

end Bruckner.ElementaryRealAnalysis.Chapter07
