import Bruckner.ElementaryRealAnalysis.Chapter02.UpperLowerArithmetic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # §2.13 · Roots and successive ratios (PDF 110, 115, 117) -/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

open Filter Topology ExtremeLimits
noncomputable section

abbrev termRoots (x : ℕ → ℝ) (n : ℕ) : ℝ := x n ^ (((n + 1 : ℕ) : ℝ)⁻¹)
abbrev termRatios (x : ℕ → ℝ) (n : ℕ) : ℝ := x (n + 1) / x n

private theorem root_pos {x : ℕ → ℝ} (hx : ∀ n, 0 < x n) (n : ℕ) :
    0 < termRoots x n := by
  exact Real.rpow_pos_of_pos (hx n) _

private theorem root_power {x : ℕ → ℝ} (hx : ∀ n, 0 < x n) (n : ℕ) :
    termRoots x n ^ (n + 1) = x n := by
  exact Real.rpow_inv_natCast_pow (hx n).le (Nat.succ_ne_zero n)

private theorem root_lower_nonneg {x : ℕ → ℝ} (hx : ∀ n, 0 < x n) :
    ((0 : ℝ) : EReal) ≤ seqLower (termRoots x) := by
  exact le_lower (Eventually.of_forall fun n => (root_pos hx n).le)

theorem p110_l16 (x : ℕ → ℝ) (hx : ∀ n, 0 < x n) (b : ℝ)
    (hb : seqUpper (termRoots x) < b) :
    0 < b ∧ ∀ᶠ n in atTop, x n < b ^ (n + 1) := by
  refine ⟨EReal.coe_lt_coe_iff.mp (((root_lower_nonneg hx).trans
    (theorem_2_46 (termRoots x))).trans_lt hb), ?_⟩
  filter_upwards [below hb] with n hn
  exact (root_power hx n).symm.trans_lt
    (pow_lt_pow_left₀ hn (root_pos hx n).le (Nat.succ_ne_zero n))

abbrev StrictGeometricMajorantFromRoots := p110_l16

theorem example_2_43 (x : ℕ → ℝ) (hx : ∀ n, 0 < x n) (L : ℝ)
    (h : Tendsto (termRoots x) atTop (𝓝 L)) (hL : L < 1) : Tendsto x atTop (𝓝 0) := by
  obtain ⟨b, hb, hb'⟩ := exists_between hL
  obtain ⟨hb0, hpow⟩ := p110_l16 x hx b
    (((theorem_2_48 _ _).mp h).1.trans_lt (EReal.coe_lt_coe_iff.mpr hb))
  exact tendsto_const_nhds.squeeze'
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hb0.le hb').comp (tendsto_add_atTop_nat 1))
    (Eventually.of_forall fun n => (hx n).le) (hpow.mono fun _ hn => hn.le)

abbrev RootLimitBelowOne := example_2_43

theorem exercise_2_13_1_a (x : ℕ → ℝ) (hx : ∀ n, 0 < x n)
    (h : seqUpper (termRoots x) < 1) : Tendsto x atTop (𝓝 0) := by
  obtain ⟨b, hb, hb'⟩ := EReal.exists_between_coe_real h
  obtain ⟨hb0, hpow⟩ := p110_l16 x hx b hb
  have hb1 : b < 1 := EReal.coe_lt_coe_iff.mp hb'
  exact tendsto_const_nhds.squeeze'
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hb0.le hb1).comp (tendsto_add_atTop_nat 1))
    (Eventually.of_forall fun n => (hx n).le) (hpow.mono fun _ hn => hn.le)

abbrev RootUpperLimitBelowOne := exercise_2_13_1_a

theorem exercise_2_13_1_b (x : ℕ → ℝ) (hx : ∀ n, 0 < x n)
    (h : 1 < seqLower (termRoots x)) : Tendsto x atTop atTop := by
  obtain ⟨b, hb, hb'⟩ := EReal.exists_between_coe_real h
  have hb1 : 1 < b := EReal.coe_lt_coe_iff.mp hb
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_pow_atTop_atTop_of_one_lt hb1).comp (tendsto_add_atTop_nat 1))
  filter_upwards [above hb'] with n hn
  exact (pow_le_pow_left₀ (zero_lt_one.trans hb1).le hn.le (n + 1)).trans (root_power hx n).le

abbrev RootLowerLimitAboveOne := exercise_2_13_1_b

theorem exercise_2_13_1_c (x : ℕ → ℝ) (hx : ∀ n, 0 < x n)
    (h : 1 < seqUpper (termRoots x)) :
    seqUpper x = ⊤ ∧ ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (x ∘ k) atTop atTop := by
  obtain ⟨b, hb, hb'⟩ := EReal.exists_between_coe_real h
  have hb1 : 1 < b := EReal.coe_lt_coe_iff.mp hb
  obtain ⟨k, hk, hk'⟩ := extraction_of_frequently_atTop (often_above hb')
  have ht : Tendsto (x ∘ k) atTop atTop := by
    refine tendsto_atTop_mono ?_
      (((tendsto_pow_atTop_atTop_of_one_lt hb1).comp (tendsto_add_atTop_nat 1)).comp hk.tendsto_atTop)
    intro n
    exact (pow_le_pow_left₀ (zero_lt_one.trans hb1).le (hk' n).le
      (k n + 1)).trans (root_power hx (k n)).le
  exact ⟨top_le_iff.mp (((exercise_2_13_6 _).mp ht).1.ge.trans
    (exercise_2_13_13 x k hk).2.2), k, hk, ht⟩

abbrev RootUpperLimitForcesUnboundedSubsequence := exercise_2_13_1_c

theorem exercise_2_13_1_d (x : ℕ → ℝ) (hx : ∀ n, 0 < x n)
    (h : seqLower (termRoots x) < 1) :
    seqLower x = 0 ∧ ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (x ∘ k) atTop (𝓝 0) := by
  obtain ⟨b, hb, hb'⟩ := EReal.exists_between_coe_real h
  have hb0 : 0 < b := EReal.coe_lt_coe_iff.mp ((root_lower_nonneg hx).trans_lt hb)
  have hb1 : b < 1 := EReal.coe_lt_coe_iff.mp hb'
  obtain ⟨k, hk, hk'⟩ := extraction_of_frequently_atTop (often_below hb)
  have ht : Tendsto (x ∘ k) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze
      (((tendsto_pow_atTop_nhds_zero_of_lt_one hb0.le hb1).comp
        (tendsto_add_atTop_nat 1)).comp hk.tendsto_atTop) (fun n => (hx (k n)).le) ?_
    intro n
    exact (root_power hx (k n)).ge.trans
      (pow_le_pow_left₀ (root_pos hx (k n)).le (hk' n).le (k n + 1))
  exact ⟨le_antisymm ((exercise_2_13_13 x k hk).1.trans ((theorem_2_48 _ _).mp ht).2.le)
    (le_lower (r := 0) (Eventually.of_forall fun n => (hx n).le)), k, hk, ht⟩

abbrev RootLowerLimitForcesNullSubsequence := exercise_2_13_1_d

private theorem geometric_root_limit (c b : ℝ) (hc : 0 < c) (hb : 0 < b) :
    Tendsto (termRoots (fun n => c * b ^ (n + 1))) atTop (𝓝 b) := by
  have hi : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have ht := ((tendsto_const_nhds (x := c)).rpow hi (.inl hc.ne')).mul_const b
  rw [Real.rpow_zero, one_mul] at ht
  apply ht.congr'
  exact Eventually.of_forall fun n => by
    unfold termRoots
    rw [Real.mul_rpow hc.le (pow_nonneg hb.le _), Real.pow_rpow_inv_natCast hb.le
      (Nat.succ_ne_zero n)]

private theorem geometric_bounds {x : ℕ → ℝ} (hx : ∀ n, 0 < x n) {b : ℝ} (hb : 0 < b)
    (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      ((∀ n ≥ N, termRatios x n < b) → ∀ n ≥ N, x n ≤ c * b ^ (n + 1)) ∧
      ((∀ n ≥ N, b < termRatios x n) → ∀ n ≥ N, c * b ^ (n + 1) ≤ x n) := by
  let c := x N / b ^ (N + 1)
  have hc : c * b ^ (N + 1) = x N := div_mul_cancel₀ _ (pow_pos hb _).ne'
  refine ⟨c, div_pos (hx N) (pow_pos hb _), ?_, ?_⟩
  · intro h n hn
    induction n, hn using Nat.le_induction with
    | base => exact hc.ge
    | succ n hn ih =>
      calc
        x (n + 1) ≤ b * x n := ((div_lt_iff₀ (hx n)).mp (h n hn)).le
        _ ≤ b * (c * b ^ (n + 1)) := mul_le_mul_of_nonneg_left ih hb.le
        _ = c * b ^ (n + 1 + 1) := by rw [pow_succ b (n + 1)]; ring
  · intro h n hn
    induction n, hn using Nat.le_induction with
    | base => exact hc.le
    | succ n hn ih =>
      calc
        c * b ^ (n + 1 + 1) = b * (c * b ^ (n + 1)) := by rw [pow_succ b (n + 1)]; ring
        _ ≤ b * x n := mul_le_mul_of_nonneg_left ih hb.le
        _ ≤ x (n + 1) := ((lt_div_iff₀ (hx n)).mp (h n hn)).le

theorem exercise_2_13_16 (x : ℕ → ℝ) (hx : ∀ n, 0 < x n) :
    seqLower (termRatios x) ≤ seqLower (termRoots x) ∧
    seqLower (termRoots x) ≤ seqUpper (termRoots x) ∧
    seqUpper (termRoots x) ≤ seqUpper (termRatios x) := by
  refine ⟨?_, theorem_2_46 _, ?_⟩
  · by_contra! h
    obtain ⟨b, hb, hb'⟩ := EReal.exists_between_coe_real h
    have hb0 : 0 < b := EReal.coe_lt_coe_iff.mp ((root_lower_nonneg hx).trans_lt hb)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (above hb')
    obtain ⟨c, hc, -, hge⟩ := geometric_bounds hx hb0 N
    have hm : ∀ᶠ n in atTop, termRoots (fun i => c * b ^ (i + 1)) n ≤ termRoots x n := by
      filter_upwards [eventually_ge_atTop N] with n hn
      exact Real.rpow_le_rpow (mul_pos hc (pow_pos hb0 _)).le (hge hN n hn) (by positivity)
    exact hb.not_ge (((theorem_2_48 _ _).mp (geometric_root_limit c b hc hb0)).2.ge.trans
      (exercise_2_13_5 _ _ hm).2)
  · by_contra! h
    obtain ⟨b, hb, hb'⟩ := EReal.exists_between_coe_real h
    have hr : ((0 : ℝ) : EReal) ≤ seqUpper (termRatios x) :=
      le_upper (Eventually.of_forall fun n => (div_pos (hx (n + 1)) (hx n)).le).frequently
    have hb0 : 0 < b := EReal.coe_lt_coe_iff.mp (hr.trans_lt hb)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (below hb)
    obtain ⟨c, hc, hle, -⟩ := geometric_bounds hx hb0 N
    have hm : ∀ᶠ n in atTop, termRoots x n ≤ termRoots (fun i => c * b ^ (i + 1)) n := by
      filter_upwards [eventually_ge_atTop N] with n hn
      exact Real.rpow_le_rpow (hx n).le (hle hN n hn) (by positivity)
    exact hb'.not_ge ((exercise_2_13_5 _ _ hm).1.trans
      ((theorem_2_48 _ _).mp (geometric_root_limit c b hc hb0)).1.le)

abbrev RatiosEncloseRoots := exercise_2_13_16

private def splitGeometric (n : ℕ) : ℝ :=
  if Even n then (1 / 2 : ℝ) ^ (n + 1) else (2 : ℝ) ^ (n + 1)

private theorem split_pos (n : ℕ) : 0 < splitGeometric n := by
  unfold splitGeometric
  split <;> positivity

private theorem split_roots :
    seqUpper (termRoots splitGeometric) = ((2 : ℝ) : EReal) ∧
    seqLower (termRoots splitGeometric) = ((1 / 2 : ℝ) : EReal) := by
  have he (n : ℕ) (hn : Even n) : termRoots splitGeometric n = 1 / 2 := by
    unfold termRoots splitGeometric
    rw [if_pos hn, Real.pow_rpow_inv_natCast (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (Nat.succ_ne_zero n)]
  have ho (n : ℕ) (hn : ¬ Even n) : termRoots splitGeometric n = 2 := by
    unfold termRoots splitGeometric
    rw [if_neg hn, Real.pow_rpow_inv_natCast (show (0 : ℝ) ≤ 2 by norm_num)
      (Nat.succ_ne_zero n)]
  refine attained ?_ (Nat.frequently_even.mono he)
    (Nat.frequently_odd.mono fun n hn => ho n (Nat.not_even_iff_odd.mpr hn))
  intro n
  by_cases hn : Even n
  · rw [he n hn]; norm_num
  · rw [ho n hn]; norm_num

theorem exercise_2_13_1_counterexample :
    ∃ x : ℕ → ℝ, (∀ n, 0 < x n) ∧ 1 < seqUpper (termRoots x) ∧
      seqLower (termRoots x) < 1 ∧ seqUpper x = ⊤ ∧ seqLower x = 0 := by
  have hu : ((1 : ℝ) : EReal) < seqUpper (termRoots splitGeometric) := by
    rw [split_roots.1, EReal.coe_lt_coe_iff]; norm_num
  have hl : seqLower (termRoots splitGeometric) < ((1 : ℝ) : EReal) := by
    rw [split_roots.2, EReal.coe_lt_coe_iff]; norm_num
  exact ⟨splitGeometric, split_pos, hu, hl, (exercise_2_13_1_c _ split_pos hu).1,
    (exercise_2_13_1_d _ split_pos hl).1⟩

abbrev OppositeRootTestsNeedNotGiveConvergence := exercise_2_13_1_counterexample

theorem exercise_2_13_16_strict :
    ∃ x : ℕ → ℝ, (∀ n, 0 < x n) ∧
      seqLower (termRatios x) < seqLower (termRoots x) ∧
      seqLower (termRoots x) < seqUpper (termRoots x) ∧
      seqUpper (termRoots x) < seqUpper (termRatios x) := by
  have he (n : ℕ) (hn : Even n) : splitGeometric n ≤ 1 / 2 := by
    unfold splitGeometric
    rw [if_pos hn, pow_succ]
    exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  have ho (n : ℕ) (hn : ¬ Even n) : 2 ≤ splitGeometric n := by
    unfold splitGeometric
    rw [if_neg hn]
    exact le_self_pow₀ (by norm_num) (Nat.succ_ne_zero n)
  refine ⟨splitGeometric, split_pos, ?_, ?_, ?_⟩
  · rw [split_roots.2]
    refine lt_of_le_of_lt (lower_le (r := 1 / 4) ?_) (EReal.coe_lt_coe_iff.mpr (by norm_num))
    refine Nat.frequently_odd.mono fun n hn => (div_le_iff₀ (split_pos n)).mpr ?_
    have hno := Nat.not_even_iff_odd.mpr hn
    linarith [ho n hno, he (n + 1) (Nat.even_add_one.mpr hno)]
  · rw [split_roots.1, split_roots.2, EReal.coe_lt_coe_iff]; norm_num
  · rw [split_roots.1]
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (show (2 : ℝ) < 4 by norm_num))
      (le_upper ?_)
    refine Nat.frequently_even.mono fun n hn => (le_div_iff₀ (split_pos n)).mpr ?_
    linarith [he n hn, ho (n + 1) (fun h => (Nat.even_add_one.mp h) hn)]

abbrev StrictRatioRootChain := exercise_2_13_16_strict

end
end Bruckner.ElementaryRealAnalysis.Chapter02
