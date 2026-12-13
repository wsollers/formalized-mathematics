import Bruckner.ElementaryRealAnalysis.Chapter08.InfiniteImproperProperties
import Bruckner.ElementaryRealAnalysis.Chapter03.PositiveTestsIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp

/-! §8.5. The dyadic areas, power test, factorials and decreasing samples.
The sample of index zero is at one. Nonnegativity in the integral test
is a consequence of convergence on either side, not a hypothesis. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Filter Set MeasureTheory
open scoped Topology
noncomputable section

variable {a b I c : ℝ} {f : ℝ → ℝ}

private lemma squareContinuous (ha : 0 < a) :
    ContinuousOn (fun x : ℝ => 1 / x ^ 2) (Ici a) :=
  continuousOn_const.div (continuousOn_id.pow 2)
    (fun _ hx => pow_ne_zero _ (ha.trans_le hx).ne')

theorem p529_l14 (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, 1 / x ^ 2) = 1 / a - 1 / b := by
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun y : ℝ => -y⁻¹) (1 / x ^ 2) x := by
    rw [uIcc_of_le hab]
    intro x hx
    exact (hasDerivAt_inv (ha.trans_le hx.1).ne').neg.congr_deriv (by rw [neg_neg, one_div])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Tail.compact (squareContinuous ha) le_rfl hab), one_div, one_div]
  ring

abbrev ReciprocalSquareTruncation := @p529_l14

theorem p529_l06 :
    (∀ X : ℝ, 1 ≤ X → (∫ x in (1 : ℝ)..X, 1 / x ^ 2) = 1 - 1 / X) ∧
      HasCauchyTailIntegral (fun x => 1 / x ^ 2) 1 1 := by
  have h (X : ℝ) (hx : 1 ≤ X) : (∫ x in (1 : ℝ)..X, 1 / x ^ 2) = 1 - 1 / X := by
    rw [p529_l14 zero_lt_one hx, div_one]
  refine ⟨h, squareContinuous zero_lt_one, ?_⟩
  have ht := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_sub 1
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hx
  rw [h X hx, one_div]

abbrev ReciprocalSquareTailEqualsOne := p529_l06

theorem p529_l32 :
    (∫ x in (1 : ℝ)..2, 1 / x ^ 2) = 1 / 2 ∧
    (∫ x in (2 : ℝ)..4, 1 / x ^ 2) = 1 / 4 ∧
    (∫ x in (4 : ℝ)..8, 1 / x ^ 2) = 1 / 8 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [p529_l14] <;> norm_num

abbrev FirstThreeDyadicAreas := p529_l32

theorem figure_8_4 (n : ℕ) :
    (∫ x in (2 : ℝ) ^ n..(2 : ℝ) ^ (n + 1), 1 / x ^ 2) = (1 / 2 : ℝ) ^ (n + 1) := by
  rw [p529_l14 (a := (2 : ℝ) ^ n) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)),
    div_pow, one_pow, pow_succ]
  field_simp
  <;> ring

abbrev DyadicStripArea := figure_8_4

theorem p529_l41 :
    Chapter03.OrderedSum (fun n => (1 / 2 : ℝ) ^ (n + 1)) 1 ∧
    Chapter03.OrderedSum (fun n => ∫ x in (2 : ℝ) ^ n..(2 : ℝ) ^ (n + 1), 1 / x ^ 2) 1 := by
  have h : Chapter03.OrderedSum (fun n => (1 / 2 : ℝ) ^ n) 2 :=
    hasSum_geometric_two.tendsto_sum_nat
  have hh := (Chapter03.p145_l26 _ 1 2).mp h
  norm_num [Nat.add_comm 1] at hh
  exact ⟨hh, by simpa only [figure_8_4] using hh⟩

abbrev DyadicAreasSumToTheImproperIntegral := p529_l41

theorem p530_l33 : CauchyTailAbsolutelyConverges (fun x => 1 / x ^ 2) 1 :=
  p530_l32 ⟨1, p529_l06.2⟩ (fun _ _ => by positivity)

abbrev AbsoluteReciprocalSquareConvergence := p530_l33

theorem exercise_8_5_3 (p : ℝ) :
    CauchyTailConverges (fun x => x ^ (-p)) 1 ↔ 1 < p := by
  constructor
  · intro h
    by_contra! hp
    have hc : ContinuousOn (fun x : ℝ => 1 / x) (Ici 1) :=
      continuousOn_const.div continuousOn_id fun _ hx => (zero_lt_one.trans_le hx).ne'
    obtain ⟨I, hi⟩ := (p530_l32_comparison hc h (by
      intro x hx
      rw [abs_of_pos (one_div_pos.mpr (zero_lt_one.trans_le hx)), one_div,
        ← Real.rpow_neg_one x]
      exact Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg hp))).1
    exact not_tendsto_nhds_of_tendsto_atTop Chapter03.example_3_36.1.1 I hi.2
  · intro hp
    refine ⟨1 / (p - 1), continuousOn_id.rpow_const
      (fun x hx => Or.inl (zero_lt_one.trans_le hx).ne'), ?_⟩
    refine (Chapter03.example_3_36.2 p hp).1.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    intro x hx
    dsimp only
    rw [Real.rpow_neg (zero_le_one.trans hx.1), one_div]

abbrev PowerTailConvergenceThreshold := exercise_8_5_3

theorem exercise_8_5_4 (n : ℕ) :
    HasCauchyTailIntegral (fun x => x ^ n * Real.exp (-x)) 0 (n.factorial : ℝ) := by
  induction n with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one]
    refine ⟨by fun_prop, ?_⟩
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.const_sub 1
    rw [sub_zero] at h
    exact h.congr fun t => by
      rw [intervalIntegral.integral_comp_neg Real.exp, integral_exp, neg_zero, Real.exp_zero]
  | succ n ih =>
    let F := fun x : ℝ => x ^ (n + 1) * Real.exp (-x)
    let f := fun x : ℝ => ((n : ℝ) + 1) * (x ^ n * Real.exp (-x)) - F x
    have hd (x : ℝ) (_ : x ∈ Ici (0 : ℝ)) : HasDerivWithinAt F (f x) (Ici 0) x := by
      apply HasDerivAt.hasDerivWithinAt
      refine ((hasDerivAt_pow (n + 1) x).fun_mul (hasDerivAt_neg' x).exp).congr_deriv ?_
      simp only [f, F, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      ring
    have h := Tail.ofPrimitive (F := F) (f := f) (by unfold f F; fun_prop) hd
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n + 1))
    have he : F 0 = 0 := by simp [F]
    rw [he, sub_zero] at h
    have hh := Tail.sub (Tail.scale ih ((n : ℝ) + 1)) h
    rw [sub_zero] at hh
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    exact Tail.congr hh (fun x _ => by unfold f F; ring)

abbrev FactorialAsExponentialMoment := exercise_8_5_4

namespace Tail

lemma unitLimit (h : CauchyTailConverges f a) :
    Tendsto (fun t : ℝ => ∫ x in t..t + 1, f x) atTop (𝓝 0) := by
  obtain ⟨I, hi⟩ := h
  have ht : Tendsto (fun t : ℝ => t + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hh := (hi.2.comp ht).sub hi.2
  rw [sub_self] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop a] with t ht
  exact prefixDifference hi.1 ht (le_add_of_nonneg_right zero_le_one)

lemma upper (h : CauchyTailConverges f a) (hu : ∀ᶠ x in atTop, f x ≤ c) : 0 ≤ c := by
  apply le_of_tendsto (unitLimit h)
  obtain ⟨N, hn⟩ := eventually_atTop.mp hu
  obtain ⟨I, hi⟩ := h
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop N] with t ht hN
  have he := intervalIntegral.integral_mono_on (show t ≤ t + 1 by linarith)
    (compact hi.1 ht (by linarith)) (intervalIntegrable_const (c := c))
    (fun x hx => hn x (hN.trans hx.1))
  simpa only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul] using he

lemma lower (h : CauchyTailConverges f a) (hl : ∀ᶠ x in atTop, c ≤ f x) : c ≤ 0 := by
  apply ge_of_tendsto (unitLimit h)
  obtain ⟨N, hn⟩ := eventually_atTop.mp hl
  obtain ⟨I, hi⟩ := h
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop N] with t ht hN
  have he := intervalIntegral.integral_mono_on (show t ≤ t + 1 by linarith)
    (intervalIntegrable_const (c := c)) (compact hi.1 ht (by linarith))
    (fun x hx => hn x (hN.trans hx.1))
  simpa only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul] using he

end Tail

theorem exercise_8_5_5 (h : CauchyTailConverges f a) (hl : Tendsto f atTop (𝓝 c)) :
    c = 0 := by
  rcases lt_trichotomy c 0 with hc | hc | hc
  · have hb := Tail.upper h (hl.eventually_le_const (show c < c / 2 by linarith))
    linarith
  · exact hc
  · have hb := Tail.lower h (hl.eventually_const_le (half_lt_self hc))
    linarith

abbrev ConvergentTailForcesExistingLimitToVanish := @exercise_8_5_5

theorem exercise_8_5_7_nonincreasing (hf : ContinuousOn f (Ici 1)) (hm : AntitoneOn f (Ici 1)) :
    CauchyTailConverges f 1 ↔ ∃ L, Chapter03.OrderedSum (fun n => f (1 + (n : ℝ))) L := by
  constructor
  · intro h
    have hp (x : ℝ) (hx : 1 ≤ x) : 0 ≤ f x := by
      apply Tail.upper h
      filter_upwards [eventually_ge_atTop x] with y hy
      exact hm hx (hx.trans hy) hy
    obtain ⟨I, hi⟩ := h
    exact (Chapter03.theorem_3_35 hp hm).1 ⟨I, hi.2⟩
  · intro hs
    have ht : Tendsto (fun n : ℕ => 1 + (n : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_natCast_atTop_atTop
    have hp (x : ℝ) (hx : 1 ≤ x) : 0 ≤ f x := by
      apply le_of_tendsto (Chapter03.p162_l09 hs)
      filter_upwards [ht.eventually (eventually_ge_atTop x)] with n hn
      exact hm hx (hx.trans hn) hn
    let F := fun t : ℝ => ∫ x in (1 : ℝ)..max 1 t, f x
    have hmono : Monotone F := by
      intro u v huv
      have hle := max_le_max_left (1 : ℝ) huv
      unfold F
      rw [← sub_nonneg, Tail.prefixDifference hf (le_max_left _ _) hle]
      exact intervalIntegral.integral_nonneg hle
        (fun x hx => hp x ((le_max_left _ _).trans hx.1))
    have he : F =ᶠ[atTop] fun t => ∫ x in (1 : ℝ)..t, f x := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      simp only [F, max_eq_right ht]
    rcases tendsto_atTop_of_monotone hmono with hd | ⟨I, hi⟩
    · exact ((Chapter03.theorem_3_35 hp hm).2 (hd.congr' he) hs).elim
    · exact ⟨I, hf, hi.congr' he⟩

abbrev NonincreasingIntegralAndOrderedSeriesTest := @exercise_8_5_7_nonincreasing

theorem exercise_8_5_7 (hf : ContinuousOn f (Ici 1)) (hm : StrictAntiOn f (Ici 1)) :
    CauchyTailConverges f 1 ↔ ∃ L, Chapter03.OrderedSum (fun n => f (1 + (n : ℝ))) L :=
  exercise_8_5_7_nonincreasing hf hm.antitoneOn

abbrev DecreasingIntegralAndOrderedSeriesTest := @exercise_8_5_7

theorem exercise_8_5_13_constants (a c : ℝ) :
    CauchyTailConverges (fun _ => c) a ↔ c = 0 := by
  constructor
  · exact fun h => exercise_8_5_5 h tendsto_const_nhds
  · rintro rfl
    exact ⟨0, continuousOn_const, by simp [tendsto_const_nhds]⟩

abbrev OnlyZeroConstantsHaveFiniteTailIntegrals := exercise_8_5_13_constants

theorem exercise_8_5_13_max_failure (M : ℝ) :
    ∃ f : ℝ → ℝ, ∃ I > M, HasCauchyTailIntegral f 0 I ∧
      IsGreatest ((fun x => |f x|) '' Ici 0) 1 := by
  obtain ⟨T, ht⟩ := exists_gt (max M 0)
  obtain ⟨hm, hp⟩ := max_lt_iff.mp ht
  let f := fun x : ℝ => T ^ 2 * (1 / (x + T) ^ 2)
  have hi : HasCauchyTailIntegral (fun x => 1 / x ^ 2) T (1 / T) := by
    refine ⟨squareContinuous hp, ?_⟩
    have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_sub (1 / T)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop T] with t hT
    rw [p529_l14 hp hT, one_div t]
  have h : HasCauchyTailIntegral (fun x => 1 / x ^ 2) (0 + T) (1 / T) := by
    rwa [zero_add]
  have hh := exercise_8_5_13_substitution (a := 0) (G := fun x => x + T)
    (g := fun _ => 1) h continuousOn_const
    (fun x _ => ((hasDerivAt_id' x).add_const T).hasDerivWithinAt)
    (fun _ hx => mem_Ici.mpr (add_le_add (mem_Ici.mp hx) (le_refl T))) (tendsto_atTop_add_const_right _ _ tendsto_id)
  refine ⟨f, T, hm, ?_, ?_⟩
  · have he : T ^ 2 * (1 / T) = T := by field_simp <;> ring
    have hs := Tail.scale hh (T ^ 2)
    rw [he] at hs
    simpa only [f, mul_one] using hs
  · refine ⟨⟨0, mem_Ici.mpr le_rfl, ?_⟩, ?_⟩
    · simp only [f, zero_add, one_div, mul_inv_cancel₀ (pow_ne_zero 2 hp.ne'), abs_one]
    · rintro _ ⟨x, hx, rfl⟩
      have hxt : T ≤ x + T := le_add_of_nonneg_left hx
      have hpos := hp.trans_le hxt
      dsimp only [f]
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg T) (one_div_nonneg.mpr (sq_nonneg (x + T)))),
        mul_one_div, div_le_iff₀ (pow_pos hpos 2), one_mul]
      exact pow_le_pow_left₀ hp.le hxt 2

abbrev UnitMaximumDoesNotBoundInfiniteIntegrals := exercise_8_5_13_max_failure

theorem exercise_8_5_13_mean (hi : HasCauchyTailIntegral f a I) :
    Tendsto (fun t => (∫ x in a..t, f x) / (t - a)) atTop (𝓝 0) := by
  apply hi.2.div_atTop
  simpa only [sub_eq_add_neg, id_eq] using
    (tendsto_atTop_add_const_right atTop (-a) (tendsto_id (x := atTop)))

abbrev ConvergingTailHasZeroLimitingMean := @exercise_8_5_13_mean

theorem exercise_8_5_13_mean_failure :
    ∃ f : ℝ → ℝ, CauchyTailConverges f 1 ∧
      Tendsto (fun t => (∫ x in (1 : ℝ)..t, f x) / (t - 1)) atTop (𝓝 0) ∧
      ∀ x ∈ Ioi (1 : ℝ), f x ≠ 0 := by
  refine ⟨_, ⟨1, p529_l06.2⟩, exercise_8_5_13_mean p529_l06.2, ?_⟩
  intro x hx
  exact div_ne_zero one_ne_zero (pow_ne_zero _ (zero_lt_one.trans hx).ne')

abbrev LimitingUnweightedMeanNeedNotBeAttained := exercise_8_5_13_mean_failure

end
end Bruckner.ElementaryRealAnalysis.Chapter08
