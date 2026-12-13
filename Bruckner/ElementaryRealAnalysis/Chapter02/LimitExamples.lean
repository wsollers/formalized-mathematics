import Mathlib.Analysis.Real.OfDigits
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! §2.10 · Powers, roots, geometric sums and decimals (PDF 94–99).
The progression starts with exponent zero. Root indices and digit counts start at one. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

open Filter Topology

noncomputable section

theorem p094_l27 (x : ℝ) (hx : 0 < x) (n : ℤ) :
    (n : ℝ) * x < (1 + x) ^ n := by
  cases n with
  | ofNat k =>
    change ((k : ℤ) : ℝ) * x < (1 + x) ^ (k : ℤ)
    rw [Int.cast_natCast, zpow_natCast]
    linarith [one_add_mul_le_pow (by linarith : -2 ≤ x) k]
  | negSucc k =>
    have hn : ((Int.negSucc k : ℤ) : ℝ) < 0 := by exact_mod_cast Int.negSucc_lt_zero k
    exact lt_trans (mul_neg_of_neg_of_pos hn hx) (by positivity)

abbrev LinearLowerEstimateForPowers := p094_l27

theorem p095_l04 (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    let x := 1 / r - 1
    0 < x ∧ r = 1 / (1 + x) ∧
    (∀ n : ℕ, 0 < n → 0 < r ^ n ∧ r ^ n < 1 / ((n : ℝ) * x)) ∧
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) * x)) atTop (𝓝 0) := by
  let x := 1 / r - 1
  have hx : 0 < x := sub_pos.mpr ((lt_div_iff₀ hr).mpr (by simpa using hr'))
  have he : r = 1 / (1 + x) := by
    rw [show 1 + x = 1 / r by unfold x; ring, one_div_one_div]
  refine ⟨hx, he, fun n hn => ⟨pow_pos hr _, ?_⟩, ?_⟩
  · have h : (n : ℝ) * x < (1 + x) ^ n := by
      simpa only [Int.cast_natCast, zpow_natCast] using p094_l27 x hx n
    calc
      r ^ n = 1 / (1 + x) ^ n := by rw [he, one_div_pow]
      _ < _ := one_div_lt_one_div_of_lt (by positivity) h
  · change Tendsto (fun n : ℕ => 1 / ((n : ℝ) * x)) atTop (𝓝 0)
    simpa only [one_div, Pi.inv_def] using
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hx).inv_tendsto_atTop

abbrev PositiveGeometricSqueeze := p095_l04

theorem p095_l14 (r : ℝ) (hl : -1 < r) (hr : r < 0) :
    0 < -r ∧ -r < 1 ∧ ∀ n : ℕ, -((-r) ^ n) ≤ r ^ n ∧ r ^ n ≤ (-r) ^ n := by
  refine ⟨by linarith, by linarith, fun n => abs_le.mp ?_⟩
  simp only [abs_pow, abs_of_neg hr, le_refl]

abbrev NegativeGeometricSqueeze := p095_l14

theorem example_2_32 (r : ℝ) :
    (1 < r → Tendsto (fun n : ℕ => r ^ n) atTop atTop) ∧
    (r ≤ -1 → ¬ ∃ L : ℝ, Tendsto (fun n : ℕ => r ^ n) atTop (𝓝 L)) ∧
    (r = 1 → (∀ n : ℕ, r ^ n = 1) ∧ Tendsto (fun n : ℕ => r ^ n) atTop (𝓝 1)) ∧
    (-1 < r → r < 1 → Tendsto (fun n : ℕ => r ^ n) atTop (𝓝 0)) := by
  refine ⟨tendsto_pow_atTop_atTop_of_one_lt, ?_, ?_,
    fun hl hu => tendsto_pow_atTop_nhds_zero_of_abs_lt_one (abs_lt.mpr ⟨hl, hu⟩)⟩
  · rintro hr ⟨L, hL⟩
    have e : L = L * r := by
      apply tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr hL)
      simpa only [pow_succ] using hL.mul_const r
    have h : L * (1 - r) = 0 := by nlinarith
    have h₀ := (mul_eq_zero.mp h).resolve_right (by linarith)
    rw [h₀] at hL
    exact (abs_lt.mp (tendsto_pow_atTop_nhds_zero_iff.mp hL)).1.not_ge hr
  · rintro rfl
    exact ⟨one_pow, by simpa only [one_pow] using
      (tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ)))⟩

abbrev GeometricProgressionCases := example_2_32

theorem p095_l22 (n : ℕ) (hn : 2 ≤ n) (x : ℝ) (hx : 0 < x) :
    (n : ℝ) * (n - 1 : ℝ) * x ^ 2 / 2 < (1 + x) ^ n := by
  have bound (k : ℕ) :
      1 + (k : ℝ) * x + k * (k - 1 : ℝ) * x ^ 2 / 2 ≤ (1 + x) ^ k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hk : 0 ≤ (k : ℝ) * (k - 1 : ℝ) * x ^ 3 := by
        cases k with
        | zero => simp
        | succ k =>
          rw [Nat.cast_succ, add_sub_cancel_right]
          positivity
      rw [Nat.cast_succ, pow_succ (1 + x) k]
      nlinarith [mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 + x by positivity)]
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  linarith [bound n, mul_pos hn' hx]

abbrev QuadraticLowerEstimateForPowers := p095_l22

theorem p095_l24 (n : ℕ) (hn : 2 ≤ n) :
    let x := (n : ℝ) ^ (1 / (n : ℝ)) - 1
    0 < x ∧ (1 + x) ^ n = (n : ℝ) ∧ 0 < x ^ 2 ∧ x ^ 2 < 2 / (n - 1 : ℝ) := by
  let x := (n : ℝ) ^ (1 / (n : ℝ)) - 1
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans hn'
  have hx : 0 < x := sub_pos.mpr (Real.one_lt_rpow hn' (by positivity))
  have he : (1 + x) ^ n = (n : ℝ) := by
    rw [show 1 + x = (n : ℝ) ^ (1 / (n : ℝ)) by unfold x; ring, one_div]
    exact Real.rpow_inv_natCast_pow (by positivity) (by omega)
  refine ⟨hx, he, pow_pos hx _, ?_⟩
  have h := p095_l22 n hn x hx
  rw [he] at h
  change x ^ 2 < 2 / ((n : ℝ) - 1)
  rw [lt_div_iff₀ (sub_pos.mpr hn')]
  refine lt_of_mul_lt_mul_left ?_ (Nat.cast_nonneg (α := ℝ) n)
  nlinarith

abbrev RootExcessSquaredEstimate := p095_l24

theorem example_2_33 :
    Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
  exact tendsto_rpow_div.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))

abbrev DiagonalRootsApproachOne := example_2_33

theorem p095_l35 :
    Tendsto (fun n : ℕ => (2 : ℝ) / (((n + 2 : ℕ) : ℝ) - 1)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ)) - 1)
      atTop (𝓝 0) := by
  constructor
  · refine ((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp
      (tendsto_add_atTop_nat 1)).congr (fun n => ?_)
    rw [show ((n + 2 : ℕ) : ℝ) - 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring]
    rfl
  · simpa only [sub_self] using example_2_33.sub_const 1

abbrev RootExcessAndSquaredMajorantVanish := p095_l35

theorem p095_l37 (C : ℝ) (hC : 0 < C) :
    Tendsto (fun n : ℕ => C ^ (1 / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
  have h := (Real.continuous_const_rpow hC.ne').tendsto (0 : ℝ)
  simpa only [Function.comp_def, Real.rpow_zero] using
    h.comp ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))

abbrev FixedPositiveRootsApproachOne := p095_l37

theorem p096_l04 (C : ℝ) (hC : 1 < C) :
    ∀ᶠ n : ℕ in atTop, 1 < C ^ (1 / ((n + 1 : ℕ) : ℝ)) ∧
      C ^ (1 / ((n + 1 : ℕ) : ℝ)) < ((n + 1 : ℕ) : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ)) := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  filter_upwards [h.eventually (eventually_gt_atTop C)] with n hn
  exact ⟨Real.one_lt_rpow hC (by positivity),
    Real.rpow_lt_rpow (by linarith : 0 ≤ C) hn (by positivity)⟩

abbrev FixedRootEventuallyBelowDiagonal := p096_l04

theorem p096_l11 (C : ℝ) (hC : 0 < C) (h : C < 1) :
    1 < 1 / C ∧ ∀ n : ℕ,
      C ^ (1 / ((n + 1 : ℕ) : ℝ)) = 1 / (1 / C) ^ (1 / ((n + 1 : ℕ) : ℝ)) := by
  refine ⟨(lt_div_iff₀ hC).mpr (by simpa using h), fun n => ?_⟩
  simp only [one_div, Real.inv_rpow hC.le, inv_inv]

abbrev ReciprocalFixedRootFormula := p096_l11

theorem p096_l27 (x : ℝ) (n : ℕ) :
    (1 - x) * (∑ i ∈ Finset.range (n + 1), x ^ i) = 1 - x ^ (n + 1) := by
  rw [mul_comm, geom_sum_mul_neg]

abbrev FiniteGeometricCancellation := p096_l27

theorem p096_l42 (x : ℝ) (hx : |x| < 1) :
    Tendsto (fun n : ℕ => x ^ (n + 1)) atTop (𝓝 0) := by
  exact (tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hx)

abbrev ShiftedGeometricRemainderVanishes := p096_l42

theorem example_2_34 (x : ℝ) (hl : -1 < x) (hu : x < 1) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), x ^ i) atTop (𝓝 (1 / (1 - x))) := by
  rw [one_div]
  exact (hasSum_geometric_of_abs_lt_one (abs_lt.mpr ⟨hl, hu⟩)).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)

abbrev GeometricPartialSumsLimit := example_2_34

theorem p096_l45 :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), (1 : ℝ) / 2 ^ i) atTop (𝓝 2) := by
  simpa only [one_div_pow, show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num] using
    example_2_34 (1 / 2) (by norm_num) (by norm_num)

abbrev HalvingPartialSumsLimit := p096_l45

private theorem rationalPrefix (d : ℕ → Fin 10) (n : ℕ) :
    ∃ q : ℚ, (q : ℝ) = ∑ i ∈ Finset.range n, Real.ofDigitsTerm d i := by
  refine ⟨∑ i ∈ Finset.range n, ((d i).val : ℚ) * ((10 : ℚ) ^ (i + 1))⁻¹, ?_⟩
  simp [Real.ofDigitsTerm]

theorem p097_l06 (d : ℕ → Fin 10) (a p : ℕ) (hp : 0 < p)
    (h : ∀ i, d (i + a + p) = d (i + a)) : ∃ q : ℚ, Real.ofDigits d = (q : ℝ) := by
  let t := fun i => d (i + a)
  have ht : (fun i => t (i + p)) = t := by
    funext i
    unfold t
    rw [show i + p + a = i + a + p by omega, h]
  obtain ⟨u, hu⟩ := rationalPrefix d a
  obtain ⟨v, hv⟩ := rationalPrefix t p
  have he := Real.ofDigits_eq_sum_add_ofDigits t p
  rw [ht, ← hv] at he
  have hpow : (1 : ℝ) < 10 ^ p := one_lt_pow₀ (by norm_num) hp.ne'
  have hn : 1 - ((10 : ℝ) ^ p)⁻¹ ≠ 0 :=
    sub_ne_zero.mpr ((inv_lt_one_of_one_lt₀ hpow).ne')
  have he' : Real.ofDigits t = (v : ℝ) / (1 - ((10 : ℝ) ^ p)⁻¹) := by
    rw [eq_div_iff hn]
    norm_num at he
    nlinarith
  refine ⟨u + ((10 : ℚ) ^ a)⁻¹ * (v / (1 - ((10 : ℚ) ^ p)⁻¹)), ?_⟩
  rw [Real.ofDigits_eq_sum_add_ofDigits d a, ← hu]
  change (u : ℝ) + (((10 : ℕ) : ℝ) ^ a)⁻¹ * Real.ofDigits t = _
  rw [he']
  push_cast; rfl

abbrev EventuallyRepeatingDecimalIsRational := p097_l06

private theorem decimalMargin (d : ℕ → Fin 10) (n : ℕ) :
    (∑ i ∈ Finset.range n, Real.ofDigitsTerm d i) ≤ 1 - ((10 : ℝ) ^ n)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Real.ofDigitsTerm_le (digits := d) (n := n)
    norm_num only [Nat.cast_ofNat, pow_succ, mul_inv] at h
    rw [Finset.sum_range_succ, pow_succ, mul_inv]
    linarith

theorem example_2_35 (d : ℕ → Fin 10) :
    let s := fun n : ℕ => ∑ i ∈ Finset.range (n + 1), Real.ofDigitsTerm d i
    Monotone s ∧ (∀ n, s n < 1) ∧ Tendsto s atTop (𝓝 (Real.ofDigits d)) := by
  refine ⟨monotone_nat_of_le_succ ?_, fun n => ?_, ?_⟩
  · intro n
    rw [Finset.sum_range_succ _ (n + 1)]
    exact le_add_of_nonneg_right Real.ofDigitsTerm_nonneg
  · exact (decimalMargin d (n + 1)).trans_lt (sub_lt_self _ (by positivity))
  · exact (Real.summable_ofDigitsTerm (digits := d)).hasSum.tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)

abbrev DecimalTruncationsConverge := example_2_35

end

end Bruckner.ElementaryRealAnalysis.Chapter02
