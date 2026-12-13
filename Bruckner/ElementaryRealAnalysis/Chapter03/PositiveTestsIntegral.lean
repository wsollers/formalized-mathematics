import Bruckner.ElementaryRealAnalysis.Chapter03.PositiveTests
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Log

/-! §§3.6.7–3.6.8. Dyadic blocks and comparison with a moving integral. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset PositiveTest
open scoped Topology
noncomputable section

namespace PositiveTest

def block (a : ℕ → ℝ) (j : ℕ) := (2 : ℝ)^j * a (2^j - 1)

lemma block_iff {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hm : Antitone a) :
    Summable (block a) ↔ Summable a := by
  let f (k : ℕ) := a (k-1)
  have h := summable_condensed_iff_of_nonneg (f := f) (fun _ => ha _)
    (fun _ _ _ h => hm (Nat.sub_le_sub_right h 1))
  have ht : Summable f ↔ Summable a := by
    rw [← summable_nat_add_iff 1]
    simp only [f, Nat.add_sub_cancel]
  exact h.trans ht

lemma cast_block (j : ℕ) : index (2^j - 1) = (2 : ℝ)^j := by
  unfold index
  rw [Nat.cast_sub (Nat.one_le_two_pow : 1 ≤ 2 ^ j)]
  simp

end PositiveTest

theorem p173_l13 {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hm : Antitone a) (p : ℕ) :
    (∑ k ∈ Ico 1 (2^(p+1)), a (k-1)) ≤ ∑ j ∈ range (p+1), block a j ∧
    (∑ j ∈ range (p+1), block a j) / 2 ≤ ∑ k ∈ Ico 1 (2^p+1), a (k-1) := by
  let f (k : ℕ) := a (k-1)
  have hf : Antitone f := fun _ _ h => hm (Nat.sub_le_sub_right h 1)
  constructor
  · simpa only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, f, block] using
      Finset.le_sum_condensed' (f := f) (fun _ _ _ h => hf h) (p+1)
  · have h : (∑ j ∈ range (p+1), block a j) ≤
        f 1 + 2 * ∑ k ∈ Ico 2 (2^p+1), f k := by
      simpa only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, f, block] using
        Finset.sum_condensed_le (f := f) (fun _ _ _ h => hf h) p
    have he : (∑ k ∈ Ico 1 (2^p+1), f k) = f 1 + ∑ k ∈ Ico 2 (2^p+1), f k := by
      rw [← sum_Ico_consecutive f (show 1 ≤ 2 by decide)
        (show 2 ≤ 2^p+1 from Nat.succ_le_succ (Nat.one_le_two_pow : 1 ≤ 2 ^ p))]
      simp
    change _ ≤ ∑ k ∈ Ico 1 (2^p+1), f k
    rw [he]
    have h1 : 0 ≤ f 1 := ha _
    linarith

abbrev DyadicPrefixEstimates := @p173_l13

theorem p172_l37 (p : ℕ) :
    ((p : ℝ) + 1) / 2 ≤ ∑ k ∈ Ico 1 (2^p+1), 1 / index (k-1) := by
  have h (n : ℕ) : 0 ≤ 1 / index n := (one_div_pos.mpr (index_pos n)).le
  have hm : Antitone (fun n => 1 / index n) := by
    intro m n hmn
    exact one_div_le_one_div_of_le (index_pos m) (by unfold index; gcongr)
  have he (j : ℕ) : block (fun n => 1 / index n) j = 1 := by
    rw [block, cast_block, one_div, mul_inv_cancel₀ (by positivity)]
  have hb := (p173_l13 h hm p).2
  simp_rw [he] at hb
  simpa using hb

abbrev DyadicHarmonicLowerBound := p172_l37

theorem theorem_3_32 {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hm : Antitone a)
    (_hz : Tendsto a atTop (𝓝 0)) :
    Conv a ↔ Conv (fun n => (2 : ℝ)^(n+1) * a (2^(n+1)-1)) := by
  have hb (n : ℕ) : 0 ≤ block a (n+1) := mul_nonneg (by positivity) (ha _)
  exact (conv_iff ha).trans ((block_iff ha hm).symm.trans
    ((summable_nat_add_iff (f := block a) 1).symm.trans (conv_iff hb).symm))

abbrev CauchyCondensation := @theorem_3_32

theorem example_3_33 (p : ℝ) :
    (Conv (fun n => 1 / index n ^ p) ↔ 1 < p) ∧
    (0 < p → Antitone (fun n => 1 / index n ^ p) ∧
      Tendsto (fun n => 1 / index n ^ p) atTop (𝓝 0) ∧
      (Conv (fun n => 1 / index n ^ p) ↔ Conv (fun n : ℕ => ((2 : ℝ)^(1-p))^(n+1)))) ∧
    (p ≤ 0 → ∀ n, 1 ≤ 1 / index n ^ p) := by
  refine ⟨power_iff p, ?_, ?_⟩
  · intro hp
    have hn (n : ℕ) := Real.rpow_pos_of_pos (index_pos n) p
    have hm : Antitone (fun n => 1 / index n ^ p) := by
      intro m n h
      exact one_div_le_one_div_of_le (hn m) (Real.rpow_le_rpow (index_pos m).le
        (by unfold index; gcongr) hp.le)
    have hz : Tendsto (fun n => 1 / index n ^ p) atTop (𝓝 0) := by
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hp).comp index_top)
    refine ⟨hm, hz, ?_⟩
    have he (j : ℕ) : (2 : ℝ)^j * (1 / index (2^j-1)^p) = ((2 : ℝ)^(1-p))^j := by
      rw [cast_block, Real.rpow_sub zero_lt_two, Real.rpow_one, div_pow, ← Real.rpow_natCast_mul
        zero_lt_two.le, mul_comm (j : ℝ), Real.rpow_mul_natCast zero_lt_two.le, mul_one_div]
    simpa only [he] using theorem_3_32 (fun n => (one_div_pos.mpr (hn n)).le) hm hz
  · intro hp n
    rw [le_div_iff₀ (Real.rpow_pos_of_pos (index_pos n) p), one_mul]
    exact Real.rpow_le_one_of_one_le_of_nonpos (index_one n) hp

abbrev CondensingPowerSeries := example_3_33

theorem corollary_3_34 {a : ℕ → ℝ} (hm : Antitone a) (h : Conv a) :
    Tendsto (fun n => index n * a n) atTop (𝓝 0) := by
  have ha (n : ℕ) : 0 ≤ a n := by
    apply le_of_tendsto (p162_l09 h)
    filter_upwards [eventually_ge_atTop n] with k hk using hm hk
  have hz := ((block_iff ha hm).mpr ((conv_iff ha).mp h)).tendsto_atTop_zero
  let j (n : ℕ) := Nat.log 2 (n+1)
  have hj : Tendsto j atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop (2^m)] with n hn
    exact Nat.le_log_of_pow_le (by decide : 1 < 2) (hn.trans (Nat.le_succ _))
  have ht : Tendsto (fun n => 2 * block a (j n)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using (hz.comp hj).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => mul_nonneg (index_pos n).le (ha n)) ?_
  intro n
  have h1 : 2 ^ j n ≤ n+1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  have h2 : index n ≤ 2 * (2 : ℝ) ^ j n := by
    have hn : n+1 ≤ 2 * 2 ^ j n := by
      rw [← pow_succ']
      exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+1)).le
    unfold index
    exact_mod_cast hn
  simp only [block]
  rw [← mul_assoc]
  exact mul_le_mul h2 (hm (by omega)) (ha n) (by positivity)

abbrev AbelMonotoneSeriesDecay := @corollary_3_34

theorem p175_l36 {f : ℝ → ℝ} (hm : AntitoneOn f (Set.Ici 1)) (n : ℕ) :
    (∫ x in (1 : ℝ)..1 + (↑(n+1 : ℕ) : ℝ), f x) ≤
        ∑ k ∈ range (n+1), f (1+(k : ℝ)) ∧
    (∑ k ∈ range (n+1), f (1+(k : ℝ))) ≤ f 1 + ∫ x in (1 : ℝ)..1 + (n : ℝ), f x := by
  have hi (m : ℕ) : AntitoneOn f (Set.Icc 1 (1 + (m : ℝ))) :=
    hm.mono (fun _ hx => hx.1)
  refine ⟨(hi (n+1)).integral_le_sum, ?_⟩
  rw [sum_range_succ', Nat.cast_zero, add_zero, add_comm]
  exact add_le_add le_rfl (hi n).sum_le_integral

abbrev IntegralSandwichForPrefixes := @p175_l36

theorem theorem_3_35 {f : ℝ → ℝ} (hn : ∀ x, 1 ≤ x → 0 ≤ f x)
    (hm : AntitoneOn f (Set.Ici 1)) :
    ((∃ l, Tendsto (fun y : ℝ => ∫ x in (1 : ℝ)..y, f x) atTop (𝓝 l)) →
      Conv (fun n : ℕ => f (1+(n : ℝ)))) ∧
    (Tendsto (fun y : ℝ => ∫ x in (1 : ℝ)..y, f x) atTop atTop →
      ¬ Conv (fun n : ℕ => f (1+(n : ℝ)))) := by
  let s (n : ℕ) := ∑ k ∈ range n, f (1+(k : ℝ))
  let F (y : ℝ) := ∫ x in (1 : ℝ)..y, f x
  have ht : Tendsto (fun n : ℕ => 1 + (n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_left zero_le_one) tendsto_natCast_atTop_atTop
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨b, hb⟩ := (hl.comp ht).bddAbove_range
    apply (p161_l52 (a := fun n : ℕ => f (1+(n : ℝ)))
      (fun n => hn _ (le_add_of_nonneg_right (Nat.cast_nonneg n)))).mpr
    refine ⟨max 0 (f 1 + b), Set.forall_mem_range.mpr ?_⟩
    intro n
    cases n with
    | zero => simpa only [range_zero, sum_empty] using (le_max_left (0 : ℝ) (f 1 + b))
    | succ n =>
      have h : F (1 + (n : ℝ)) ≤ b := hb (Set.mem_range_self n)
      exact (p175_l36 hm n).2.trans ((add_le_add le_rfl h).trans (le_max_right _ _))
  · rintro hl ⟨x, hx⟩
    have h : Tendsto (fun n => s (n+1)) atTop atTop :=
      tendsto_atTop_mono (fun n => (p175_l36 hm n).1)
        ((hl.comp ht).comp (tendsto_add_atTop_nat 1))
    exact not_tendsto_nhds_of_tendsto_atTop h x
      ((show Tendsto s atTop (𝓝 x) from hx).comp (tendsto_add_atTop_nat 1))

abbrev IntegralTest := @theorem_3_35

theorem example_3_36 :
    (Tendsto (fun y : ℝ => ∫ x in (1 : ℝ)..y, 1 / x) atTop atTop ∧
      ¬ Conv (fun n => 1 / index n)) ∧
    ∀ p : ℝ, 1 < p →
      Tendsto (fun y : ℝ => ∫ x in (1 : ℝ)..y, 1 / x ^ p) atTop (𝓝 (1 / (p-1))) ∧
      Conv (fun n => 1 / index n ^ p) := by
  constructor
  · refine ⟨?_, harmonic⟩
    refine Real.tendsto_log_atTop.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [integral_one_div_of_pos zero_lt_one hy, div_one]
  · intro p hp
    refine ⟨?_, (power_iff p).mpr hp⟩
    have ht := ((tendsto_rpow_neg_atTop (sub_pos.mpr hp)).const_sub 1).div_const (p-1)
    rw [sub_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    have h0 : (0 : ℝ) ∉ Set.uIcc 1 y := by
      rw [Set.uIcc_of_le hy]
      exact fun h => not_le_of_gt zero_lt_one h.1
    have he : (∫ x in (1 : ℝ)..y, 1 / x ^ p) = ∫ x in (1 : ℝ)..y, x ^ (-p) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hy] at hx
      dsimp only
      rw [Real.rpow_neg (zero_le_one.trans hx.1), one_div]
    rw [he, integral_rpow (r := -p) (Or.inr ⟨by linarith, h0⟩), Real.one_rpow,
      show -p + 1 = -(p-1) by ring, div_neg_eq_neg_div, ← neg_div, neg_sub]
    ring

abbrev HarmonicAndPowerIntegrals := example_3_36

theorem p176_l04 :
    Tendsto (fun y : ℝ => ∫ x in (1 : ℝ)..y, 1 / x ^ 2) atTop (𝓝 1) ∧
    ∃ x, OrderedSum (fun n => 1 / index n ^ 2) x ∧ 1 < x := by
  obtain ⟨x, hx⟩ := square
  refine ⟨?_, x, hx, ?_⟩
  · have ht := (example_3_36.2 2 (by norm_num)).1
    norm_num [Real.rpow_two] at ht
    simpa only [one_div] using ht
  · have h := p162_l49 (a := fun n => 1 / index n ^ 2) (fun _ => by positivity)
      (fun _ => le_rfl) hx 2
    norm_num [sum_range_succ, index] at h
    linarith

abbrev IntegralAndSeriesValuesDiffer := p176_l04

end

end Bruckner.ElementaryRealAnalysis.Chapter03
