import Bruckner.ElementaryRealAnalysis.Chapter03.Ordered
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! §3.12. Powers of individual terms and powers of running totals. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset
open scoped Topology

/-- The exponent in the display is independent of the summation index.
Already the fixed choice `n = 1` can turn a square series into the harmonic series. -/
theorem exercise_3_12_12_counterexample :
    ∃ a : ℕ → ℝ, (∀ k, 0 < a k) ∧ (∃ s, OrderedSum a s) ∧
      ¬ ∃ s, OrderedSum (fun k => a k ^ ((1 : ℝ) / (1 + 1))) s := by
  let a := fun k : ℕ => (1 / ((k : ℝ) + 1)) ^ 2
  have hs : Summable a := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr
      (show 1 < (2 : ℕ) by decide))
    simpa only [a, Nat.cast_add, Nat.cast_one, one_div, inv_pow] using h
  refine ⟨a, fun k => by dsimp [a]; positivity, ⟨_, hs.hasSum.tendsto_sum_nat⟩, ?_⟩
  rintro ⟨s, h⟩
  have he (k : ℕ) : a k ^ ((1 : ℝ) / (1 + 1)) = 1 / ((k : ℝ) + 1) := by
    rw [show (1 : ℝ) + 1 = 2 by norm_num, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_sq (by positivity)
  simp only [he] at h
  exact not_tendsto_nhds_of_tendsto_atTop Real.tendsto_sum_range_one_div_nat_succ_atTop s h

abbrev FixedExponentFailsForInverseSquares := exercise_3_12_12_counterexample

private theorem diagonalPowerBound {x : ℝ} (hx : 0 < x) (m : ℕ) :
    x ^ ((m : ℝ) / (m + 1)) ≤ 2 * x + (1 / 2 : ℝ) ^ m := by
  let p := (m : ℝ) / (m + 1)
  let q := ((m : ℝ) + 1)⁻¹
  have hd : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have he : p + q = 1 := by
    dsimp only [p, q]
    field_simp
  rcases le_total x ((1 / 2 : ℝ) ^ (m + 1)) with h | h
  · have hb := Real.rpow_le_rpow hx.le h (show 0 ≤ p by dsimp [p]; positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Nat.cast_succ, show ((m : ℝ) + 1) * p = m by dsimp [p]; field_simp,
      Real.rpow_natCast] at hb
    exact hb.trans (le_add_of_nonneg_left (by positivity))
  · have hb := Real.rpow_le_rpow (by positivity) h (show 0 ≤ q by dsimp [q]; positivity)
    have hq : q = ((↑(m + 1) : ℝ))⁻¹ := by simp [q]
    rw [hq, Real.pow_rpow_inv_natCast (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (Nat.succ_ne_zero m), ← hq] at hb
    have hprod := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hx.le p)
    rw [← Real.rpow_add hx, he, Real.rpow_one] at hprod
    change x ^ p ≤ _
    linarith [show 0 ≤ (1 / 2 : ℝ) ^ m by positivity]

/-- Diagonal interpretation: term number `k + 1` uses exponent `(k + 1)/(k + 2)`. -/
theorem exercise_3_12_12_corrected {a : ℕ → ℝ} {s : ℝ} (hp : ∀ k, 0 < a k)
    (hs : OrderedSum a s) :
    ∃ t, OrderedSum (fun k => a k ^ (((k : ℝ) + 1) / (k + 2))) t := by
  have ha := ((hasSum_iff_tendsto_nat_of_nonneg (fun k => (hp k).le) s).mpr hs).summable
  have hg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmaj := (ha.mul_left 2).add ((summable_nat_add_iff 1).mpr hg)
  suffices h : Summable (fun k => a k ^ (((k : ℝ) + 1) / (k + 2))) from
    ⟨_, h.hasSum.tendsto_sum_nat⟩
  refine Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (hp k).le _) ?_ hmaj
  intro k
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num]
    using diagonalPowerBound (hp k) (k + 1)

abbrev ConvergenceOfDiagonalPowers := @exercise_3_12_12_corrected

private theorem reciprocalPowerStep {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 1 < p) :
    (p - 1) * ((b - a) / b ^ p) ≤ a / a ^ p - b / b ^ p := by
  have h := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ b / a - 1 by linarith [div_pos hb ha]) hp.le
  rw [show 1 + (b / a - 1) = b / a by ring, Real.div_rpow hb.le ha.le] at h
  have hap := Real.rpow_pos_of_pos ha p
  have hbp := Real.rpow_pos_of_pos hb p
  field_simp at h ⊢
  nlinarith only [h]

private theorem weightedPrefixConverges {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) {p : ℝ}
    (hp : 1 < p) :
    ∃ t, OrderedSum (fun k => a k / (∑ i ∈ range (k + 1), a i) ^ p) t := by
  let s := fun k => ∑ i ∈ range (k + 1), a i
  have hs (k : ℕ) : 0 < s k := by
    dsimp [s]
    rw [sum_range_succ]
    exact add_pos_of_nonneg_of_pos (sum_nonneg fun i _ => (ha i).le) (ha k)
  let u := fun k => s k / s k ^ p
  let v := fun k => a (k + 1) / s (k + 1) ^ p
  have hstep (k : ℕ) : (p - 1) * v k ≤ u k - u (k + 1) := by
    have h := reciprocalPowerStep (hs k) (hs (k + 1)) hp
    have he : s (k + 1) - s k = a (k + 1) := by
      dsimp [s]
      rw [sum_range_succ, add_sub_cancel_left]
    rw [he] at h
    exact h
  have hv : Summable v := by
    apply summable_of_sum_range_le (c := u 0 / (p - 1))
    · exact fun k => div_nonneg (ha _).le (Real.rpow_nonneg (hs _).le p)
    intro n
    rw [le_div_iff₀ (sub_pos.mpr hp), mul_comm, mul_sum]
    calc
      _ ≤ ∑ i ∈ range n, (u i - u (i + 1)) := sum_le_sum (fun i _ => hstep i)
      _ = u 0 - u n := sum_range_sub' u n
      _ ≤ u 0 := sub_le_self _ (div_nonneg (hs n).le (Real.rpow_nonneg (hs n).le p))
  apply (theorem_3_11 _ 1).mpr
  simpa only [v, s, Nat.add_comm 1] using
    (show ∃ t, OrderedSum v t from ⟨_, hv.hasSum.tendsto_sum_nat⟩)

theorem exercise_3_12_14 {a : ℕ → ℝ} (ha : ∀ i, 0 < a i)
    (hd : ¬ ∃ s, OrderedSum a s) (p : ℝ) :
    (∃ t, OrderedSum (fun k => a k / (∑ i ∈ range (k + 1), a i) ^ p) t) ↔ 1 < p := by
  refine ⟨?_, weightedPrefixConverges ha⟩
  rintro ⟨t, ht⟩
  by_contra! hp
  let s := fun n => ∑ i ∈ range n, a i
  let v := fun k => a k / s (k + 1) ^ p
  have hs : Tendsto s atTop atTop := by
    apply (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i => (ha i).le)).mp
    exact fun h => hd ⟨_, h.hasSum.tendsto_sum_nat⟩
  have sm : StrictMono s := by
    apply strictMono_nat_of_lt_succ
    intro n
    dsimp [s]
    rw [sum_range_succ]
    exact lt_add_of_pos_right _ (ha n)
  have spos (k : ℕ) : 0 < s (k + 1) := by
    have h := sm (Nat.zero_lt_succ k)
    simpa [s] using h
  have vp (k : ℕ) : 0 < v k := div_pos (ha k) (Real.rpow_pos_of_pos (spos k) _)
  change OrderedSum v t at ht
  obtain ⟨m, hm, hmt⟩ := ((hs.eventually (eventually_ge_atTop 1)).and
    ((show Tendsto (fun n => ∑ i ∈ range n, v i) atTop (𝓝 t) from ht).eventually
      (lt_mem_nhds (show t - 1 / 2 < t by linarith)))).exists
  change 1 ≤ s m at hm
  change t - 1 / 2 < ∑ i ∈ range m, v i at hmt
  obtain ⟨j, hj⟩ := ((hs.comp (tendsto_add_atTop_nat m)).eventually
    (eventually_ge_atTop (2 * s m))).exists
  change 2 * s m ≤ s (j + m) at hj
  rw [Nat.add_comm] at hj
  have hblock : (∑ i ∈ range j, v (m + i)) < 1 / 2 := by
    have hV := (hasSum_iff_tendsto_nat_of_nonneg (fun i => (vp i).le) t).mpr ht
    have hle := sum_le_hasSum (range (m + j)) (fun i _ => (vp i).le) hV
    rw [sum_range_add] at hle
    linarith
  have hlow : s (m + j) - s m ≤ s (m + j) * ∑ i ∈ range j, v (m + i) := by
    have he : s (m + j) - s m = ∑ i ∈ range j, a (m + i) := by
      dsimp [s]
      rw [sum_range_add, add_sub_cancel_left]
    rw [he, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have h₁ : 1 ≤ s (m + i + 1) := hm.trans (sm.monotone (by omega))
    have h₂ : s (m + i + 1) ≤ s (m + j) :=
      sm.monotone (by have := mem_range.mp hi; omega)
    have hpow : s (m + i + 1) ^ p ≤ s (m + j) := by
      exact (Real.rpow_le_rpow_of_exponent_le h₁ hp).trans (by rwa [Real.rpow_one])
    calc
      _ = s (m + i + 1) ^ p * v (m + i) :=
        (mul_div_cancel₀ _ (Real.rpow_pos_of_pos (spos _) p).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow (vp _).le
  have hpos : 0 < s (m + j) := by linarith
  have hlt := mul_lt_mul_of_pos_left hblock hpos
  linarith

abbrev RunningTotalPowerThreshold := @exercise_3_12_14

end Bruckner.ElementaryRealAnalysis.Chapter03
