import Bruckner.ElementaryRealAnalysis.Chapter03.PowerTests
import Bruckner.ElementaryRealAnalysis.Chapter03.AdvancedTestsBinomial
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! §3.6, Exercise 26. Generalized binomial coefficients, including the two
boundary points. At the positive endpoint the argument uses ordered sums. -/

noncomputable section

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset
open scoped Topology

theorem p194_l23 (m : ℝ) (k : ℕ) :
    Ring.choose m k = (∏ j ∈ range k, (m - j)) / (k.factorial : ℝ) := by
  simpa only [BinomialSeriesTerm, p183_l22, one_pow, mul_one] using p183_l23 m 1 k

abbrev BinomialCoefficientFallingProduct := p194_l23

theorem exercise_3_6_26_a (m : ℕ) (x : ℝ) :
    (∀ k : ℕ, m < k → Ring.choose (m : ℝ) k = 0) ∧
    OrderedSum (PowerSeriesTerms (Ring.choose (m : ℝ)) x) ((1 + x) ^ m) := by
  refine ⟨fun k hk => ?_, (p183_l31 m x).2⟩
  rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hk, Nat.cast_zero]

abbrev BinomialSeriesAtNaturalExponent := exercise_3_6_26_a

theorem exercise_3_6_26_b (m x : ℝ) (hx : |x| < 1) :
    PowerAbsolutely (Ring.choose m) x := by
  apply powerAbsoluteInside
  have h : 1 ≤ PowerRadius (Ring.choose m) :=
    binomialSeries_radius_ge_one (𝔸 := ℝ) (a := m)
  exact lt_of_lt_of_le (ENNReal.ofReal_lt_one.mpr hx) h

abbrev BinomialSeriesInsideUnitInterval := exercise_3_6_26_b

private def signedBinomial (m : ℝ) (n : ℕ) : ℝ := Ring.choose m n * (-1) ^ n

private theorem signedBinomialStep (m : ℝ) (n : ℕ) :
    signedBinomial m (n + 1) =
      signedBinomial m n * (((n : ℝ) - m) / ((n : ℝ) + 1)) := by
  unfold signedBinomial
  rw [Advanced.choose_step, Advanced.index, pow_succ]
  ring

/-- A nonzero limiting magnitude would force a harmonic lower bound on
the successive decreases, whose sum is bounded by the first magnitude. -/
private theorem harmonicDecay (f : ℕ → ℝ) (N : ℕ) (d : ℝ) (hd : 0 < d)
    (hf : ∀ n, 0 ≤ f n)
    (hstep : ∀ n, f n - f (n + 1) = f n * d / (((N + n : ℕ) : ℝ) + 1)) :
    Antitone f ∧ Tendsto f atTop (𝓝 0) := by
  have hmono : Antitone f := by
    apply antitone_nat_of_succ_le
    intro n
    rw [← sub_nonneg, hstep]
    exact div_nonneg (mul_nonneg (hf n) hd.le) (by positivity)
  refine ⟨hmono, ?_⟩
  have hbd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hf n⟩
  let L := ⨅ n, f n
  have hlim : Tendsto f atTop (𝓝 L) := tendsto_atTop_ciInf hmono hbd
  have hL : 0 ≤ L := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hf
  suffices L = 0 by rwa [this] at hlim
  by_contra hn
  have hpos : 0 < L * d := mul_pos (lt_of_le_of_ne hL (Ne.symm hn)) hd
  have hs : Summable (fun n : ℕ => 1 / (((N + n : ℕ) : ℝ) + 1)) := by
    apply summable_of_sum_range_le (c := f 0 / (L * d)) (fun n => by positivity)
    intro n
    rw [le_div_iff₀ hpos, sum_mul]
    calc
      _ ≤ ∑ i ∈ range n, (f i - f (i + 1)) := by
        apply sum_le_sum
        intro i _
        rw [hstep, one_div, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (ciInf_le hbd i) hd.le) (by positivity)
      _ = f 0 - f n := sum_range_sub' f n
      _ ≤ f 0 := sub_le_self _ (hf n)
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff (N + 1)).mp
  refine hs.congr fun n => ?_
  rw [← Nat.add_assoc, Nat.add_comm n N, Nat.cast_add (N + n), Nat.cast_one]

private theorem binomialTail (m : ℝ) (hm : -1 < m) :
    ∃ (N : ℕ) (c : ℝ),
      Antitone (fun n => |signedBinomial m (N + n)|) ∧
      Tendsto (fun n => |signedBinomial m (N + n)|) atTop (𝓝 0) ∧
      ∀ n, signedBinomial m (N + n) = c * |signedBinomial m (N + n)| := by
  obtain ⟨N, hN⟩ := exists_nat_gt m
  let b (n : ℕ) := signedBinomial m (N + n)
  let r (n : ℕ) := (((N + n : ℕ) : ℝ) - m) / (((N + n : ℕ) : ℝ) + 1)
  have hr (n : ℕ) : 0 ≤ r n := by
    have h : m < ((N + n : ℕ) : ℝ) :=
      hN.trans_le (Nat.cast_le.mpr (Nat.le_add_right N n))
    exact div_nonneg (sub_nonneg.mpr h.le) (by positivity)
  have hrec (n : ℕ) : b (n + 1) = b n * r n := by
    unfold b r
    rw [← Nat.add_assoc, signedBinomialStep]
  have habs (n : ℕ) : |b (n + 1)| = |b n| * r n := by
    rw [hrec, abs_mul, abs_of_nonneg (hr n)]
  have hstep (n : ℕ) :
      |b n| - |b (n + 1)| = |b n| * (m + 1) / (((N + n : ℕ) : ℝ) + 1) := by
    rw [habs]
    unfold r
    field_simp <;> ring
  obtain ⟨hmono, hlim⟩ :=
    harmonicDecay (fun n => |b n|) N (m + 1) (by linarith) (fun n => abs_nonneg _) hstep
  obtain ⟨c, hc⟩ : ∃ c : ℝ, b 0 = c * |b 0| := by
    rcases le_total 0 (b 0) with h | h
    · exact ⟨1, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, by rw [abs_of_nonpos h, neg_one_mul, neg_neg]⟩
  refine ⟨N, c, hmono, hlim, ?_⟩
  change ∀ n, b n = c * |b n|
  intro n
  induction n with
  | zero => exact hc
  | succ n ih =>
    rw [habs, hrec, ← mul_assoc, ← ih]

theorem exercise_3_6_26_c (m : ℝ) (hm : -1 < m) :
    PowerConverges (Ring.choose m) 1 := by
  obtain ⟨N, c, hmono, hlim, hc⟩ := binomialTail m hm
  obtain ⟨s, hs⟩ := hmono.tendsto_alternating_series_of_tendsto_zero hlim
  have ha : OrderedSum (fun n => (-1) ^ n * |signedBinomial m (N + n)|) s := hs
  have he : (fun n => PowerSeriesTerms (Ring.choose m) 1 (N + n)) =
      fun n => ((-1 : ℝ) ^ N * c) * ((-1) ^ n * |signedBinomial m (N + n)|) := by
    funext n
    rw [PowerSeriesTerms, p193_l22, one_pow, mul_one]
    calc
      Ring.choose m (N + n) = (-1 : ℝ) ^ (N + n) * signedBinomial m (N + n) := by
        unfold signedBinomial
        rw [mul_left_comm, ← mul_pow, neg_mul_neg, one_mul, one_pow, mul_one]
      _ = (-1 : ℝ) ^ (N + n) * (c * |signedBinomial m (N + n)|) :=
        congrArg (fun t => (-1 : ℝ) ^ (N + n) * t) (hc n)
      _ = _ := by rw [pow_add]; ring
  apply (theorem_3_11 _ N).mpr
  rw [he]
  exact ⟨_, theorem_3_9 ha ((-1 : ℝ) ^ N * c)⟩

abbrev BinomialSeriesAtPositiveOne := exercise_3_6_26_c

theorem exercise_3_6_26_d (m : ℝ) (hm : 0 < m) :
    OrderedSum (PowerSeriesTerms (Ring.choose m) (-1)) 0 := by
  have he (n : ℕ) :
      ∑ k ∈ range (n + 1), PowerSeriesTerms (Ring.choose m) (-1) k =
        signedBinomial (m - 1) n := by
    induction n with
    | zero => simp [PowerSeriesTerms, p193_l22, signedBinomial, Ring.choose_zero_right]
    | succ n ih =>
      have hp : Ring.choose m (n + 1) =
          Ring.choose (m - 1) n + Ring.choose (m - 1) (n + 1) := by
        simpa only [sub_add_cancel] using Ring.choose_succ_succ (m - 1) n
      rw [sum_range_succ, ih, PowerSeriesTerms, p193_l22, hp]
      unfold signedBinomial
      rw [pow_succ]
      ring
  obtain ⟨N, _, _, hlim, _⟩ := binomialTail (m - 1) (by linarith)
  apply (p143_l06 _ 0).mpr
  simp only [he]
  rw [tendsto_zero_iff_abs_tendsto_zero, ← tendsto_add_atTop_iff_nat N]
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, Nat.add_comm N n]

abbrev BinomialSeriesAtNegativeOne := exercise_3_6_26_d

end Bruckner.ElementaryRealAnalysis.Chapter03
