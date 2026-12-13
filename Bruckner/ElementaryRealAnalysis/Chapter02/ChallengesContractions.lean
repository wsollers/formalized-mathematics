import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Fibonacci
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! §2.14.13–14 (PDF 119) and Note 30 (PDF 123–124).
The first difference has index zero; odd-numbered ratios have even indices. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

open Filter Finset
open scoped Topology

def p119_l06 (s : ℕ → ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ n, |s (n + 2) - s (n + 1)| ≤ r * |s (n + 1) - s n|

abbrev ContractiveSequence := p119_l06

theorem note_2_14_13_a (s : ℕ → ℝ) (h₀ : s 0 = 1)
    (h : ∀ n, s (n + 1) = (4 + s n)⁻¹) (n : ℕ) :
    |s (n + 2) - s (n + 1)| ≤ 1 / 17 * |s (n + 1) - s n| := by
  have hb (k : ℕ) : 1 / 5 ≤ s k ∧ s k ≤ 1 := by
    induction k with
    | zero => norm_num [h₀]
    | succ k ih =>
      rw [h, ← one_div]
      constructor
      · exact one_div_le_one_div_of_le (by linarith [ih.1]) (by linarith [ih.2])
      · rw [div_le_iff₀ (by linarith [ih.1] : 0 < 4 + s k)]
        linarith [ih.1]
  have hp : 0 < 4 + s n := by linarith [(hb n).1]
  have hq : 0 < 4 + s (n + 1) := by linarith [(hb (n + 1)).1]
  have hd : 17 ≤ (4 + s (n + 1)) * (4 + s n) := by
    nlinarith [(hb n).1, (hb (n + 1)).1,
      mul_nonneg (sub_nonneg.mpr (hb n).1) (sub_nonneg.mpr (hb (n + 1)).1)]
  have he : s (n + 2) - s (n + 1) =
      (s n - s (n + 1)) / ((4 + s (n + 1)) * (4 + s n)) := by
    calc
      _ = (4 + s (n + 1))⁻¹ - (4 + s n)⁻¹ := congrArg₂ (· - ·) (h (n + 1)) (h n)
      _ = _ := by field_simp; ring
  rw [he, abs_div, abs_of_pos (mul_pos hq hp), abs_sub_comm (s n), div_eq_inv_mul, one_div]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (by norm_num) hd) (abs_nonneg _)

abbrev ReciprocalIterationSharpEnoughBound := note_2_14_13_a

theorem exercise_2_14_13_a (s : ℕ → ℝ) (h₀ : s 0 = 1)
    (h : ∀ n, s (n + 1) = (4 + s n)⁻¹) : p119_l06 s := by
  exact ⟨1 / 17, by norm_num, by norm_num, note_2_14_13_a s h₀ h⟩

abbrev ReciprocalIterationIsContractive := exercise_2_14_13_a

theorem note_2_14_13_sum (r : ℝ) (hr : 0 < r) (hr' : r < 1) (n : ℕ) :
    (∑ i ∈ range (n + 1), r ^ i) < (1 - r)⁻¹ := by
  rw [geom_sum_eq hr'.ne, ← neg_div_neg_eq, neg_sub, neg_sub, ← one_div,
    div_lt_div_iff_of_pos_right (sub_pos.mpr hr')]
  exact sub_lt_self _ (pow_pos hr _)

abbrev FiniteGeometricSumStrictBound := note_2_14_13_sum

theorem note_2_14_13_polygon (s : ℕ → ℝ) (m n : ℕ) (h : n < m) :
    |s m - s n| ≤ ∑ i ∈ Ico n m, |s (i + 1) - s i| := by
  simpa only [Real.dist_eq, abs_sub_comm] using dist_le_Ico_sum_dist s h.le

abbrev DifferenceBoundBySuccessiveDistances := note_2_14_13_polygon

theorem note_2_14_13_decay (s : ℕ → ℝ) (r : ℝ) (hr : 0 < r)
    (h : ∀ n, |s (n + 2) - s (n + 1)| ≤ r * |s (n + 1) - s n|) (n : ℕ) :
    |s (n + 1) - s n| ≤ |s 1 - s 0| * r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ r * |s (n + 1) - s n| := h n
      _ ≤ r * (|s 1 - s 0| * r ^ n) := mul_le_mul_of_nonneg_left ih hr.le
      _ = _ := by rw [pow_succ]; ring

abbrev ContractiveDifferencesDecayGeometrically := note_2_14_13_decay

theorem note_2_14_13_chain (s : ℕ → ℝ) (r : ℝ) (hr : 0 < r)
    (h : ∀ n, |s (n + 2) - s (n + 1)| ≤ r * |s (n + 1) - s n|) :
    |s 3 - s 2| ≤ r * |s 2 - s 1| ∧ r * |s 2 - s 1| ≤ r ^ 2 * |s 1 - s 0| := by
  refine ⟨h 1, ?_⟩
  rw [sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h 0) hr.le

abbrev FourthTermContractionEstimate := note_2_14_13_chain

theorem exercise_2_14_13_b (s : ℕ → ℝ) (hs : p119_l06 s) : CauchySeq s := by
  obtain ⟨r, hr, hr', h⟩ := hs
  apply cauchySeq_of_le_geometric r |s 1 - s 0| hr'
  intro n
  rw [Real.dist_eq, abs_sub_comm]
  exact note_2_14_13_decay s r hr h n

abbrev ContractiveSequencesAreCauchy := exercise_2_14_13_b

theorem exercise_2_14_13_c :
    ∃ s : ℕ → ℝ, (∀ n, |s (n + 2) - s (n + 1)| < |s (n + 1) - s n|) ∧
      ¬ p119_l06 s ∧ ¬ ∃ L, Tendsto s atTop (𝓝 L) := by
  let s : ℕ → ℝ := fun n => ∑ i ∈ range n, (1 / ((i : ℝ) + 1))
  have hdiv : ¬ ∃ L, Tendsto s atTop (𝓝 L) := by
    rintro ⟨L, h⟩
    exact not_tendsto_atTop_of_tendsto_nhds h Real.tendsto_sum_range_one_div_nat_succ_atTop
  refine ⟨s, ?_, fun h => hdiv (cauchySeq_tendsto_of_complete (exercise_2_14_13_b s h)), hdiv⟩
  have he (n : ℕ) : |s (n + 1) - s n| = 1 / ((n : ℝ) + 1) := by
    unfold s
    rw [sum_range_succ, add_sub_cancel_left, abs_of_pos (by positivity)]
  intro n
  rw [he (n + 1), he n, Nat.cast_add, Nat.cast_one]
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

abbrev ShrinkingStepsDoNotEnsureConvergence := exercise_2_14_13_c

theorem exercise_2_14_13_d :
    ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 0) ∧ ¬ p119_l06 s := by
  refine ⟨fun n => if n = 2 then 1 else 0, ?_, ?_⟩
  · exact tendsto_const_nhds.congr' ((eventually_gt_atTop 2).mono fun n hn => (if_neg hn.ne').symm)
  · rintro ⟨r, -, -, h⟩
    have he := h 0
    norm_num at he

abbrev ConvergenceDoesNotEnsureContraction := exercise_2_14_13_d

abbrev p119_l16 (n : ℕ) := Nat.fib (n + 1)
abbrev FibonacciFromOne := p119_l16

noncomputable abbrev p119_l20 (n : ℕ) : ℝ := (p119_l16 (n + 1) : ℝ) / p119_l16 n
noncomputable abbrev ConsecutiveFibonacciRatio := p119_l20

private theorem ratio214_step (n : ℕ) : p119_l20 (n + 1) = 1 + (p119_l20 n)⁻¹ := by
  have hn : (Nat.fib (n + 2) : ℝ) ≠ 0 := by simp
  change (Nat.fib ((n + 1) + 2) : ℝ) / Nat.fib (n + 2) =
    1 + ((Nat.fib (n + 2) : ℝ) / Nat.fib (n + 1))⁻¹
  rw [Nat.fib_add_two (n := n + 1), Nat.cast_add, add_div, inv_div, div_self hn, add_comm]

private theorem ratio214_flip (i j : ℕ) (h : p119_l20 i < p119_l20 j) :
    p119_l20 (j + 1) < p119_l20 (i + 1) := by
  have hp (n : ℕ) : 0 < p119_l20 n := by
    unfold p119_l20 p119_l16
    exact div_pos (by simp) (by simp)
  rw [ratio214_step j, ratio214_step i]
  exact add_lt_add_right ((inv_lt_inv₀ (hp j) (hp i)).mpr h) 1

theorem exercise_2_14_14_a :
    StrictMono (fun n => p119_l20 (2 * n)) ∧ StrictAnti (fun n => p119_l20 (2 * n + 1)) ∧
      ∀ i j, p119_l20 (2 * i) < p119_l20 (2 * j + 1) := by
  have h0 : p119_l20 0 = 1 := by simp [p119_l20, p119_l16]
  have hm : StrictMono (fun n => p119_l20 (2 * n)) := by
    apply strictMono_nat_of_lt_succ
    intro n
    induction n with
    | zero =>
      change p119_l20 0 < p119_l20 ((0 + 1) + 1)
      rw [ratio214_step (0 + 1), ratio214_step 0, h0]
      norm_num
    | succ n ih =>
      have he := ratio214_flip _ _ (ratio214_flip _ _ ih)
      simpa only [Nat.mul_succ, Nat.add_assoc] using he
  have ha : StrictAnti (fun n => p119_l20 (2 * n + 1)) := fun _ _ h => ratio214_flip _ _ (hm h)
  have hb (n : ℕ) : p119_l20 (2 * n) < p119_l20 (2 * n + 1) := by
    induction n with
    | zero =>
      change p119_l20 0 < p119_l20 (0 + 1)
      rw [ratio214_step 0, h0]
      norm_num
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
      exact ratio214_flip _ _ (ratio214_flip _ _ ih)
  refine ⟨hm, ha, fun i j => ?_⟩
  rcases le_total i j with h | h
  · exact (hm.monotone h).trans_lt (hb j)
  · exact (hb i).trans_le (ha.antitone h)

abbrev FibonacciRatiosInterlace := exercise_2_14_14_a

theorem exercise_2_14_14_c :
    Tendsto p119_l20 atTop (𝓝 Real.goldenRatio) ∧
      Real.goldenRatio ^ 2 - Real.goldenRatio - 1 = 0 := by
  exact ⟨tendsto_fib_succ_div_fib_atTop.comp (tendsto_add_atTop_nat 1),
    by linarith [Real.goldenRatio_sq]⟩

abbrev FibonacciRatiosApproachGoldenRatio := exercise_2_14_14_c

theorem exercise_2_14_14_b :
    Tendsto (fun n => p119_l20 (2 * n + 1) - p119_l20 (2 * n)) atTop (𝓝 0) := by
  have h₁ : StrictMono (fun n : ℕ => 2 * n + 1) := by intro i j h; dsimp only; omega
  have h₂ : StrictMono (fun n : ℕ => 2 * n) := by intro i j h; dsimp only; omega
  have ht := exercise_2_14_14_c.1
  simpa only [Function.comp_def, sub_self] using
    (ht.comp h₁.tendsto_atTop).sub (ht.comp h₂.tendsto_atTop)

abbrev FibonacciRatioPairDifferencesVanish := exercise_2_14_14_b

end Bruckner.ElementaryRealAnalysis.Chapter02
