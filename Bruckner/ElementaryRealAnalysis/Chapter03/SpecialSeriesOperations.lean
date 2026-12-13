import Bruckner.ElementaryRealAnalysis.Chapter03.SpecialSeries
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Real.Sqrt

/-! §3.4, Exercises 1 and 3–10. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset
open scoped Topology

private theorem successiveDifferences (s : ℕ → ℝ) :
    ∃ a : ℕ → ℝ, a 0 = s 0 ∧ (∀ k, a (k + 1) = s (k + 1) - s k) ∧
      ∀ n, ∑ k ∈ range (n + 1), a k = s n := by
  let a : ℕ → ℝ := fun n => match n with
    | 0 => s 0
    | k + 1 => s (k + 1) - s k
  refine ⟨a, rfl, fun _ => rfl, fun n => ?_⟩
  induction n with
  | zero => simp [a]
  | succ n ih =>
    rw [sum_range_succ, ih, show a (n + 1) = s (n + 1) - s n by rfl]
    ring

theorem exercise_3_4_1 (s : ℕ → ℝ) (x : ℝ) :
    Tendsto s atTop (𝓝 x) ↔
      OrderedSum (fun k => match k with
        | 0 => s 0
        | j + 1 => s (j + 1) - s j) x := by
  obtain ⟨a, h₀, h₁, hs⟩ := successiveDifferences s
  have ha : (fun k : ℕ => match k with
      | 0 => s 0
      | j + 1 => s (j + 1) - s j) = a := by
    funext k
    cases k with
    | zero => exact h₀.symm
    | succ j => exact (h₁ j).symm
  rw [ha, p143_l06]
  simp only [hs]

abbrev SequenceLimitAsTelescopingSeries := exercise_3_4_1

private theorem zeroOrdered : OrderedSum (fun _ => 0) 0 := by
  simpa only [OrderedSum, definition_3_6, sum_const_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

private theorem nonzeroConstantDiverges {c : ℝ} (hc : c ≠ 0) :
    ¬ ∃ x, OrderedSum (fun _ => c) x := by
  rintro ⟨x, hx⟩
  exact hc (tendsto_nhds_unique tendsto_const_nhds (p149_l27 hx))

theorem exercise_3_4_3 {a b : ℕ → ℝ} {s : ℝ} (h : OrderedSum (fun k => a k + b k) s) :
    ((∃ x, OrderedSum a x) ↔ ∃ y, OrderedSum b y) ∧
    (∃ f g : ℕ → ℝ, OrderedSum (fun k => f k + g k) 0 ∧
      (¬ ∃ x, OrderedSum f x) ∧ ¬ ∃ y, OrderedSum g y) ∧
    (∃ f g : ℕ → ℝ, OrderedSum (fun k => f k + g k) 0 ∧ OrderedSum f 0 ∧ OrderedSum g 0) := by
  refine ⟨⟨?_, ?_⟩, ⟨fun _ => 1, fun _ => -1, ?_, nonzeroConstantDiverges one_ne_zero,
    nonzeroConstantDiverges (by norm_num)⟩, ⟨fun _ => 0, fun _ => 0, ?_, zeroOrdered, zeroOrdered⟩⟩
  · rintro ⟨x, hx⟩
    refine ⟨s - x, ?_⟩
    unfold OrderedSum definition_3_6 at *
    simpa only [sum_add_distrib, add_sub_cancel_left] using h.sub hx
  · rintro ⟨y, hy⟩
    refine ⟨s - y, ?_⟩
    unfold OrderedSum definition_3_6 at *
    simpa only [sum_add_distrib, add_sub_cancel_right] using h.sub hy
  · simpa using zeroOrdered
  · simpa using zeroOrdered

abbrev ConvergentSumForcesMatchingBehavior := @exercise_3_4_3

theorem exercise_3_4_4 {a b : ℕ → ℝ} (h : ¬ ∃ z, OrderedSum (fun k => a k + b k) z) :
    ((¬ ∃ x, OrderedSum a x) ∨ (¬ ∃ y, OrderedSum b y)) ∧
    (¬ ∃ x, OrderedSum (fun _ => (1 : ℝ)) x) ∧ OrderedSum (fun _ => 0) 0 ∧
    (¬ ∃ x, OrderedSum (fun _ => (1 : ℝ) + 0) x) ∧
    (¬ ∃ x, OrderedSum (fun _ => (1 : ℝ) + 1) x) := by
  refine ⟨?_, nonzeroConstantDiverges one_ne_zero, zeroOrdered,
    nonzeroConstantDiverges (by norm_num), nonzeroConstantDiverges (by norm_num)⟩
  by_cases ha : ∃ x, OrderedSum a x
  · right
    obtain ⟨x, hx⟩ := ha
    rintro ⟨y, hy⟩
    exact h ⟨_, theorem_3_8 hx hy⟩
  · exact Or.inl ha

abbrev DivergentSumNeedsAtLeastOneDivergentComponent := @exercise_3_4_4

private theorem pairPrefix (a : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range n, (a (2 * k + 1) + a (2 * k)) = ∑ k ∈ range (2 * n), a k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      sum_range_succ _ (2 * n + 1), sum_range_succ _ (2 * n)]
    ring

theorem exercise_3_4_5 :
    (∀ (a : ℕ → ℝ) (x : ℝ), OrderedSum (fun k => a (2 * k + 1) + a (2 * k)) x ↔
      Tendsto (fun n => ∑ k ∈ range (2 * n), a k) atTop (𝓝 x)) ∧
    ∃ a : ℕ → ℝ, OrderedSum (fun k => a (2 * k + 1) + a (2 * k)) 0 ∧
      ¬ ∃ x, OrderedSum a x := by
  refine ⟨fun a x => ?_, ⟨fun k => (-1 : ℝ) ^ k, ?_, p147_l35.2⟩⟩
  · simp only [OrderedSum, definition_3_6, pairPrefix]
  · simpa [pow_succ] using zeroOrdered

abbrev PairConvergenceOnlyControlsEvenPrefixes := exercise_3_4_5

theorem exercise_3_4_6 {a : ℕ → ℝ} {x : ℝ} (h : OrderedSum a x) :
    OrderedSum (fun k => a (2 * k + 1) + a (2 * k)) x := by
  rw [exercise_3_4_5.1]
  unfold OrderedSum definition_3_6 at h
  exact h.comp (show Tendsto (fun n : ℕ => 2 * n) atTop atTop from
    tendsto_atTop_mono (fun n => show n ≤ 2 * n by omega) tendsto_id)

abbrev PairingPreservesConvergentSeries := @exercise_3_4_6

theorem exercise_3_4_7 :
    (∃ (a b : ℕ → ℝ) (x y : ℝ), OrderedSum a x ∧ OrderedSum b y ∧
      ¬ ∃ z, OrderedSum (fun k => a k * b k) z) ∧
    (∃ a b : ℕ → ℝ, OrderedSum a 0 ∧ OrderedSum b 0 ∧ OrderedSum (fun k => a k * b k) 0) := by
  let f (k : ℕ) := Real.sqrt (HarmonicTerm k)
  have hm : Antitone f := by
    intro i j hij
    apply Real.sqrt_le_sqrt
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hij 1
  have hz : Tendsto f atTop (𝓝 0) := by simpa [f] using p149_l25.1.sqrt
  obtain ⟨x, hx⟩ := hm.tendsto_alternating_series_of_tendsto_zero hz
  let a (k : ℕ) := (-1 : ℝ) ^ k * f k
  refine ⟨⟨a, a, x, x, hx, hx, ?_⟩, ⟨fun _ => 0, fun _ => 0, zeroOrdered, zeroOrdered, ?_⟩⟩
  · have he : (fun k => a k * a k) = HarmonicTerm := by
      funext k
      have hk : 0 ≤ HarmonicTerm k := by unfold HarmonicTerm p147_l14; positivity
      simp only [a, f, ← sq, mul_pow, ← pow_mul, Nat.mul_comm k 2, Real.sq_sqrt hk]
      simp
    rw [he]
    exact p149_l25.2
  · simpa using zeroOrdered

abbrev TermwiseProductHasNoGeneralConvergenceLaw := exercise_3_4_7

theorem exercise_3_4_8 (a : ℕ → ℝ) (x : ℝ) :
    (OrderedSum (fun n => a (((0 + (n : ℤ)) + 1 - 1).toNat)) x ↔ OrderedSum a x) ∧
    (OrderedSum (fun n => a (((-5 + (n : ℤ)) + 6 - 1).toNat)) x ↔ OrderedSum a x) ∧
    (OrderedSum (fun n => a (((5 + (n : ℤ)) - 4 - 1).toNat)) x ↔ OrderedSum a x) := by
  have h (c d : ℤ) (hc : c + d = 1) :
      (fun n : ℕ => a ((c + (n : ℤ) + d - 1).toNat)) = a := by
    funext n
    congr 1
    omega
  have h₅ : (fun n : ℕ => a ((5 + (n : ℤ) - 4 - 1).toNat)) = a := by
    simpa only [sub_eq_add_neg] using h 5 (-4) (by decide)
  rw [h 0 1 (by decide), h (-5) 6 (by decide), h₅]
  simp

abbrev ThreeLowerIndexConventions := exercise_3_4_8

theorem exercise_3_4_9 {s : ℕ → ℝ} (hp : ∀ n, 0 < s n) (hm : StrictMono s) :
    ∃ a : ℕ → ℝ, (∀ k, 0 < a k) ∧ ∀ n, ∑ k ∈ range (n + 1), a k = s n := by
  obtain ⟨a, h₀, h₁, hs⟩ := successiveDifferences s
  refine ⟨a, ?_, hs⟩
  rintro (_ | k)
  · rw [h₀]; exact hp 0
  · rw [h₁]; exact sub_pos.mpr (hm (Nat.lt_succ_self k))

abbrev RealizeIncreasingPositivePartialSums := @exercise_3_4_9

theorem note_3_4_10 {a : ℕ → ℝ} {x : ℝ} (ha : ∀ k, 0 ≤ a k) (hx : OrderedSum a x)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : ∃ y, OrderedSum (a ∘ φ) y ∧ y ≤ x := by
  have h := (hasSum_iff_tendsto_nat_of_nonneg ha x).mpr hx
  have hs := h.summable.comp_injective hφ.injective
  refine ⟨_, hs.hasSum.tendsto_sum_nat, ?_⟩
  rw [← h.tsum_eq]
  exact tsum_comp_le_tsum_of_inj h.summable ha hφ.injective

abbrev NonnegativeSubseriesBound := @note_3_4_10

theorem exercise_3_4_10 :
    (∃ (a : ℕ → ℝ) (φ : ℕ → ℕ) (x : ℝ), StrictMono φ ∧ OrderedSum a x ∧
      Tendsto (fun n => ∑ k ∈ range n, a (φ k)) atTop atTop) ∧
    (∃ (a : ℕ → ℝ) (φ : ℕ → ℕ), (∀ k, 0 ≤ a k) ∧ StrictMono φ ∧
      (¬ ∃ x, OrderedSum a x) ∧ OrderedSum (a ∘ φ) 2) := by
  obtain ⟨x, _, hx, _⟩ := p148_l04
  refine ⟨⟨AlternatingHarmonicTerm, fun k => 2 * k, x, fun i j hij => show 2 * i < 2 * j by omega,
    hx, ?_⟩, ⟨HarmonicTerm, fun k => 2 ^ k - 1, ?_, ?_, p149_l25.2, ?_⟩⟩
  · refine tendsto_atTop_mono (fun n => ?_)
      (p147_l17.2.2.atTop_div_const (show (0 : ℝ) < 2 by norm_num))
    rw [Finset.sum_div]
    refine sum_le_sum fun k _ => ?_
    simp only [AlternatingHarmonicTerm, p147_l32, HarmonicTerm, p147_l14,
      show (-1 : ℝ) ^ (2 * k) = 1 by simp, one_mul, div_div,
      Nat.cast_mul, Nat.cast_ofNat]
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  · intro k
    unfold HarmonicTerm p147_l14
    positivity
  · intro i j hij
    have h := pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ)) hij
    have hi : 0 < (2 : ℕ) ^ i := by positivity
    change (2 : ℕ) ^ i - 1 < 2 ^ j - 1
    omega
  · have he : (HarmonicTerm ∘ fun k : ℕ => 2 ^ k - 1) = fun k => ((1 : ℝ) / 2) ^ k := by
      funext k
      have hk : 1 ≤ (2 : ℕ) ^ k := one_le_pow₀ (by decide)
      simp [Function.comp_def, HarmonicTerm, p147_l14, Nat.cast_sub hk, div_pow]
    rw [he]
    exact hasSum_geometric_two.tendsto_sum_nat

abbrev SubseriesConvergenceIsIndependentInGeneral := exercise_3_4_10

end Bruckner.ElementaryRealAnalysis.Chapter03
