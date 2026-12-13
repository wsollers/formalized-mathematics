import Bruckner.ElementaryRealAnalysis.Chapter02.ConvergenceExercises
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.PSeries
import Mathlib.Data.Finset.Max
import Mathlib.NumberTheory.Harmonic.Defs

/-!
# §2.6 · Bounded sequences and reciprocal power sums (PDF 71–73)

The argument of `harmonic` counts summands. In particular the first
term of the sequence is `harmonic 1`, at index zero.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

open Filter Topology

abbrev p071_l27 (s : ℕ → ℝ) := Bornology.IsBounded (Set.range s)
abbrev BoundedRealSequence := p071_l27

theorem p071_l28 (s : ℕ → ℝ) :
    p071_l27 s ↔ ∃ M : ℝ, ∀ n, |s n| ≤ M := by
  simp only [p071_l27, isBounded_iff_forall_norm_le, Set.forall_mem_range, Real.norm_eq_abs]

abbrev RangeBoundIffAbsoluteBound := p071_l28

theorem p071_l30 (s : ℕ → ℝ) (M : ℝ) :
    (∀ n, |s n| ≤ M) ↔ Set.range s ⊆ Set.Icc (-M) M := by
  simp only [Set.subset_def, Set.forall_mem_range, Set.mem_Icc, abs_le]

abbrev AllTermsInSymmetricInterval := p071_l30

theorem p072_l10 (s : ℕ → ℝ) (L : ℝ) (hs : Tendsto s atTop (𝓝 L)) :
    ∃ N : ℕ, ∀ n ≥ N, |s n| < |L| + 1 := by
  obtain ⟨N, hN⟩ := (definition_2_6 _ _).mp hs 1 zero_lt_one
  refine ⟨N, ?_⟩
  intro n hn
  calc
    |s n| = |s n - L + L| := by rw [sub_add_cancel]
    _ ≤ |s n - L| + |L| := abs_add_le _ _
    _ < |L| + 1 := by linarith [hN n hn]

abbrev LimitGivesExplicitTailBound := p072_l10

theorem p072_l14 (s : ℕ → ℝ) (B : ℝ) (N : ℕ) (h : ∀ n ≥ N, |s n| < B) :
    ∃ M : ℝ, IsGreatest (insert B ((fun k => |s k|) '' Set.Iio N)) M ∧
      ∀ n, |s n| ≤ M := by
  let S := insert B ((Finset.range N).image (fun k => |s k|))
  have hS : S.Nonempty := ⟨B, Finset.mem_insert_self _ _⟩
  have hmem (x : ℝ) : x ∈ S ↔ x ∈ insert B ((fun k => |s k|) '' Set.Iio N) := by
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_range, Set.mem_insert_iff,
      Set.mem_image, Set.mem_Iio]
  refine ⟨S.max' hS, ⟨(hmem _).mp (S.max'_mem hS), fun x hx =>
    Finset.le_max' S x ((hmem x).mpr hx)⟩, ?_⟩
  intro n
  rcases lt_or_ge n N with hn | hn
  · exact Finset.le_max' S _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn)))
  · exact (h n hn).le.trans (Finset.le_max' S _ (Finset.mem_insert_self _ _))

abbrev AdjoinTheFinitePrefixToATailBound := p072_l14

theorem theorem_2_11 (s : ℕ → ℝ) (hs : p064_l26 s) : p071_l27 s := by
  obtain ⟨L, hL⟩ := hs
  exact Metric.isBounded_range_of_tendsto s hL

abbrev ConvergentRealSequenceIsBounded := theorem_2_11

theorem p072_l19 (s : ℕ → ℝ) (hs : ¬ p071_l27 s) : p064_l26_divergent s := by
  exact fun h => hs (theorem_2_11 s h)

abbrev UnboundedSequenceCannotConverge := p072_l19

theorem p072_l23 (m : ℕ) :
    (harmonic m : ℝ) = ∑ k ∈ Finset.range m, 1 / (k + 1 : ℝ) := by
  simp [harmonic, Rat.cast_sum, one_div]

abbrev HarmonicNumberAsRealReciprocalSum := p072_l23

theorem p072_l30 :
    (harmonic 1 : ℝ) = 1 ∧ (harmonic 2 : ℝ) = 1 + 1 / 2 ∧
    1 + 1 / 2 + 2 * (1 / 4) < (harmonic 4 : ℝ) ∧
    1 + 1 / 2 + 2 * (1 / 4) + 4 * (1 / 8) ≤ (harmonic 8 : ℝ) := by
  norm_num [p072_l23, Finset.sum_range_succ]

abbrev FirstHarmonicBlockEstimates := p072_l30

theorem p073_l40 (n : ℕ) : 1 + (n : ℝ) / 2 ≤ (harmonic (2 ^ n) : ℝ) := by
  induction n with
  | zero => norm_num [p072_l23]
  | succ n ih =>
    have block (m : ℕ) (hm : 0 < m) :
        (harmonic m : ℝ) + 1 / 2 ≤ (harmonic (m + m) : ℝ) := by
      have h : 1 / 2 ≤ ∑ k ∈ Finset.range m, 1 / (((m + k : ℕ) : ℝ) + 1) := by
        calc
          (1 : ℝ) / 2 = ∑ _k ∈ Finset.range m, 1 / (2 * (m : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp <;> ring
          _ ≤ _ := by
            apply Finset.sum_le_sum
            intro k hk
            apply one_div_le_one_div_of_le (by positivity)
            have hmk : m + k + 1 ≤ 2 * m := by
              have := Finset.mem_range.mp hk
              omega
            exact_mod_cast hmk
      rw [p072_l23, p072_l23, Finset.sum_range_add]
      exact add_le_add le_rfl h
    rw [pow_succ, mul_two, Nat.cast_succ]
    exact le_trans (by linarith) (block (2 ^ n) (by positivity))

abbrev HarmonicLowerBoundAtPowersOfTwo := p073_l40

theorem example_2_12 :
    ¬ p071_l27 (fun n => (harmonic (n + 1) : ℝ)) ∧
    p064_l26_divergent (fun n => (harmonic (n + 1) : ℝ)) := by
  suffices h : ¬ p071_l27 (fun n => (harmonic (n + 1) : ℝ)) from ⟨h, p072_l19 _ h⟩
  intro h
  obtain ⟨M, hM⟩ := (p071_l28 _).mp h
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * M)
  have hle := hM (2 ^ n - 1)
  rw [Nat.sub_add_cancel (show 1 ≤ 2 ^ n from (by positivity : 0 < (2 : ℕ) ^ n))] at hle
  linarith [p073_l40 n, le_abs_self (harmonic (2 ^ n) : ℝ)]

abbrev HarmonicSumsUnboundedAndDivergent := example_2_12

noncomputable abbrev p073_l44 (p : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), 1 / (k + 1 : ℝ) ^ p

noncomputable abbrev ReciprocalPowerSums := p073_l44

theorem p073_l49 (n : ℕ) : p073_l44 1 n = (harmonic (n + 1) : ℝ) := by
  simp only [p073_l44, Real.rpow_one, p072_l23]

abbrev ExponentOneGivesHarmonicNumbers := p073_l49

private theorem powerSumComparison (p q : ℝ) (hpq : p < q) (n : ℕ) :
    p073_l44 q n ≤ p073_l44 p n ∧ (0 < n → p073_l44 q n < p073_l44 p n) := by
  have h (k : ℕ) (_ : k ∈ Finset.range (n + 1)) :
      1 / (k + 1 : ℝ) ^ q ≤ 1 / (k + 1 : ℝ) ^ p :=
    one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (by simp) hpq.le)
  refine ⟨Finset.sum_le_sum h, fun hn => Finset.sum_lt_sum h ⟨1, ?_, ?_⟩⟩
  · exact Finset.mem_range.mpr (by omega)
  · exact one_div_lt_one_div_of_lt (by positivity)
      (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hpq)

theorem p073_l50 (p : ℝ) (_hpos : 0 < p) (hp : p < 1) (n : ℕ) :
    (harmonic (n + 1) : ℝ) ≤ p073_l44 p n ∧
      (0 < n → (harmonic (n + 1) : ℝ) < p073_l44 p n) := by
  rw [← p073_l49]
  exact powerSumComparison _ _ hp n

abbrev SmallerExponentDominatesHarmonicSums := p073_l50

theorem p073_l51 (p : ℝ) (hp : 1 < p) (n : ℕ) :
    p073_l44 p n ≤ (harmonic (n + 1) : ℝ) ∧
      (0 < n → p073_l44 p n < (harmonic (n + 1) : ℝ)) := by
  rw [← p073_l49]
  exact powerSumComparison _ _ hp n

abbrev LargerExponentBelowHarmonicSums := p073_l51

theorem example_2_13_a (p : ℝ) (hpos : 0 < p) (hp : p ≤ 1) :
    ¬ p071_l27 (p073_l44 p) ∧ p064_l26_divergent (p073_l44 p) := by
  suffices h : ¬ p071_l27 (p073_l44 p) from ⟨h, p072_l19 _ h⟩
  intro h
  obtain ⟨M, hM⟩ := (p071_l28 _).mp h
  apply example_2_12.1
  apply (p071_l28 _).mpr
  refine ⟨M, fun n => ?_⟩
  have hnonneg : 0 ≤ (harmonic (n + 1) : ℝ) := by
    rw [p072_l23]
    exact Finset.sum_nonneg fun _ _ => by positivity
  rw [abs_of_nonneg hnonneg]
  apply le_trans _ ((le_abs_self _).trans (hM n))
  rcases hp.eq_or_lt with rfl | hp'
  · exact (p073_l49 n).symm.le
  · exact (p073_l50 _ hpos hp' n).1

abbrev ReciprocalPowerSumsUnboundedThroughOne := example_2_13_a

theorem example_2_13_b (p : ℝ) (hp : 1 < p) : p071_l27 (p073_l44 p) := by
  have hs : Summable (fun k : ℕ => 1 / (k + 1 : ℝ) ^ p) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ) ^ p) 1).mpr
        (Real.summable_one_div_nat_rpow.mpr hp)
  have h := hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact Metric.isBounded_range_of_tendsto (p073_l44 p) h

abbrev ReciprocalPowerSumsBoundedAboveOne := example_2_13_b

theorem p073_l53 :
    (∃ s : ℕ → ℝ, p071_l27 s ∧ p064_l26 s) ∧
    (∃ t : ℕ → ℝ, p071_l27 t ∧ p064_l26_divergent t) := by
  have h : p064_l26 (fun _ => (0 : ℝ)) := ⟨0, tendsto_const_nhds⟩
  refine ⟨⟨_, theorem_2_11 _ h, h⟩, ⟨_, ?_, exercise_2_4_10⟩⟩
  exact (p071_l28 _).mpr ⟨1, fun n => (abs_neg_one_pow (α := ℝ) (n + 1)).le⟩

abbrev BothBehaviorsAmongBoundedSequences := p073_l53

end Bruckner.ElementaryRealAnalysis.Chapter02
