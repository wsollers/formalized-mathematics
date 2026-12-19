import Hunter.AnIntroductionToRealAnalysis.Chapter01.Compactness
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter01

open Set Filter Topology

def initialUnion (U : ℕ → Set ℝ) (n : ℕ) := ⋃ i ∈ Finset.range (n + 1), U i

private lemma initial_zero (U : ℕ → Set ℝ) : initialUnion U 0 = U 0 := by
  ext x
  simp only [initialUnion, mem_iUnion₂, Finset.mem_range]
  exact ⟨fun ⟨i, hi, h⟩ => (show i = 0 by omega) ▸ h, fun h => ⟨0, by omega, h⟩⟩

private lemma initial_succ (U : ℕ → Set ℝ) (n : ℕ) :
    initialUnion U (n + 1) = initialUnion U n ∪ U (n + 1) := by
  ext x
  simp only [initialUnion, mem_iUnion₂, Finset.mem_range, mem_union]
  constructor
  · rintro ⟨i, hi, h⟩
    by_cases e : i = n + 1
    · exact Or.inr (e ▸ h)
    · exact Or.inl ⟨i, by omega, h⟩
  · rintro (⟨i, hi, h⟩ | h)
    · exact ⟨i, by omega, h⟩
    · exact ⟨n + 1, by omega, h⟩

private lemma finite_subset_initial (U : ℕ → Set ℝ) (t : Finset ℕ) :
    (⋃ i ∈ t, U i) ⊆ initialUnion U (t.sup id) := by
  intro x hx
  obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨i, Finset.mem_range_succ_iff.mpr (Finset.le_sup (f := id) hi), hi'⟩

private lemma all_initial (U : ℕ → Set ℝ) : (⋃ n, initialUnion U n) = ⋃ n, U n := by
  ext x
  simp only [initialUnion, mem_iUnion, Finset.mem_range]
  exact ⟨fun ⟨_, i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, i, Nat.lt_succ_self i, h⟩⟩

def integerBand (i : ℕ) := Ioo (counting i - 1) (counting i + 1)

private lemma band_initial (n : ℕ) :
    initialUnion integerBand n = Ioo 0 (counting n + 1) := by
  induction n with
  | zero => simp [initial_zero, integerBand, counting]
  | succ n ih =>
    rw [initial_succ, ih, integerBand]
    have e : counting (n + 1) = counting n + 1 := by simp [counting, add_assoc]
    have h := one_le_counting n
    rw [e, add_sub_cancel_right, Ioo_union_Ioo' (lt_add_one (counting n))
      (show 0 < counting n + 1 + 1 by linarith),
      min_eq_left (zero_le_one.trans h), max_eq_right (lt_add_one _).le]

private lemma band_union : (⋃ i, integerBand i) = Ioi 0 := by
  rw [← all_initial]
  ext x
  simp only [mem_iUnion, band_initial, mem_Ioo, mem_Ioi]
  constructor
  · exact fun ⟨_, h, _⟩ => h
  · intro hx
    obtain ⟨i, hi⟩ := (counting_tendsto.eventually (eventually_gt_atTop x)).exists
    exact ⟨i, hx, hi.trans (lt_add_one _)⟩

theorem p013_l18 (i : ℕ) (t : Finset ℕ) :
    counting i ∈ (⋃ j ∈ t, integerBand j) ↔ i ∈ t := by
  constructor
  · intro h
    obtain ⟨j, hj, l, r⟩ := mem_iUnion₂.mp h
    have step {a b : ℕ} (hab : a < b) : counting a + 1 ≤ counting b := by
      have h' : ((a + 1 : ℕ) : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
      simp only [Nat.cast_add, Nat.cast_one] at h'
      unfold counting
      linarith
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact False.elim (l.not_ge (le_sub_iff_add_le.mpr (step hlt)))
    · exact hj
    · exact False.elim (r.not_ge (step hgt))
  · intro h
    exact mem_iUnion₂.mpr ⟨i, h, sub_lt_self _ zero_lt_one, lt_add_one _⟩

abbrev BandCentersDetectOmissions := p013_l18

theorem example_1_43 :
    p012_l34 positiveIntegers integerBand ∧ (⋃ i, integerBand i) = Ioi 0 ∧
    (∀ n, initialUnion integerBand n = Ioo 0 (counting n + 1)) ∧
    (∀ t, ¬ p012_l41 positiveIntegers integerBand t) ∧ ¬ IsCompact positiveIntegers := by
  have ho : p012_l34 positiveIntegers integerBand := by
    refine ⟨fun _ => isOpen_Ioo, ?_⟩
    rw [band_union]
    rintro _ ⟨i, rfl⟩
    exact zero_lt_one.trans_le (one_le_counting i)
  have hf : ∀ t, ¬ p012_l41 positiveIntegers integerBand t := by
    intro t h
    let i := t.sup id + 1
    have hi := (p013_l18 i t).mp (h (mem_range_self i))
    have : i ≤ t.sup id := Finset.le_sup (f := id) hi
    exact Nat.not_succ_le_self _ this
  refine ⟨ho, band_union, band_initial, hf, fun h => ?_⟩
  obtain ⟨t, ht⟩ := (definition_1_42 _).mp h integerBand ho
  exact hf t ht

abbrev IntegerBandCover := example_1_43

theorem p013_l20 {K : Set ℝ} (hk : IsCompact K) :
    p012_l34 K (fun i => Ioo (-counting i) (counting i)) ∧
    (∃ i, K ⊆ Ioo (-counting i) (counting i)) ∧ TwoSidedBounds K := by
  have hb := ((theorem_1_46 K).mp hk).2
  obtain ⟨R, hR⟩ := (p005_l16 K).mp hb
  obtain ⟨i, hi⟩ := (counting_tendsto.eventually (eventually_gt_atTop R)).exists
  have h : K ⊆ Ioo (-counting i) (counting i) :=
    fun x hx => abs_lt.mp ((hR x hx).trans_lt hi)
  exact ⟨⟨fun _ => isOpen_Ioo, fun _ hx => mem_iUnion.mpr ⟨i, h hx⟩⟩, ⟨i, h⟩, hb⟩

abbrev CompactSymmetricBound := @p013_l20

def radius (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)
def window (n : ℕ) := Ioo (radius n) (3 * radius n)

private lemma radius_bounds (n : ℕ) : 0 < radius n ∧ radius n ≤ 1 / 2 := by
  unfold radius
  rw [pow_succ]
  have h : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact ⟨by positivity, by linarith⟩

private lemma radius_tendsto : Tendsto radius atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).comp (tendsto_add_atTop_nat 1)

lemma window_formula (n : ℕ) : window n =
    Ioo (1 / (2 : ℝ) ^ n - 1 / 2 ^ (n + 1)) (1 / (2 : ℝ) ^ n + 1 / 2 ^ (n + 1)) := by
  have e (m : ℕ) : 1 / (2 : ℝ) ^ m = (1 / 2 : ℝ) ^ m := by rw [div_pow, one_pow]
  unfold window radius
  rw [e n, e (n + 1), pow_succ]
  congr 1 <;> ring

private lemma window_initial (n : ℕ) :
    initialUnion window n = Ioo (radius n) (3 / 2) := by
  induction n with
  | zero => rw [initial_zero]; norm_num [window, radius]
  | succ n ih =>
    have e : radius (n + 1) = radius n * (1 / 2) := pow_succ _ _
    obtain ⟨hl, hu⟩ := radius_bounds n
    rw [initial_succ, ih, window,
      Ioo_union_Ioo' (show radius (n + 1) < 3 / 2 by linarith)
        (show radius n < 3 * radius (n + 1) by linarith),
      min_eq_right (show radius (n + 1) ≤ radius n by linarith),
      max_eq_left (show 3 * radius (n + 1) ≤ 3 / 2 by linarith)]

private lemma window_union : (⋃ n, window n) = Ioo 0 (3 / 2) := by
  rw [← all_initial]
  ext x
  simp only [mem_iUnion, window_initial, mem_Ioo]
  constructor
  · rintro ⟨n, l, r⟩
    exact ⟨(radius_bounds n).1.trans l, r⟩
  · rintro ⟨l, r⟩
    obtain ⟨n, hn⟩ := (radius_tendsto.eventually (Iio_mem_nhds l)).exists
    exact ⟨n, hn, r⟩

theorem example_1_44 :
    p012_l34 (Ioo 0 1) window ∧ (⋃ n, window n) = Ioo 0 (3 / 2) ∧
    (∀ n, initialUnion window n = Ioo (radius n) (3 / 2)) ∧
    (∀ t, ¬ p012_l41 (Ioo 0 1) window t) ∧ ¬ IsCompact (Ioo (0 : ℝ) 1) := by
  have ho : p012_l34 (Ioo 0 1) window := by
    refine ⟨fun _ => isOpen_Ioo, ?_⟩
    rw [window_union]
    exact fun _ h => ⟨h.1, h.2.trans (by norm_num)⟩
  have hf : ∀ t, ¬ p012_l41 (Ioo 0 1) window t := by
    intro t h
    have hs := Subset.trans h (finite_subset_initial window t)
    rw [window_initial] at hs
    obtain ⟨l, r⟩ := radius_bounds (t.sup id)
    exact lt_irrefl _ (hs ⟨l, r.trans_lt (by norm_num)⟩).1
  refine ⟨ho, window_union, window_initial, hf, fun h => ?_⟩
  obtain ⟨t, ht⟩ := (definition_1_42 _).mp h window ho
  exact hf t ht

abbrev DyadicOpenCover := example_1_44

theorem p013_l68_counterexample :
    radius 1 < 2 ∧ initialUnion window 1 ∪ Ioo (-2 : ℝ) 2 ≠ Ioo (-2) (3 / 2) := by
  refine ⟨by norm_num [radius], ?_⟩
  intro he
  have hx : (7 / 4 : ℝ) ∈ initialUnion window 1 ∪ Ioo (-2 : ℝ) 2 :=
    Or.inr ⟨by norm_num, by norm_num⟩
  rw [he] at hx
  exact (show ¬ (7 / 4 : ℝ) < 3 / 2 by norm_num) hx.2

abbrev WideIntervalObstruction := p013_l68_counterexample

theorem p013_l68_corrected {d : ℝ} {n : ℕ} (h : radius n < d) :
    initialUnion window n ∪ Ioo (-d) d = Ioo (-d) (max (3 / 2) d) ∧
    (d ≤ 3 / 2 → initialUnion window n ∪ Ioo (-d) d = Ioo (-d) (3 / 2)) := by
  have hr := (radius_bounds n).1
  have he : initialUnion window n ∪ Ioo (-d) d = Ioo (-d) (max (3 / 2) d) := by
    rw [window_initial, Ioo_union_Ioo' (show -d < 3 / 2 by linarith) h,
      min_eq_right (show -d ≤ radius n by linarith)]
  exact ⟨he, fun hd => by rw [he, max_eq_left hd]⟩

abbrev ExactExtendedUnion := @p013_l68_corrected

theorem example_1_45 (d : ℝ) (hd : 0 < d) :
    (0 : ℝ) ∉ (⋃ n, window n) ∧ ¬ p012_l34 (Icc 0 1) window ∧
    IsOpen (Ioo (-d) d) ∧ Icc (0 : ℝ) 1 ⊆ (⋃ n, window n) ∪ Ioo (-d) d ∧
    (∃ n : ℕ, 0 < n ∧ radius n < d) ∧
    (∀ n, radius n < d → Icc (0 : ℝ) 1 ⊆ initialUnion window n ∪ Ioo (-d) d) ∧
    IsCompact (Icc (0 : ℝ) 1) := by
  have hz : (0 : ℝ) ∉ ⋃ n, window n := by rw [window_union]; simp
  have hs (n : ℕ) (hn : radius n < d) : Icc (0 : ℝ) 1 ⊆ initialUnion window n ∪ Ioo (-d) d := by
    rw [(p013_l68_corrected hn).1]
    exact fun _ h => ⟨(neg_lt_zero.mpr hd).trans_le h.1,
      h.2.trans_lt (lt_of_lt_of_le (by norm_num) (le_max_left _ _))⟩
  obtain ⟨n, hn, hnd⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and (radius_tendsto.eventually (Iio_mem_nhds hd))).exists
  refine ⟨hz, fun h => hz (h.2 ⟨le_rfl, zero_le_one⟩), isOpen_Ioo, ?_,
    ⟨n, hn, hnd⟩, hs, isCompact_Icc⟩
  rw [← all_initial]
  exact (hs n hnd).trans (union_subset_union (subset_iUnion _ n) Subset.rfl)

abbrev ExtendedDyadicCover := example_1_45

end Hunter.AnIntroductionToRealAnalysis.Chapter01
