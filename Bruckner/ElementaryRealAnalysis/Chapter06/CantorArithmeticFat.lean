import Bruckner.ElementaryRealAnalysis.Chapter06.CantorArithmeticIntervals
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Lipschitz

/-! ## §6.5.2 · The half-measure variant (PDF 390, printed 368)

Remove a small dense open set, cut the remainder at cumulative length 1/2,
and discard its countable scattered part. Adjoining the ordinary null
Cantor set retains both outer endpoints without introducing isolated points.
Finally enumerate the actual disjoint complementary intervals.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set Real Chapter04 MeasureTheory CantorArithmeticProof
open scoped ENNReal

private lemma ordinary_volume : volume.real cantorSet = 0 := by
  refine le_antisymm (le_of_not_gt fun hpos => ?_) measureReal_nonneg
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (show (2 / 3 : ℝ) < 1 by norm_num)
  obtain ⟨_, _, hcover, hlt, _⟩ := exercise_4_4_9_a n
  have hfin : volume (preCantorSet n) ≠ ∞ :=
    measure_ne_top_of_subset preCantorSet_subset_unitInterval (by simp)
  have hle := measureReal_mono (show cantorSet ⊆ preCantorSet n from iInter_subset _ n) hfin
  rw [hcover] at hle
  have hsum := hle.trans (measureReal_iUnion_fintype_le (μ := volume)
    (fun w => Icc (CantorBlockEndpoint n w 0) (CantorBlockEndpoint n w 1)))
  have hlen (w : Fin n → Bool) := volume_real_Icc_of_le (hlt w).le
  simp_rw [hlen, exercise_4_4_9_b n] at hsum
  exact hn.not_ge hsum

private lemma union_null_left {A B : Set ℝ} (hf : volume A ≠ ∞) (hz : volume.real A = 0) :
    volume.real (A ∪ B) = volume.real B := by
  refine le_antisymm ?_ (measureReal_le_measureReal_union_right hf)
  simpa only [hz, zero_add] using measureReal_union_le (μ := volume) A B

private lemma cut_at_half {F : Set ℝ} (hs : F ⊆ Icc 0 1) (hv : 1 / 2 ≤ volume.real F) :
    ∃ t ∈ Icc (0 : ℝ) 1, volume.real (F ∩ Iic t) = 1 / 2 := by
  let f (x : ℝ) := volume.real (F ∩ Iic x)
  have hle (x y : ℝ) : f y - f x ≤ max (y - x) 0 := by
    have hf : volume (F ∩ Iic x) ≠ ∞ :=
      measure_ne_top_of_subset (inter_subset_left.trans hs) (by simp)
    have hsub : (F ∩ Iic y) \ (F ∩ Iic x) ⊆ Ioc x y := by
      rintro z ⟨⟨hz, hy⟩, hn⟩
      exact ⟨lt_of_not_ge fun h => hn ⟨hz, h⟩, hy⟩
    rw [← volume_real_Ioc]
    exact (le_measureReal_sdiff hf).trans (measureReal_mono hsub (by simp))
  have hlip : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
    constructor
    · have hyx : y - x ≤ |x - y| := by rw [← neg_sub]; exact neg_le_abs _
      have h := (hle x y).trans (max_le hyx (abs_nonneg (x - y)))
      linarith
    · exact (hle y x).trans (max_le (le_abs_self _) (abs_nonneg _))
  have h₀ : f 0 ≤ 1 / 2 := by
    have hsub : F ∩ Iic 0 ⊆ Icc (0 : ℝ) 0 := fun _ h => ⟨(hs h.1).1, h.2⟩
    exact (measureReal_mono (μ := volume) hsub (by simp)).trans (by norm_num [measureReal_def])
  have h₁ : 1 / 2 ≤ f 1 := by
    have hi : F ⊆ Iic 1 := fun _ h => (hs h).2
    simpa only [f, inter_eq_self_of_subset_left hi] using hv
  exact intermediate_value_Icc zero_le_one hlip.continuous.continuousOn ⟨h₀, h₁⟩

private lemma half_kernel :
    ∃ D : Set ℝ, D ⊆ Icc 0 1 ∧ Perfect D ∧ IsNowhereDense D ∧ volume.real D = 1 / 2 := by
  let Q := range ((↑) : ℚ → ℝ)
  have hq : volume Q < ENNReal.ofReal (1 / 2) := by
    rw [(show Q.Countable from countable_range _).measure_zero volume]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  obtain ⟨U, hQU, hU, hu⟩ := Q.exists_isOpen_lt_of_lt _ hq
  have hfin : volume U ≠ ∞ := (hu.trans_le le_top).ne
  have hsmall : volume.real U < 1 / 2 := by
    have h := (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hu
    rwa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
  let F := Icc (0 : ℝ) 1 \ U
  have hF : IsClosed F := isClosed_Icc.sdiff hU
  have hdense : Dense Q := Rat.denseRange_cast
  have hn : IsNowhereDense F := by
    apply hF.isNowhereDense_iff.mpr
    apply interior_eq_empty_iff_dense_compl.mpr
    exact hdense.mono (fun _ hq' h => h.2 (hQU hq'))
  have hv : 1 / 2 ≤ volume.real F := by
    refine le_trans ?_ (le_measureReal_sdiff hfin)
    rw [volume_real_Icc_of_le zero_le_one]
    linarith
  obtain ⟨t, _, ht⟩ := cut_at_half (show F ⊆ Icc 0 1 from sdiff_subset) hv
  obtain ⟨C, D, hc, hp, he⟩ := exists_countable_union_perfect_of_isClosed
    (hF.inter (isClosed_Iic (a := t)))
  have hs : D ⊆ F := fun x hx => (show x ∈ F ∩ Iic t from he.symm ▸ Or.inr hx).1
  refine ⟨D, hs.trans sdiff_subset, hp, hn.mono hs, ?_⟩
  have hz := hc.measure_zero volume
  rw [he, union_null_left (A := C) (by rw [hz]; simp) (by simp [Measure.real, hz])] at ht
  exact ht

private lemma half_survivor :
    ∃ K : Set ℝ, cantorSet ⊆ K ∧ K ⊆ Icc 0 1 ∧ Perfect K ∧
      IsNowhereDense K ∧ volume.real K = 1 / 2 := by
  obtain ⟨D, hs, hp, hn, hv⟩ := half_kernel
  have hc := p385_l15.2.1.2
  have hclosed := hc.closed.union hp.closed
  refine ⟨cantorSet ∪ D, subset_union_left, union_subset cantorSet_subset_unitInterval hs,
    ⟨hclosed, ?_⟩, hclosed.isNowhereDense_iff.mpr ?_, ?_⟩
  · rintro x (hx | hx)
    · exact (hc.acc _ hx).mono (Filter.principal_mono.mpr subset_union_left)
    · exact (hp.acc _ hx).mono (Filter.principal_mono.mpr subset_union_right)
  · rw [interior_union_isClosed_of_interior_empty hc.closed
      (hp.closed.isNowhereDense_iff.mp hn)]
    exact hc.closed.isNowhereDense_iff.mp p385_l15.2.2.1
  · rw [union_null_left (measure_ne_top_of_subset cantorSet_subset_unitInterval (by simp))
      ordinary_volume]
    exact hv

private lemma gap_lengths {G : Set ℝ} (hs : G ⊆ Icc 0 1) (a b : ℕ → ℝ)
    (hab : ∀ n, a n < b n)
    (hd : ∀ i j, i ≠ j → Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)))
    (he : G = ⋃ n, Ioo (a n) (b n)) :
    HasSum (fun n => b n - a n) (volume.real G) := by
  have hv : volume G = ∑' n, volume (Ioo (a n) (b n)) := by
    rw [he]
    exact measure_iUnion (f := fun n => Ioo (a n) (b n))
      (fun {i j} hij => hd i j hij) (fun _ => measurableSet_Ioo)
  have hf : (∑' n, volume (Ioo (a n) (b n))) ≠ ∞ := by
    rw [← hv]
    exact measure_ne_top_of_subset hs (by simp)
  have h := ENNReal.hasSum_toReal hf
  rw [← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hf), ← hv] at h
  change HasSum (fun n => volume.real (Ioo (a n) (b n))) (volume.real G) at h
  have hlen (n : ℕ) := volume_real_Ioo_of_le (hab n).le
  simpa only [hlen] using h

theorem p390_l26 (a b : ℕ → ℝ) (hab : ∀ n, a n < b n)
    (hd : ∀ i j, i ≠ j → Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)))
    (hs : (⋃ n, Ioo (a n) (b n)) ⊆ Icc 0 1)
    (hlen : HasSum (fun n => b n - a n) (1 / 2)) :
    let G := ⋃ n, Ioo (a n) (b n)
    volume.real G = 1 / 2 ∧ volume.real (Icc (0 : ℝ) 1) = 1 ∧
      volume.real (Icc (0 : ℝ) 1 \ G) = 1 / 2 := by
  have hv := (gap_lengths hs a b hab hd rfl).unique hlen
  have ho : IsOpen (⋃ n, Ioo (a n) (b n)) := isOpen_iUnion fun _ => isOpen_Ioo
  refine ⟨hv, by norm_num, ?_⟩
  rw [measureReal_sdiff (μ := volume) hs ho.measurableSet (by simp), hv]
  norm_num

abbrev HalfLengthDeletionsLeaveHalfTheMeasure := p390_l26

theorem p390_l09 :
    ∃ a b : ℕ → ℝ, (∀ n, a n < b n) ∧
      (∀ i j, i ≠ j → Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))) ∧
      HasSum (fun n => b n - a n) (1 / 2) ∧
      let G := ⋃ n, Ioo (a n) (b n)
      let K := Icc (0 : ℝ) 1 \ G
      G ⊆ Ioo 0 1 ∧ NonemptyPerfect K ∧ IsNowhereDense K ∧
      volume.real G = 1 / 2 ∧ volume.real (Icc (0 : ℝ) 1) = 1 ∧ volume.real K = 1 / 2 := by
  obtain ⟨K, hCK, hs, hp, hn, hv⟩ := half_survivor
  let G := Ioo (0 : ℝ) 1 \ K
  have ho : IsOpen G := isOpen_Ioo.sdiff hp.closed
  have hg : G ⊆ Ioo 0 1 := sdiff_subset
  have he : G = Icc (0 : ℝ) 1 \ K := by
    refine Subset.antisymm (fun _ h => ⟨Ioo_subset_Icc_self h.1, h.2⟩) ?_
    rintro x ⟨⟨hl, hr⟩, hx⟩
    have h₀ := hCK zero_mem_cantorSet
    have h₁ : (1 : ℝ) ∈ K := by
      apply hCK
      rw [← ofDigits_const_last_eq_one 2]
      exact ofDigits_zero_two_sequence_mem_cantorSet (fun _ => by decide)
    exact ⟨⟨hl.lt_of_ne (fun e => hx (e ▸ h₀)), hr.lt_of_ne (fun e => hx (e.symm ▸ h₁))⟩, hx⟩
  have hk : Icc (0 : ℝ) 1 \ G = K := by
    rw [he]
    exact Set.Subset.antisymm (fun x h => by
      by_contra hx
      exact h.2 ⟨h.1, hx⟩) (fun _ hx => ⟨hs hx, fun h => h.2 hx⟩)
  have hu : ¬ (closure G \ G).Countable := by
    have hcl : closure G = Icc 0 1 := gapClosure hp.closed hn
    rw [hcl, hk]
    exact fun h => p389_l38 (h.mono hCK)
  have hvol : volume.real G = 1 / 2 := by
    rw [he, measureReal_sdiff (μ := volume) hs hp.closed.measurableSet (by simp), hv]
    norm_num
  have hsub := hg.trans Ioo_subset_Icc_self
  obtain ⟨a, b, hab, hd, hG, _⟩ := gapListing ho hsub hu
  have hsum := gap_lengths hsub a b hab hd hG
  rw [hvol] at hsum
  have hmeas := p390_l26 a b hab hd (hG ▸ hsub) hsum
  refine ⟨a, b, hab, hd, hsum, ?_, ?_, ?_, hmeas⟩
  · rw [← hG]
    exact hg
  · rw [← hG, hk]
    exact ⟨⟨0, hCK zero_mem_cantorSet⟩, hp⟩
  rw [← hG, hk]
  exact hn

abbrev HalfMeasurePerfectNowhereDenseRemainder := p390_l09

end Bruckner.ElementaryRealAnalysis.Chapter06
