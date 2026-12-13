import Bruckner.ElementaryRealAnalysis.Chapter06.CantorGeometry
import Bruckner.ElementaryRealAnalysis.Chapter07.CantorDerivative
import Bruckner.ElementaryRealAnalysis.Chapter07.LocalExtremaCountable

/-! §7.5, Exercise 3 and Figure 7.6. Index `n` represents gap number
`n + 1`. The listing is arbitrary; no relation between its order and
the lengths of the deleted intervals is used. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set Filter
open scoped Topology Classical
open Chapter04 (CantorGapOpenSet)

noncomputable section

theorem p447_l24 : Nonempty (CantorGapListing cantorSet) := by
  obtain ⟨hs, ⟨hne, hp⟩, hn, _⟩ := Chapter06.p385_l15
  exact cantorGapListing_exists ⟨hne, (Metric.isBounded_Icc 0 1).subset hs, hp, hn⟩ hs

abbrev CantorComplementAdmitsAGapSequence := p447_l24

variable (D : CantorGapListing cantorSet)

def cantorPeakCenter (n : ℕ) := (D.a n + D.b n) / 2
abbrev CantorPeakCenter := cantorPeakCenter

namespace CantorPeakProof

theorem cover {x : ℝ} : x ∈ CantorGapOpenSet ↔ ∃ n, x ∈ Ioo (D.a n) (D.b n) := by
  change x ∈ Ioo (0 : ℝ) 1 \ cantorSet ↔ _
  rw [D.cover, mem_iUnion]

theorem center (n : ℕ) : CantorPeakCenter D n ∈ Ioo (D.a n) (D.b n) := by
  unfold CantorPeakCenter cantorPeakCenter
  constructor <;> linarith [D.lt n]

theorem bounds (n : ℕ) : Icc (D.a n) (D.b n) ⊆ Icc 0 1 := by
  rw [← closure_Ioo (D.lt n).ne]
  exact closure_minimal (fun _ hx => Ioo_subset_Icc_self ((cover D).mpr ⟨n, hx⟩).1) isClosed_Icc

theorem endpoints (n : ℕ) : D.a n ∉ CantorGapOpenSet ∧ D.b n ∉ CantorGapOpenSet := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := (cover D).mp h
    have hne : m ≠ n := by rintro rfl; exact lt_irrefl _ hm.1
    obtain ⟨y, hy, hy'⟩ := exists_between (lt_min hm.2 (D.lt n))
    exact disjoint_left.mp (D.separate m n hne)
      (show y ∈ Ioo (D.a m) (D.b m) from ⟨hm.1.trans hy, (lt_min_iff.mp hy').1⟩)
      ⟨hy, (lt_min_iff.mp hy').2⟩
  · intro h
    obtain ⟨m, hm⟩ := (cover D).mp h
    have hne : m ≠ n := by rintro rfl; exact lt_irrefl _ hm.2
    obtain ⟨y, hy, hy'⟩ := exists_between (max_lt hm.1 (D.lt n))
    exact disjoint_left.mp (D.separate m n hne)
      (show y ∈ Ioo (D.a m) (D.b m) from ⟨(max_lt_iff.mp hy).1, hy'.trans hm.2⟩)
      ⟨(max_lt_iff.mp hy).2, hy'⟩

def patch (g : ℕ → ℝ → ℝ) (x : ℝ) : ℝ :=
  if h : ∃ n, x ∈ Ioo (D.a n) (D.b n) then g h.choose x else 0

variable {D} {x : ℝ} {n : ℕ}

theorem onGap (g : ℕ → ℝ → ℝ) (hx : x ∈ Ioo (D.a n) (D.b n)) :
    patch D g x = g n x := by
  have h : ∃ i, x ∈ Ioo (D.a i) (D.b i) := ⟨n, hx⟩
  have he : h.choose = n := by
    by_contra hne
    exact disjoint_left.mp (D.separate _ _ hne) h.choose_spec hx
  rw [patch, dif_pos h, he]

theorem nearGap (g : ℕ → ℝ → ℝ) (hx : x ∈ Ioo (D.a n) (D.b n)) :
    patch D g =ᶠ[𝓝 x] g n :=
  eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun _ hy => onGap g hy

theorem offGap (D : CantorGapListing cantorSet) (g : ℕ → ℝ → ℝ)
    (hx : x ∉ CantorGapOpenSet) : patch D g x = 0 := by
  rw [patch, dif_neg (mt (cover D).mpr hx)]

theorem onClosedGap (g : ℕ → ℝ → ℝ) (ha : g n (D.a n) = 0) (hb : g n (D.b n) = 0)
    (hx : x ∈ Icc (D.a n) (D.b n)) : patch D g x = g n x := by
  rcases hx.1.eq_or_lt with he | hl
  · rw [← he, offGap _ _ (endpoints D n).1, ha]
  rcases hx.2.eq_or_lt with he | hr
  · rw [he, offGap _ _ (endpoints D n).2, hb]
  exact onGap g ⟨hl, hr⟩

theorem outside (D : CantorGapListing cantorSet) (hx : x ∉ CantorGapOpenSet) (n : ℕ) :
    x ≤ D.a n ∨ D.b n ≤ x := by
  rcases le_or_gt x (D.a n) with h | h
  · exact .inl h
  · exact .inr (le_of_not_gt fun h' => hx ((cover D).mpr ⟨n, h, h'⟩))

structure Shape (D : CantorGapListing cantorSet) (f : ℝ → ℝ) : Prop where
  zero : ∀ x ∉ CantorGapOpenSet, f x = 0
  rise : ∀ n, StrictMonoOn f (Icc (D.a n) (CantorPeakCenter D n))
  fall : ∀ n, StrictAntiOn f (Icc (CantorPeakCenter D n) (D.b n))

variable {f : ℝ → ℝ}

theorem Shape.positive (h : Shape D f) (hx : x ∈ CantorGapOpenSet) : 0 < f x := by
  obtain ⟨i, hi⟩ := (cover D).mp hx
  rcases le_total x (CantorPeakCenter D i) with hl | hr
  · rw [← h.zero _ (endpoints D i).1]
    exact h.rise i (left_mem_Icc.mpr (center D i).1.le) ⟨hi.1.le, hl⟩ hi.1
  · rw [← h.zero _ (endpoints D i).2]
    exact h.fall i ⟨hr, hi.2.le⟩ (right_mem_Icc.mpr (center D i).2.le) hi.2

theorem Shape.nonneg (h : Shape D f) (x : ℝ) : 0 ≤ f x := by
  by_cases hx : x ∈ CantorGapOpenSet
  · exact (h.positive hx).le
  · exact (h.zero x hx).ge

theorem Shape.below (h : Shape D f) (hx : x ∈ Ioo (D.a n) (D.b n))
    (hne : x ≠ CantorPeakCenter D n) : f x < f (CantorPeakCenter D n) := by
  rcases hne.lt_or_gt with hl | hr
  · exact h.rise n ⟨hx.1.le, hl.le⟩ (right_mem_Icc.mpr (center D n).1.le) hl
  · exact h.fall n (left_mem_Icc.mpr (center D n).2.le) ⟨hr.le, hx.2.le⟩ hr

theorem Shape.peak (h : Shape D f) (n : ℕ) : StrictLocalMaximum f (CantorPeakCenter D n) := by
  have hc := center D n
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hc.1 hc.2)] with t ht hy using h.below hy ht

theorem Shape.maximal (h : Shape D f) (hx : x ∈ Icc (0 : ℝ) 1) :
    IsLocalMax f x ↔ x ∈ range (CantorPeakCenter D) := by
  constructor
  · intro hm
    have he : ∀ᶠ t in 𝓝 x, f t ≤ f x := hm
    have hg : x ∈ CantorGapOpenSet := by
      by_contra hn
      have hc : x ∈ closure CantorGapOpenSet := Chapter06.p387_l17.2.1 hx
      obtain ⟨t, ht, hle⟩ := ((mem_closure_iff_frequently.mp hc).and_eventually he).exists
      exact (h.positive ht).not_ge (hle.trans (h.zero x hn).le)
    obtain ⟨i, hi⟩ := (cover D).mp hg
    refine ⟨i, ?_⟩
    rcases lt_trichotomy x (CantorPeakCenter D i) with hl | heq | hr
    · obtain ⟨t, ht, hle⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hl)).and
        (he.filter_mono nhdsWithin_le_nhds)).exists
      exact False.elim ((h.rise i ⟨hi.1.le, hl.le⟩
        ⟨(hi.1.trans ht.1).le, ht.2.le⟩ ht.1).not_ge hle)
    · exact heq.symm
    · obtain ⟨t, ht, hle⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hr)).and
        (he.filter_mono nhdsWithin_le_nhds)).exists
      exact False.elim ((h.fall i ⟨ht.1.le, (ht.2.trans hi.2).le⟩
        ⟨hr.le, hi.2.le⟩ ht.2).not_ge hle)
  · rintro ⟨i, rfl⟩
    exact strictLocalMaximum_isLocalMax (h.peak i)

theorem Shape.minimal (h : Shape D f) (hx : x ∈ Icc (0 : ℝ) 1) :
    IsLocalMin f x ↔ x ∈ cantorSet := by
  rw [Chapter06.p386_l32.1]
  constructor
  · intro hm
    refine ⟨hx, fun hg => ?_⟩
    obtain ⟨i, hi⟩ := (cover D).mp hg
    have he : ∀ᶠ t in 𝓝 x, f x ≤ f t := hm
    rcases le_total x (CantorPeakCenter D i) with hl | hr
    · obtain ⟨t, ht, hle⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hi.1)).and
        (he.filter_mono nhdsWithin_le_nhds)).exists
      exact (h.rise i ⟨ht.1.le, ht.2.le.trans hl⟩ ⟨hi.1.le, hl⟩ ht.2).not_ge hle
    · obtain ⟨t, ht, hle⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hi.2)).and
        (he.filter_mono nhdsWithin_le_nhds)).exists
      exact (h.fall i ⟨hr, hi.2.le⟩ ⟨hr.trans ht.1.le, ht.2.le⟩ ht.1).not_ge hle
  · intro hk
    exact Eventually.of_forall fun t => (h.zero x hk.2).le.trans (h.nonneg t)

def slopeFactor (D : CantorGapListing cantorSet) (n : ℕ) :=
  (1 / ((n : ℝ) + 1)) / ((D.b n - D.a n) / 2)

theorem slopeFactor_pos (D : CantorGapListing cantorSet) (n : ℕ) : 0 < slopeFactor D n :=
  div_pos (by positivity) (half_pos (sub_pos.mpr (D.lt n)))

def triangle (D : CantorGapListing cantorSet) (n : ℕ) (x : ℝ) :=
  slopeFactor D n * min (x - D.a n) (D.b n - x)

end CantorPeakProof

open CantorPeakProof

def p447_l25 := patch D (triangle D)
abbrev CantorTents := p447_l25

theorem exercise_7_5_3_a (n : ℕ) :
    (∀ x ∈ Icc (D.a n) (CantorPeakCenter D n),
      CantorTents D x = slopeFactor D n * (x - D.a n)) ∧
    (∀ x ∈ Icc (CantorPeakCenter D n) (D.b n),
      CantorTents D x = slopeFactor D n * (D.b n - x)) ∧
    CantorTents D (CantorPeakCenter D n) = 1 / ((n : ℝ) + 1) := by
  have he {x : ℝ} (hx : x ∈ Icc (D.a n) (D.b n)) :
      CantorTents D x = triangle D n x := by
    refine onClosedGap (triangle D) ?_ ?_ hx
    · rw [triangle, sub_self, min_eq_left (sub_nonneg.mpr (D.lt n).le), mul_zero]
    · rw [triangle, sub_self, min_eq_right (sub_nonneg.mpr (D.lt n).le), mul_zero]
  have hc := center D n
  have hl : ∀ x ∈ Icc (D.a n) (CantorPeakCenter D n),
      CantorTents D x = slopeFactor D n * (x - D.a n) := by
    rintro x ⟨ha, hb⟩
    rw [he ⟨ha, hb.trans hc.2.le⟩, triangle, min_eq_left]
    unfold CantorPeakCenter cantorPeakCenter at hb
    linarith
  refine ⟨hl, ?_, ?_⟩
  · rintro x ⟨ha, hb⟩
    rw [he ⟨hc.1.le.trans ha, hb⟩, triangle, min_eq_right]
    unfold CantorPeakCenter cantorPeakCenter at ha
    linarith
  · rw [hl _ (right_mem_Icc.mpr hc.1.le), slopeFactor,
      show CantorPeakCenter D n - D.a n = (D.b n - D.a n) / 2 by
        unfold CantorPeakCenter cantorPeakCenter; ring]
    exact div_mul_cancel₀ _ (half_pos (sub_pos.mpr (D.lt n))).ne'

abbrev EquationsOfBothClosedTentSegments := exercise_7_5_3_a

theorem CantorPeakProof.tentShape : Shape D (CantorTents D) where
  zero _ hx := offGap D _ hx
  rise n := by
    intro x hx y hy h
    have hl := (exercise_7_5_3_a D n).1
    rw [hl x hx, hl y hy]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right h _) (slopeFactor_pos D n)
  fall n := by
    intro x hx y hy h
    have hr := (exercise_7_5_3_a D n).2.1
    rw [hr x hx, hr y hy]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left h _) (slopeFactor_pos D n)

theorem exercise_7_5_3_b : ContinuousOn (CantorTents D) (Icc 0 1) := by
  intro x _
  apply ContinuousAt.continuousWithinAt
  have hc (n : ℕ) : Continuous (triangle D n) :=
    continuous_const.mul ((continuous_id.sub continuous_const).min (continuous_const.sub continuous_id))
  by_cases hx : x ∈ CantorGapOpenSet
  · obtain ⟨n, hn⟩ := (cover D).mp hx
    exact (hc n).continuousAt.congr_of_eventuallyEq (nearGap _ hn)
  have hz := (tentShape D).zero x hx
  rw [ContinuousAt, hz]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  have hf : ∀ᶠ t in 𝓝 x, ∀ i ∈ Iio N, triangle D i t < ε := by
    apply (eventually_all_finite (finite_Iio N)).mpr
    intro i _
    have h₀ : triangle D i x ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos (slopeFactor_pos D i).le
      rcases outside D hx i with h | h
      · exact (min_le_left _ _).trans (sub_nonpos.mpr h)
      · exact (min_le_right _ _).trans (sub_nonpos.mpr h)
    exact (hc i).continuousAt.eventually (gt_mem_nhds (h₀.trans_lt hε))
  filter_upwards [hf] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((tentShape D).nonneg t)]
  by_cases hg : t ∈ CantorGapOpenSet
  · obtain ⟨i, hi⟩ := (cover D).mp hg
    rcases lt_or_ge i N with h | h
    · exact (onGap (triangle D) hi).trans_lt (ht i h)
    have hub : CantorTents D t ≤ CantorTents D (CantorPeakCenter D i) := by
      rcases eq_or_ne t (CantorPeakCenter D i) with he | he
      · rw [he]
      · exact ((tentShape D).below hi he).le
    rw [(exercise_7_5_3_a D i).2.2] at hub
    have hle : (N : ℝ) + 1 ≤ (i : ℝ) + 1 := by
      linarith [(Nat.cast_le.mpr h : (N : ℝ) ≤ i)]
    exact hub.trans_lt ((one_div_le_one_div_of_le (by positivity) hle).trans_lt hN)
  · rw [(tentShape D).zero t hg]
    exact hε

abbrev ContinuityOfTentsByFiniteHighPeaks := exercise_7_5_3_b

theorem exercise_7_5_3_c (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ CantorTents D x ∧ (CantorTents D x = 0 ↔ x ∈ cantorSet) ∧
    (IsMinOn (CantorTents D) (Icc 0 1) x ↔ x ∈ cantorSet) := by
  have h := tentShape D
  have hz : CantorTents D x = 0 ↔ x ∈ cantorSet := by
    rw [Chapter06.p386_l32.1]
    exact ⟨fun he => ⟨hx, fun hg => (h.positive hg).ne' he⟩, fun hk => h.zero x hk.2⟩
  refine ⟨h.nonneg x, hz, ⟨?_, fun hk => isMinOn_iff.mpr fun y _ =>
    (hz.mpr hk).le.trans (h.nonneg y)⟩⟩
  intro hm
  apply hz.mp
  have h0 := isMinOn_iff.mp hm 0 (left_mem_Icc.mpr zero_le_one)
  exact le_antisymm (h0.trans (h.zero 0 (fun hg => hg.2 zero_mem_cantorSet)).le) (h.nonneg x)

abbrev CantorSetIsExactlyTheZeroMinimumSet := exercise_7_5_3_c

theorem exercise_7_5_3_d :
    (∀ n, CantorPeakCenter D n ∈ Ioo (0 : ℝ) 1 ∧
      IsLocalMax (CantorTents D) (CantorPeakCenter D n) ∧
      StrictLocalMaximum (CantorTents D) (CantorPeakCenter D n)) ∧
    ∀ x ∈ Ioo (0 : ℝ) 1, IsLocalMax (CantorTents D) x ↔ x ∈ range (CantorPeakCenter D) := by
  have h := tentShape D
  exact ⟨fun n => ⟨((cover D).mpr ⟨n, center D n⟩).1,
    strictLocalMaximum_isLocalMax (h.peak n), h.peak n⟩,
    fun _ hx => h.maximal (Ioo_subset_Icc_self hx)⟩

abbrev TentMaximaAreExactlyTheGapMidpoints := exercise_7_5_3_d

theorem exercise_7_5_5_cantor :
    let M := {x ∈ Ioo (0 : ℝ) 1 | IsLocalMax (CantorTents D) x}
    M.Infinite ∧ (∀ x ∈ M, StrictLocalMaximum (CantorTents D) x) ∧
      {x ∈ Ioo (0 : ℝ) 1 | StrictLocalMaximum (CantorTents D) x}.Countable := by
  intro M
  obtain ⟨hc, he⟩ := exercise_7_5_3_d D
  have hi : Function.Injective (CantorPeakCenter D) := by
    intro n m h
    by_contra hne
    exact disjoint_left.mp (D.separate n m hne) (center D n) (h.symm ▸ center D m)
  refine ⟨(infinite_range_of_injective hi).mono ?_, ?_,
    (exercise_7_5_6 _).mono fun _ h => h.2⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨(hc n).1, (hc n).2.1⟩
  · intro x hx
    obtain ⟨n, rfl⟩ := (he x hx.1).mp hx.2
    exact (hc n).2.2

abbrev InfinitelyManyCountableStrictTentPeaks := exercise_7_5_5_cantor

end
end Bruckner.ElementaryRealAnalysis.Chapter07
