import Bruckner.ElementaryRealAnalysis.Chapter04.CompactSequences
import Bruckner.ElementaryRealAnalysis.Chapter04.CountableSets
import Bruckner.ElementaryRealAnalysis.Chapter06.CantorGeometryStages
import Bruckner.ElementaryRealAnalysis.Chapter06.NowhereDense
import Bruckner.ElementaryRealAnalysis.Chapter06.NullCovers
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Bornology

/-! ## §6.8 — Examples, unions and finite covers (PDF 407–414)

Index `k` denotes the book's `k + 1` in a listing or a series. Stage `n`
of the Cantor construction means the remainder after `n` deletions.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set Filter MeasureTheory Chapter04
open scoped Topology ENNReal

noncomputable section

theorem p407_l25 {a b : ℝ} (hab : a < b) : volume.real (Ioo a b) = b - a :=
  Real.volume_real_Ioo_of_le hab.le

abbrev OpenIntervalLength := @p407_l25

theorem p407_l26 (n : ℕ) :
    ⋃₀ (CantorGapStage n) = preCantorSet n \ preCantorSet (n + 1) ∧
    (CantorGapStage n).ncard = 2 ^ n ∧
    ∀ J ∈ CantorGapStage n, volume.real J = (1 / 3 : ℝ) ^ (n + 1) := by
  obtain ⟨he, hc, _, hI⟩ := p385_l71 n
  refine ⟨(p257_l15 n).2.2.2.2, hc, ?_⟩
  intro J hJ
  have hlen := (p387_l27 n).1 J (he.symm ▸ hJ)
  obtain ⟨a, b, hab, rfl⟩ := hI J hJ
  rw [csSup_Ioo hab, csInf_Ioo hab] at hlen
  exact (p407_l25 hab).trans hlen

abbrev CountAndWidthOfDeletedThirds := p407_l26

theorem p407_l28 : HasSum (fun n : ℕ => (2 : ℝ) ^ n / 3 ^ (n + 1)) 1 :=
  p388_l04.1.congr_fun fun n => (p387_l27 n).2.2

abbrev GeometricSumOfDeletedThirds := p407_l28

/-- Subtract the disjoint component lengths from the length of the original interval. -/
theorem p408_l04 : volume CantorGapOpenSet = 1 ∧ volume cantorSet = 0 := by
  let S := ComponentIntervals CantorGapOpenSet
  have he : S = range CantorGapInterval := exercise_4_3_23_a.2
  have hc : S.Countable := by rw [he]; exact countable_range _
  have hd : S.Pairwise Disjoint := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    exact (p253_l19 hx hy).resolve_left hne
  have hu : ⋃₀ S = CantorGapOpenSet := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, _, rfl⟩, hx⟩
      exact connectedComponentIn_subset _ _ hx
    · intro hx
      exact ⟨_, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩
  have hI : ∀ J ∈ S, ∃ a b : ℝ, a < b ∧ J = Ioo a b := by
    rw [he]
    rintro _ ⟨w, rfl⟩
    exact ⟨_, _, (CantorGeometryProof.gap_bounds w).1, rfl⟩
  let L (J : S) := sSup (J : Set ℝ) - sInf (J : Set ℝ)
  have hL : HasSum L 1 := exercise_4_3_23_c
  have hlen (J : S) : 0 ≤ L J ∧ volume (J : Set ℝ) = ENNReal.ofReal (L J) := by
    obtain ⟨a, b, hab, hJ⟩ := hI J J.property
    dsimp only [L]
    rw [hJ, csSup_Ioo hab, csInf_Ioo hab, Real.volume_Ioo]
    exact ⟨sub_nonneg.mpr hab.le, rfl⟩
  have hm : ∀ J ∈ S, MeasurableSet J := by
    intro J hJ
    obtain ⟨a, b, _, rfl⟩ := hI J hJ
    exact measurableSet_Ioo
  have hv : volume CantorGapOpenSet = 1 := by
    calc
      volume CantorGapOpenSet = volume (⋃₀ S) := by rw [hu]
      _ = ∑' J : S, volume (J : Set ℝ) := measure_sUnion hc hd hm
      _ = ∑' J : S, ENNReal.ofReal (L J) := tsum_congr fun J => (hlen J).2
      _ = ENNReal.ofReal (∑' J : S, L J) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun J => (hlen J).1) hL.summable).symm
      _ = 1 := by rw [hL.tsum_eq, ENNReal.ofReal_one]
  have hsub : CantorGapOpenSet ⊆ Icc (0 : ℝ) 1 :=
    (p257_l15 0).2.1.trans Ioo_subset_Icc_self
  have hfin : volume CantorGapOpenSet ≠ ∞ := by rw [hv]; exact ENNReal.one_ne_top
  refine ⟨hv, ?_⟩
  rw [p386_l32.1, measure_sdiff hsub (p257_l15 0).1.measurableSet.nullMeasurableSet hfin,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_one, hv, tsub_self]

abbrev CantorLengthBySubtractingDisjointGaps := p408_l04

theorem p407_l19 :
    ¬ cantorSet.Countable ∧ IsNowhereDense cantorSet ∧
    (∀ I : Set ℝ, I.OrdConnected → I.Nontrivial → ¬ DenseIn cantorSet I) ∧
    volume cantorSet = 0 :=
  ⟨p376_l24.1, p376_l24.2, (p376_l10 _).mp p376_l24.2, p408_l04.2⟩

abbrev UncountableNowhereDenseSetOfLengthZero := p407_l19

/-- Number the binary addresses, retaining both disjointness and the exact sum. -/
theorem p408_l11 (n : ℕ) :
    cantorSet ⊆ preCantorSet n ∧
    ∃ a b : Fin (2 ^ n) → ℝ, preCantorSet n = (⋃ i, Icc (a i) (b i)) ∧
      (∀ i, b i - a i = (1 / 3 : ℝ) ^ n) ∧
      Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))) ∧
      (∑ i, (b i - a i)) = (2 / 3 : ℝ) ^ n := by
  obtain ⟨_, hc, hU, _, hd⟩ := exercise_4_4_9_a n
  let e : Fin (2 ^ n) ≃ (Fin n → Bool) := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun _ hx => mem_iInter.mp hx n, fun i => CantorBlockEndpoint n (e i) 0,
    fun i => CantorBlockEndpoint n (e i) 1, ?_, fun i => (CantorGeometryProof.coordinates n (e i)).1,
    fun i j hij => hd _ _ (e.injective.ne hij), ?_⟩
  · rw [hU]
    ext x
    simp only [mem_iUnion]
    exact e.surjective.exists
  · exact (e.sum_comp (fun w => CantorBlockEndpoint n w 1 - CantorBlockEndpoint n w 0)).trans
      (exercise_4_4_9_b n)

abbrev NumberedCantorRemainderCover := p408_l11

theorem example_6_29 :
    HasSum (fun n : ℕ => (2 : ℝ) ^ n / 3 ^ (n + 1)) 1 ∧
    (∀ n : ℕ, volume.real (preCantorSet n) = (2 / 3 : ℝ) ^ n) ∧
    Tendsto (fun n => volume.real (preCantorSet n)) atTop (𝓝 0) ∧
    volume cantorSet = 0 := by
  have hv (n : ℕ) : volume (preCantorSet n) = ENNReal.ofReal ((2 / 3 : ℝ) ^ n) := by
    obtain ⟨_, a, b, hU, hw, hd, hs⟩ := p408_l11 n
    have hp (i) : 0 ≤ b i - a i := by rw [hw]; positivity
    rw [hU, measure_iUnion hd (fun _ => measurableSet_Icc), tsum_fintype]
    simp_rw [Real.volume_Icc]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i), hs]
  have h (n : ℕ) : volume.real (preCantorSet n) = (2 / 3 : ℝ) ^ n := by
    rw [measureReal_def, hv, ENNReal.toReal_ofReal (by positivity)]
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num)
  refine ⟨p407_l28, h, ?_, ?_⟩
  · simp_rw [h]
    exact ht
  · have hlim := ENNReal.tendsto_ofReal ht
    rw [ENNReal.ofReal_zero] at hlim
    apply nonpos_iff_eq_zero.mp
    exact ge_of_tendsto hlim (Eventually.of_forall fun n =>
      (measure_mono (μ := volume) (p408_l11 n).1).trans_eq (hv n))

abbrev CantorLengthByDeletionsAndRemainders := example_6_29

theorem p408_l08 :
    cantorSet ⊆ Icc 0 (1 / 3) ∪ Icc (2 / 3) 1 ∧
    volume.real (preCantorSet 1) = 2 * (1 / 3) ∧
    volume.real (preCantorSet 2) = 4 * (1 / 9) := by
  rw [← exercise_4_4_9_d.1, example_6_29.2.1 1, example_6_29.2.1 2]
  exact ⟨(p408_l11 1).1, by norm_num, by norm_num⟩

abbrev FirstTwoCantorRemainderLengths := p408_l08

private theorem widenClosedIntervals {N : ℕ} (hN : 0 < N) (a b : Fin N → ℝ)
    (hab : ∀ i, a i ≤ b i) {δ : ℝ} (hδ : 0 < δ) :
    let r := δ / (2 * (N : ℝ))
    (∀ i, a i - r < b i + r) ∧
    (⋃ i, Icc (a i) (b i)) ⊆ (⋃ i, Ioo (a i - r) (b i + r)) ∧
    (∑ i, ((b i + r) - (a i - r))) = (∑ i, (b i - a i)) + δ := by
  let r := δ / (2 * (N : ℝ))
  have hR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hr : 0 < r := by unfold r; positivity
  refine ⟨fun i => (sub_lt_self _ hr).trans ((hab i).trans_lt (lt_add_of_pos_right _ hr)), ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, (sub_lt_self _ hr).trans_le hi.1, hi.2.trans_lt (lt_add_of_pos_right _ hr)⟩
  · calc
      (∑ i, ((b i + r) - (a i - r))) = ∑ i, ((b i - a i) + 2 * r) :=
        Finset.sum_congr rfl fun _ _ => by ring
      _ = (∑ i, (b i - a i)) + δ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr 1
        unfold r
        field_simp <;> ring

theorem p409_l31 {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) {ε : ℝ} (hε : 0 < ε) :
    let r := ε / (2 * (N : ℝ))
    (∀ i, x i - r < x i + r) ∧ range x ⊆ (⋃ i, Ioo (x i - r) (x i + r)) ∧
    (∑ i, ((x i + r) - (x i - r))) = ε := by
  obtain ⟨h, hU, hs⟩ := widenClosedIntervals hN x x (fun _ => le_rfl) hε
  refine ⟨h, ?_, by simpa only [sub_self, Finset.sum_const_zero, zero_add] using hs⟩
  rintro _ ⟨i, rfl⟩
  exact hU (mem_iUnion.mpr ⟨i, le_rfl, le_rfl⟩)

abbrev EqualRadiusCoverOfFiniteListing := @p409_l31

theorem example_6_31 {E : Set ℝ} (hE : E.Finite) : IsNullSet E := by
  rcases E.eq_empty_or_nonempty with rfl | hne
  · exact (definition_6_30_iff _).mpr measure_empty
  letI := hE.fintype
  let e := (Fintype.equivFin E).symm
  let x (i : Fin (Fintype.card E)) : ℝ := e i
  have hN : 0 < Fintype.card E := Fintype.card_pos_iff.mpr hne.to_subtype
  refine (p409_l27 E).mpr fun ε hε => Or.inl ?_
  obtain ⟨h, hU, hs⟩ := p409_l31 hN x hε
  refine ⟨Fintype.card E, fun i => x i - ε / (2 * (Fintype.card E : ℝ)),
    fun i => x i + ε / (2 * (Fintype.card E : ℝ)), h, ?_, hs.le⟩
  intro y hy
  exact hU ⟨e.symm ⟨y, hy⟩, congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩

abbrev FiniteRealSetsHaveMeasureZero := @example_6_31

theorem p410_l04 (x : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    let r := fun i : ℕ => ε / 2 ^ (i + 2)
    (∀ i, x i - r i < x i + r i) ∧ range x ⊆ (⋃ i, Ioo (x i - r i) (x i + r i)) ∧
    HasSum (fun i => (x i + r i) - (x i - r i)) ε := by
  have hr (i : ℕ) : 0 < ε / 2 ^ (i + 2) := by positivity
  refine ⟨fun i => (sub_lt_self _ (hr i)).trans (lt_add_of_pos_right _ (hr i)), ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact mem_iUnion.mpr ⟨i, sub_lt_self _ (hr i), lt_add_of_pos_right _ (hr i)⟩
  · apply (hasSum_geometric_two' ε).congr_fun
    intro i
    change (x i + ε / 2 ^ (i + 2)) - (x i - ε / 2 ^ (i + 2)) = ε / 2 / 2 ^ i
    rw [pow_add]
    field_simp <;> ring

abbrev DyadicCoverOfCountableListing := @p410_l04

theorem example_6_32 {E : Set ℝ} (hE : E.Countable) : IsNullSet E := by
  rcases E.eq_empty_or_nonempty with rfl | hne
  · exact example_6_31 finite_empty
  obtain ⟨x, rfl⟩ := hE.exists_eq_range hne
  refine (p409_l27 _).mpr fun ε hε => Or.inr ?_
  obtain ⟨h, hU, hs⟩ := p410_l04 x hε
  exact ⟨fun i => x i - ε / 2 ^ (i + 2), fun i => x i + ε / 2 ^ (i + 2),
    h, hU, ε, hs, le_rfl⟩

abbrev CountableRealSetsHaveMeasureZero := @example_6_32

theorem p410_l32 {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (δ : ℝ), 0 < n ∧ 0 < δ ∧ (2 / 3 : ℝ) ^ n + δ < ε ∧
      ∃ a b : Fin (2 ^ n) → ℝ, (∀ i, a i < b i) ∧
        preCantorSet n ⊆ (⋃ i, Ioo (a i) (b i)) ∧
        (∑ i, (b i - a i)) = (2 / 3 : ℝ) ^ n + δ := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨n, hn, hnpos⟩ := ((ht.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop 0)).exists
  let δ := (ε - (2 / 3 : ℝ) ^ n) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hn)
  obtain ⟨_, a, b, hU, hw, _, hs⟩ := p408_l11 n
  have hab (i) : a i ≤ b i := sub_nonneg.mp (by rw [hw]; positivity)
  obtain ⟨h, hcov, hsum⟩ := widenClosedIntervals (by positivity) a b hab hδ
  let r := δ / (2 * ((2 ^ n : ℕ) : ℝ))
  refine ⟨n, δ, hnpos, hδ, by unfold δ; linarith, fun i => a i - r, fun i => b i + r, h, ?_, ?_⟩
  · rw [hU]
    exact hcov
  · rw [hs] at hsum
    exact hsum

abbrev EnlargeCantorBlocksWithinSpareLength := @p410_l32

theorem p411_l20 : HasSmallFiniteCovers cantorSet := by
  intro ε hε
  obtain ⟨n, δ, _, _, hlt, a, b, hab, hU, hs⟩ := p410_l32 hε
  exact ⟨2 ^ n, a, b, hab, (p408_l11 n).1.trans hU, hs.trans_lt hlt⟩

abbrev ArbitrarilyShortFiniteCantorCovers := p411_l20

theorem example_6_33 : IsNullSet cantorSet :=
  smallFiniteCovers_null p411_l20

abbrev CantorSetHasMeasureZero := example_6_33

theorem p410_l40 (E : ℕ → Set ℝ) (hE : ∀ n, (E n).Countable) : (⋃ n, E n).Countable :=
  theorem_4_35_2 E hE

abbrev CountableUnionComparisonForNullSets := p410_l40

/-- Give row `k` the budget `ε / 2^(k+1)`. Nonnegativity permits enumeration
of the whole array, and strictness already in row zero saves positive length. -/
theorem theorem_6_34 (E : ℕ → Set ℝ) (hE : ∀ k, IsNullSet (E k)) :
    IsNullSet (⋃ k, E k) := by
  intro ε hε
  have row (k : ℕ) : ∃ (a b : ℕ → ℝ) (s : ℝ), (∀ i, a i < b i) ∧
      E k ⊆ (⋃ i, Ioo (a i) (b i)) ∧ HasSum (fun i => b i - a i) s ∧ s < ε / 2 / 2 ^ k := by
    obtain ⟨a, b, hab, hU, s, hs, hlt⟩ := hE k (ε / 2 / 2 ^ k) (by positivity)
    exact ⟨a, b, s, hab, hU, hs, hlt⟩
  choose a b s hab hU hsum hlt using row
  have hn (k) : 0 ≤ s k :=
    hasSum_le (fun i => sub_nonneg.mpr (hab k i).le) hasSum_zero (hsum k)
  have hg := hasSum_geometric_two' ε
  have hs : Summable s := Summable.of_nonneg_of_le hn (fun k => (hlt k).le) hg.summable
  have htotal : (∑' k, s k) < ε :=
    (Summable.tsum_lt_tsum (fun k => (hlt k).le) (hlt 0) hs hg.summable).trans_eq hg.tsum_eq
  let f (p : ℕ × ℕ) := b p.1 p.2 - a p.1 p.2
  have hf : Summable f := by
    apply (summable_prod_of_nonneg (f := f) (fun p => sub_nonneg.mpr (hab p.1 p.2).le)).mpr
    exact ⟨fun k => (hsum k).summable, hs.congr fun k => (hsum k).tsum_eq.symm⟩
  have harray : HasSum f (∑' k, s k) :=
    hf.hasSum_iff.mpr ((hf.hasSum.prod_fiberwise (g := s) hsum).unique hs.hasSum)
  let e := Nat.pairEquiv.symm
  refine ⟨fun n => a (e n).1 (e n).2, fun n => b (e n).1 (e n).2,
    fun n => hab _ _, ?_, _, (e.hasSum_iff (f := f)).mpr harray, htotal⟩
  intro x hx
  obtain ⟨k, hk⟩ := mem_iUnion.mp hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hU k hk)
  exact mem_iUnion.mpr ⟨e.symm (k, i), by dsimp only; rw [e.apply_symm_apply]; exact hi⟩

abbrev CountableUnionOfNullRealSets := theorem_6_34

theorem p411_l22 :
    RationalPoints.Countable ∧ IsNullSet RationalPoints ∧
    ∀ (N : ℕ) (a b : Fin N → ℝ) (M : ℝ), ∃ x ∈ RationalPoints,
      M < x ∧ x ∉ (⋃ i, Ioo (a i) (b i)) := by
  have hc : RationalPoints.Countable := countable_range ((↑) : ℚ → ℝ)
  refine ⟨hc, example_6_32 hc, ?_⟩
  intro N a b M
  obtain ⟨u, hu⟩ := (finite_range b).bddAbove
  obtain ⟨q, hq⟩ := exists_rat_gt (max u M)
  refine ⟨q, ⟨q, rfl⟩, (le_max_right _ _).trans_lt hq, ?_⟩
  intro h
  obtain ⟨i, hi⟩ := mem_iUnion.mp h
  exact hi.2.not_ge ((hu (mem_range_self i)).trans ((le_max_left _ _).trans_lt hq).le)

abbrev ArbitrarilyLargeRationalsEscapeFiniteCovers := p411_l22

/-- If every initial segment misses a point, a subsequence of those points
converges in `E`. Its limit's interval must contain some point chosen to miss it. -/
theorem p412_l22 {E : Set ℝ} (hE : IsCompact E) (a b : ℕ → ℝ)
    (hU : E ⊆ (⋃ i, Ioo (a i) (b i))) :
    ∃ n : ℕ, E ⊆ (⋃ i : Fin (n + 1), Ioo (a i) (b i)) := by
  by_contra h
  have miss (k : ℕ) : ∃ x ∈ E, ∀ i ≤ k, x ∉ Ioo (a i) (b i) := by
    obtain ⟨x, hx, hx'⟩ := not_subset.mp
      (show ¬ E ⊆ (⋃ i : Fin (k + 1), Ioo (a i) (b i)) from fun hk => h ⟨k, hk⟩)
    exact ⟨x, hx, fun i hi hi' => hx' (mem_iUnion.mpr ⟨⟨i, Nat.lt_succ_of_le hi⟩, hi'⟩)⟩
  choose x hx hmiss using miss
  obtain ⟨z, φ, hφ, ht⟩ := (p264_l06 hE.isBounded hx).2
  have hz : z ∈ E := hE.isClosed.mem_of_tendsto ht (Eventually.of_forall fun j => hx (φ j))
  obtain ⟨M, hM⟩ := mem_iUnion.mp (hU hz)
  have hnear : ∀ᶠ j in atTop, x (φ j) ∈ Ioo (a M) (b M) :=
    ht.eventually (isOpen_Ioo.mem_nhds hM)
  obtain ⟨j, hj, hlarge⟩ := (hnear.and (hφ.tendsto_atTop.eventually_ge_atTop M)).exists
  exact hmiss (φ j) M hlarge hj

abbrev CompactIntervalCoverHasCoveringPrefix := @p412_l22

theorem theorem_6_35 {E : Set ℝ} (hE : IsCompact E) (h : IsNullSet E) :
    HasSmallFiniteCovers E := by
  intro ε hε
  obtain ⟨a, b, hab, hU, s, hs, hlt⟩ := h ε hε
  obtain ⟨n, hn⟩ := p412_l22 hE a b hU
  refine ⟨n + 1, fun i => a i, fun i => b i, fun i => hab i, hn, ?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun i => b i - a i) (n + 1)]
  exact (sum_le_hasSum (Finset.range (n + 1)) (fun i _ => sub_nonneg.mpr (hab i).le) hs).trans_lt hlt

abbrev CompactNullSetsHaveShortFiniteCovers := @theorem_6_35

abbrev p414_l15 := HasSmallFiniteCovers

abbrev HasZeroContent := p414_l15

theorem exercise_6_8_14 (E : Set ℝ) :
    HasZeroContent E ↔ Bornology.IsBounded E ∧ IsNullSet (closure E) := by
  constructor
  · intro h
    exact ⟨isBounded_iff_bddBelow_bddAbove.mpr
      ⟨smallFiniteCovers_bddBelow h, smallFiniteCovers_bddAbove h⟩, smallFiniteCovers_closure_null h⟩
  · rintro ⟨hb, hcl⟩ ε hε
    obtain ⟨N, a, b, hab, hU, hs⟩ := theorem_6_35 hb.isCompact_closure hcl ε hε
    exact ⟨N, a, b, hab, subset_closure.trans hU, hs⟩

abbrev ZeroContentIffBoundedWithNullClosure := exercise_6_8_14

end

end Bruckner.ElementaryRealAnalysis.Chapter06
