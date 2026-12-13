import Bruckner.ElementaryRealAnalysis.Chapter08.DarbouxSums
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! §8.2, PDF 512–514. Cauchy's first method, directly with the book's sums.
Sequence index `k` denotes partition number `k + 1`, not its number of cells. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Chapter04 Set Filter
open scoped Topology

variable {a b ε δ : ℝ} {f : ℝ → ℝ} {n m : ℕ} {x y : ℕ → ℝ}

theorem p512_l11 (hf : ContinuousOn f (Icc a b)) (hp : IntervalPartition a b n x)
    {i : ℕ} (hi : i < n) :
    IsGreatest (f '' Icc (x i) (x (i + 1))) (sSup (f '' Icc (x i) (x (i + 1)))) ∧
    IsLeast (f '' Icc (x i) (x (i + 1))) (sInf (f '' Icc (x i) (x (i + 1)))) := by
  have hc := isCompact_Icc.image_of_continuousOn (hf.mono (cellSubset hp hi))
  have h := p266_l29 ((nonempty_Icc.mpr (hp.2.2.2 i hi).le).image f) hc.isClosed hc.isBounded
  exact ⟨h.1, h.2.1⟩

abbrev ContinuousCellSupremaAndInfimaAreExtrema := @p512_l11

private theorem attainCellSum (g : ℕ → ℝ)
    (hg : ∀ i < n, g i ∈ f '' Icc (x i) (x (i + 1))) :
    (∑ i ∈ Finset.range n, (x (i + 1) - x i) * g i) ∈
      TaggedSum f n x '' {t | TagsOn n x t} := by
  have h (i : ℕ) (hi : i < n) : ∃ z ∈ Icc (x i) (x (i + 1)), f z = g i := hg i hi
  choose! t ht he using h
  refine ⟨t, ht, ?_⟩
  rw [TaggedSum, p510_l19]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [he i (Finset.mem_range.mp hi)]

theorem p512_l26 (hf : ContinuousOn f (Icc a b)) (hp : IntervalPartition a b n x) :
    IsGreatest (TaggedSum f n x '' {t | TagsOn n x t}) (UpperSum f n x) ∧
    IsLeast (TaggedSum f n x '' {t | TagsOn n x t}) (LowerSum f n x) ∧
    ∀ t, TagsOn n x t → TaggedSum f n x t ∈ Icc (LowerSum f n x) (UpperSum f n x) := by
  have h (t : ℕ → ℝ) (ht : TagsOn n x t) :=
    exercise_8_2_17_d (Chapter05.theorem_5_49 hf) hp ht
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, h⟩
  · exact attainCellSum (f := f) (n := n) (x := x) (fun i => sSup (f '' Icc (x i) (x (i + 1))))
      (fun _ hi => (p512_l11 hf hp hi).1.1)
  · rintro _ ⟨t, ht, rfl⟩
    exact (h t ht).2
  · exact attainCellSum (f := f) (n := n) (x := x) (fun i => sInf (f '' Icc (x i) (x (i + 1))))
      (fun _ hi => (p512_l11 hf hp hi).2.1)
  · rintro _ ⟨t, ht, rfl⟩
    exact (h t ht).1

abbrev UpperAndLowerSumsAreExtremalTaggedSums := @p512_l26

theorem p512_l28 (hab : a < b) (hf : ContinuousOn f (Icc a b)) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
      |u - v| < δ → |f u - f v| < ε / (b - a) :=
  (Chapter05.definition_5_46 _ _).mp (Chapter05.theorem_5_48 hf) _
    (div_pos hε (sub_pos.mpr hab))

abbrev UniformRadiusScaledByIntervalLength := @p512_l28

private theorem absInBracket {l u s t : ℝ} (hs : s ∈ Icc l u) (ht : t ∈ Icc l u) :
    |s - t| ≤ u - l := by
  exact abs_le.mpr ⟨by rw [neg_sub]; exact sub_le_sub hs.1 ht.2, sub_le_sub hs.2 ht.1⟩

theorem p512_l34 (hf : ContinuousOn f (Icc a b))
    (hδ : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |u - v| < δ → |f u - f v| < ε / (b - a))
    (hp : IntervalPartition a b n x) (hm : MeshBelow n x δ) {i : ℕ} (hi : i < n) :
    sSup (f '' Icc (x i) (x (i + 1))) - sInf (f '' Icc (x i) (x (i + 1))) < ε / (b - a) := by
  obtain ⟨hmax, hmin⟩ := p512_l11 hf hp hi
  obtain ⟨u, hu, eu⟩ := hmax.1
  obtain ⟨v, hv, ev⟩ := hmin.1
  rw [← eu, ← ev]
  exact (le_abs_self _).trans_lt (hδ u (cellSubset hp hi hu) v (cellSubset hp hi hv)
    ((absInBracket hu hv).trans_lt (hm i hi)))

abbrev FineCellOscillationBound := @p512_l34

theorem p513_l04 (hab : a < b) (hf : ContinuousOn f (Icc a b)) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (x : ℕ → ℝ), IntervalPartition a b n x →
      MeshBelow n x δ → UpperSum f n x - LowerSum f n x ∈ Ico 0 ε := by
  obtain ⟨δ, hδ, hu⟩ := p512_l28 hab hf hε
  refine ⟨δ, hδ, fun n x hp hm => ⟨sub_nonneg.mpr
    (exercise_8_2_17_b (Chapter05.theorem_5_49 hf) hp hp), ?_⟩⟩
  calc
    UpperSum f n x - LowerSum f n x <
        ∑ i ∈ Finset.range n, (x (i + 1) - x i) * (ε / (b - a)) := by
      rw [UpperSum, p517_l23, LowerSum, p517_l29, ← Finset.sum_sub_distrib]
      refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hp.1.ne')
        (fun i hi => ?_)
      have hi' := Finset.mem_range.mp hi
      rw [← mul_sub]
      exact mul_lt_mul_of_pos_left (p512_l34 hf hu hp hm hi') (sub_pos.mpr (hp.2.2.2 i hi'))
    _ = ε := by
      rw [← Finset.sum_mul, sumWidths hp, mul_comm, div_mul_cancel₀ ε (sub_pos.mpr hab).ne']

abbrev FinePartitionsHaveSmallDarbouxGap := @p513_l04

private theorem finerMesh (hp : IntervalPartition a b n x) (hq : IntervalPartition a b m y)
    (hr : PartitionRefines m y n x) (hm : MeshBelow n x δ) : MeshBelow m y δ := by
  intro j hj
  obtain ⟨i, hi, hs⟩ := refinedCellSubset hp hq hr hj
  have hl := hs (leftTags hq j hj)
  have hu := hs (rightTags hq j hj)
  exact (sub_le_sub hu.2 hl.1).trans_lt (hm i hi)

theorem p513_l05 (hab : a < b) (δ : ℕ → ℝ) (hδ : ∀ k, 0 < δ k) :
    ∃ (n : ℕ → ℕ) (x : ℕ → ℕ → ℝ), (∀ k, IntervalPartition a b (n k) (x k)) ∧
      (∀ k, PartitionRefines (n (k + 1)) (x (k + 1)) (n k) (x k)) ∧
      ∀ k, MeshBelow (n k) (x k) (δ k) := by
  let P := {p : ℕ × (ℕ → ℝ) // IntervalPartition a b p.1 p.2}
  have hstep (k : ℕ) (p : P) : ∃ q : P,
      PartitionRefines q.val.1 q.val.2 p.val.1 p.val.2 ∧ MeshBelow q.val.1 q.val.2 (δ k) := by
    obtain ⟨m, y, hy, hm⟩ := Chapter05.p344_l24 hab (hδ k)
    obtain ⟨r, z, hz, hr, hs⟩ := commonRefinement p.property hy
    exact ⟨⟨(r, z), hz⟩, hr, finerMesh hy hz hs hm⟩
  choose step hr hm using hstep
  obtain ⟨n₀, x₀, hp₀, hm₀⟩ := Chapter05.p344_l24 hab (hδ 0)
  let q : ℕ → P := Nat.rec (motive := fun _ => P) ⟨(n₀, x₀), hp₀⟩ (fun k p => step (k + 1) p)
  refine ⟨fun k => (q k).val.1, fun k => (q k).val.2, fun k => (q k).property,
    fun k => hr (k + 1) (q k), ?_⟩
  intro k
  cases k with
  | zero => exact hm₀
  | succ k => exact hm (k + 1) (q k)

abbrev RefiningPartitionsAtPrescribedMeshBounds := @p513_l05

theorem p513_l08 (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    ∃ (n : ℕ → ℕ) (x : ℕ → ℕ → ℝ), (∀ k, IntervalPartition a b (n k) (x k)) ∧
      (∀ k, PartitionRefines (n (k + 1)) (x (k + 1)) (n k) (x k)) ∧
      ∀ k : ℕ, UpperSum f (n k) (x k) - LowerSum f (n k) (x k) ∈ Ico 0 (1 / ((k : ℝ) + 1)) := by
  have h (k : ℕ) := p513_l04 hab hf (show 0 < 1 / ((k : ℝ) + 1) by positivity)
  choose δ hδ hgap using h
  obtain ⟨n, x, hp, hr, hm⟩ := p513_l05 hab δ hδ
  exact ⟨n, x, hp, hr, fun k => hgap k (n k) (x k) (hp k) (hm k)⟩

abbrev RefiningSequenceWithReciprocalGapBound := @p513_l08

theorem p513_l09 (hf : ContinuousOn f (Icc a b)) {n : ℕ → ℕ} {x : ℕ → ℕ → ℝ}
    (hp : ∀ k, IntervalPartition a b (n k) (x k))
    (hr : ∀ k, PartitionRefines (n (k + 1)) (x (k + 1)) (n k) (x k)) :
    Monotone (fun k => LowerSum f (n k) (x k)) ∧ Antitone (fun k => UpperSum f (n k) (x k)) := by
  have h (k : ℕ) := exercise_8_2_17_a (Chapter05.theorem_5_49 hf) (hp k) (hp (k + 1)) (hr k)
  exact ⟨monotone_nat_of_le_succ (fun k => (h k).1),
    antitone_nat_of_succ_le (fun k => (h k).2.2)⟩

abbrev MonotoneLowerAndAntitoneUpperSums := @p513_l09

theorem p513_l13 {u v : ℕ → ℝ} (hu : Monotone u) (hv : Antitone v)
    (hg : ∀ k : ℕ, v k - u k ∈ Ico 0 (1 / ((k : ℝ) + 1))) :
    Antitone (fun k => Icc (u k) (v k)) ∧ Tendsto (fun k => v k - u k) atTop (𝓝 0) := by
  exact ⟨fun _ _ hij => Icc_subset_Icc (hu hij) (hv hij),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (fun k => (hg k).1) (fun k => (hg k).2.le)⟩

abbrev DescendingBracketsHaveVanishingLength := @p513_l13

theorem p513_l16 {u v : ℕ → ℝ} (hu : Monotone u) (hv : Antitone v)
    (hg : ∀ k : ℕ, v k - u k ∈ Ico 0 (1 / ((k : ℝ) + 1))) :
    ∃ I : ℝ, (⋂ k, Icc (u k) (v k)) = {I} ∧ (∀ k, I ∈ Icc (u k) (v k)) ∧
      Tendsto u atTop (𝓝 I) ∧ Tendsto v atTop (𝓝 I) := by
  obtain ⟨hd, hlen⟩ := p513_l13 hu hv hg
  have hle (k : ℕ) := sub_nonneg.mp (hg k).1
  have ht : Tendsto (fun k => Metric.ediam (Icc (u k) (v k))) atTop (𝓝 0) := by
    simpa only [Real.ediam_Icc, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlen
  obtain ⟨I, he⟩ := corollary_4_25 (fun k => Icc (u k) (v k))
    (fun k => nonempty_Icc.mpr (hle k)) (fun _ => isClosed_Icc) hd ht
  have hI : ∀ k, I ∈ Icc (u k) (v k) :=
    mem_iInter.mp (he.symm.subset (mem_singleton I))
  have hlim (w : ℕ → ℝ) (hw : ∀ k, w k ∈ Icc (u k) (v k)) : Tendsto w atTop (𝓝 I) := by
    refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
    filter_upwards [hlen.eventually (gt_mem_nhds hε)] with k hk
    rw [Real.dist_eq]
    exact (absInBracket (hw k) (hI k)).trans_lt hk
  exact ⟨I, he, hI, hlim u (fun k => left_mem_Icc.mpr (hle k)),
    hlim v (fun k => right_mem_Icc.mpr (hle k))⟩

abbrev CantorPointIsCommonLimitOfBracketEndpoints := @p513_l16

theorem p513_l19 (hab : a < b) (hf : ContinuousOn f (Icc a b)) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (x t : ℕ → ℝ), IntervalPartition a b n x →
      MeshBelow n x δ → TagsOn n x t → UpperSum f n x - LowerSum f n x < ε / 2 ∧
        TaggedSum f n x t ∈ Icc (LowerSum f n x) (UpperSum f n x) := by
  obtain ⟨δ, hδ, hgap⟩ := p513_l04 hab hf (half_pos hε)
  exact ⟨δ, hδ, fun n x t hp hm ht => ⟨(hgap n x hp hm).2, (p512_l26 hf hp).2.2 t ht⟩⟩

abbrev AllFineTaggedSumsLieInShortBrackets := @p513_l19

theorem p513_l23 (hε : 0 < ε) :
    ∃ k : ℕ, 2 / ε < (k : ℝ) + 1 ∧ 1 / ((k : ℝ) + 1) < ε / 2 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  have h : 2 / ε < (k : ℝ) + 1 := hk.trans (lt_add_one _)
  refine ⟨k, h, ?_⟩
  simpa only [one_div, inv_div] using one_div_lt_one_div_of_lt (div_pos zero_lt_two hε) h

abbrev ReciprocalIndexBelowHalfTolerance := @p513_l23

theorem p513_l25 {l u l' u' s I r : ℝ} (hs : s ∈ Icc l u) (hI : I ∈ Icc l' u')
    (hl : u - l < ε / 2) (hl' : u' - l' < r) (hr : r < ε / 2)
    (hmeet : (Icc l u ∩ Icc l' u').Nonempty) :
    |s - I| < ε / 2 + r ∧ ε / 2 + r < ε := by
  obtain ⟨z, hz, hz'⟩ := hmeet
  exact ⟨(abs_sub_le s z I).trans_lt (add_lt_add
    ((absInBracket hs hz).trans_lt hl) ((absInBracket hz' hI).trans_lt hl')),
    by simpa only [add_halves] using add_lt_add_right hr (ε / 2)⟩

abbrev IntersectingShortBracketsControlDistance := @p513_l25

theorem p513_l28 (hf : ContinuousOn f (Icc a b)) (hp : IntervalPartition a b n x)
    (hq : IntervalPartition a b m y) :
    ∃ (r : ℕ) (z : ℕ → ℝ), IntervalPartition a b r z ∧ PartitionRefines r z n x ∧
      PartitionRefines r z m y ∧
      (∀ t, TagsOn r z t → TaggedSum f r z t ∈
        Icc (LowerSum f n x) (UpperSum f n x) ∩ Icc (LowerSum f m y) (UpperSum f m y)) ∧
      (Icc (LowerSum f n x) (UpperSum f n x) ∩ Icc (LowerSum f m y) (UpperSum f m y)).Nonempty := by
  obtain ⟨r, z, hz, hx, hy⟩ := commonRefinement hp hq
  have hb := Chapter05.theorem_5_49 hf
  have h₁ := exercise_8_2_17_a hb hp hz hx
  have h₂ := exercise_8_2_17_a hb hq hz hy
  have h (t : ℕ → ℝ) (ht : TagsOn r z t) : TaggedSum f r z t ∈
      Icc (LowerSum f n x) (UpperSum f n x) ∩ Icc (LowerSum f m y) (UpperSum f m y) := by
    have hs := exercise_8_2_17_d hb hz ht
    exact ⟨Icc_subset_Icc h₁.1 h₁.2.2 hs, Icc_subset_Icc h₂.1 h₂.2.2 hs⟩
  exact ⟨r, z, hz, hx, hy, h, TaggedSum f r z z, h z (leftTags hz)⟩

abbrev CommonRefinementSumsWitnessBracketIntersection := @p513_l28

private theorem integralOfSmallBrackets (hab : a < b) (hf : ContinuousOn f (Icc a b))
    {I : ℝ} (hI : ∀ k : ℕ, ∃ (m : ℕ) (y : ℕ → ℝ), IntervalPartition a b m y ∧
      I ∈ Icc (LowerSum f m y) (UpperSum f m y) ∧
      UpperSum f m y - LowerSum f m y < 1 / ((k : ℝ) + 1)) :
    HasRiemannIntegral f a b I := by
  refine ⟨hab, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, h⟩ := p513_l19 hab hf hε
  obtain ⟨k, _, hk⟩ := p513_l23 hε
  obtain ⟨m, y, hq, hi, hgap⟩ := hI k
  refine ⟨δ, hδ, fun n x t hp hm ht => ?_⟩
  obtain ⟨hl, hs⟩ := h n x t hp hm ht
  obtain ⟨_, _, _, _, _, _, hmeet⟩ := p513_l28 hf hp hq
  obtain ⟨h₁, h₂⟩ := p513_l25 hs hi hl hgap hk hmeet
  exact h₁.trans h₂

theorem p513_l12 (hab : a < b) (hf : ContinuousOn f (Icc a b)) (hp : IntervalPartition a b n x)
    (he : LowerSum f n x = UpperSum f n x) : HasRiemannIntegral f a b (LowerSum f n x) := by
  refine integralOfSmallBrackets hab hf (fun k => ⟨n, x, hp, ⟨le_rfl, he.le⟩, ?_⟩)
  rw [he, sub_self]
  positivity

abbrev CoincidentSumsGiveTheIntegral := @p513_l12

theorem theorem_8_1_nested {a b : ℝ} {f : ℝ → ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    ∃ I, HasRiemannIntegral f a b I := by
  obtain ⟨n, x, hp, hr, hg⟩ := p513_l08 hab hf
  by_cases he : ∃ k, LowerSum f (n k) (x k) = UpperSum f (n k) (x k)
  · obtain ⟨k, he⟩ := he
    exact ⟨_, p513_l12 hab hf (hp k) he⟩
  obtain ⟨hl, hu⟩ := p513_l09 hf hp hr
  obtain ⟨I, _, hI, _, _⟩ := p513_l16 hl hu hg
  exact ⟨I, integralOfSmallBrackets hab hf (fun k => ⟨n k, x k, hp k, hI k, (hg k).2⟩)⟩

abbrev ContinuousIntegralByNestedSums := @theorem_8_1_nested

end Bruckner.ElementaryRealAnalysis.Chapter08
