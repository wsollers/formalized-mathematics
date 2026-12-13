import Bruckner.ElementaryRealAnalysis.Chapter04.LocalBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.UpperLower.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Monotone

/-! §§4.5.1–2. In an arbitrary sequence, index `0` names the book's first term.
For explicit formulas the counting number at index `n` is `n + 1`. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter04

open Set Filter
open scoped Topology ENNReal

noncomputable section

theorem p264_l06 {E : Set ℝ} {u : ℕ → ℝ} (hb : Bornology.IsBounded E) (hu : ∀ n, u n ∈ E) :
    Bornology.IsBounded (range u) ∧
      ∃ z : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 z) := by
  have hs := hb.isCompact_closure.isSeqCompact
  obtain ⟨z, _, h⟩ := @hs u (fun n => subset_closure (hu n))
  exact ⟨hb.subset (range_subset_iff.mpr hu), z, h⟩

abbrev BoundedSetSuppliesConvergentSubsequence := @p264_l06

theorem p264_l07 {E : Set ℝ} {u : ℕ → ℝ} {z : ℝ} (hu : ∀ n, u n ∈ E)
    (hz : Tendsto u atTop (𝓝 z)) :
    (∀ᶠ n in atTop, u n = z) ∨ z ∈ derivedSet E := by
  by_cases h : z ∈ derivedSet E
  · exact Or.inr h
  left
  rw [mem_derivedSet, accPt_iff_frequently, not_frequently] at h
  exact (hz.eventually h).mono fun n hn => by
    by_contra hne
    exact hn ⟨hne, hu n⟩

abbrev LimitIsEventualValueOrAccumulationPoint := @p264_l07

theorem p264_l11 {E : Set ℝ} (hE : ¬ Bornology.IsBounded E) :
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ E) ∧ (Tendsto u atTop atTop ∨ Tendsto u atTop atBot) ∧
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : ℝ, ¬ Tendsto (u ∘ φ) atTop (𝓝 z) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  by_cases h : BddAbove E
  · have hl : ¬ BddBelow E := fun hl => hE (hl.isBounded h)
    choose u hu hlt using fun n : ℕ => not_bddBelow_iff.mp hl (-(n : ℝ))
    have ht : Tendsto u atTop atBot := by
      refine tendsto_atBot.2 fun b => ?_
      filter_upwards [hnat.eventually_gt_atTop (-b)] with n hn
      linarith [hlt n]
    exact ⟨u, hu, Or.inr ht, fun φ hφ =>
      not_tendsto_nhds_of_tendsto_atBot (ht.comp hφ.tendsto_atTop)⟩
  · choose u hu hgt using fun n : ℕ => not_bddAbove_iff.mp h (n : ℝ)
    have ht : Tendsto u atTop atTop := tendsto_atTop_mono (fun n => (hgt n).le) hnat
    exact ⟨u, hu, Or.inl ht, fun φ hφ =>
      not_tendsto_nhds_of_tendsto_atTop (ht.comp hφ.tendsto_atTop)⟩

abbrev UnboundedSetHasEscapingSequence := @p264_l11

theorem p264_l14 {E : Set ℝ} (hE : ¬ IsClosed E) :
    ∃ z ∈ derivedSet E, z ∉ E ∧ ∃ u : ℕ → ℝ, (∀ n, u n ∈ E) ∧
      Tendsto u atTop (𝓝 z) ∧ ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (u ∘ φ) atTop (𝓝 z) := by
  obtain ⟨z, hz, hnot⟩ := not_subset.mp (mt (isClosed_iff_derivedSet_subset E).mpr hE)
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp (derivedSet_subset_closure E hz)
  exact ⟨z, hz, hnot, u, hu, ht, fun φ hφ => ht.comp hφ.tendsto_atTop⟩

abbrev NonclosedSetHasMissingSubsequenceLimit := @p264_l14

theorem theorem_4_21 (E : Set ℝ) :
    IsClosed E ∧ Bornology.IsBounded E ↔ IsSeqCompact E := by
  exact Metric.isCompact_iff_isClosed_bounded.symm.trans isCompact_iff_isSeqCompact

abbrev BolzanoWeierstrassProperty := theorem_4_21

theorem corollary_4_22 (E : Set ℝ) :
    IsClosed E ∧ Bornology.IsBounded E ↔
      ∀ F ⊆ E, F.Infinite → ∃ z ∈ E, z ∈ derivedSet F := by
  rw [theorem_4_21, ← isCountablyCompact_iff_isSeqCompact]
  exact isCountablyCompact_iff_infinite_subset_has_accPt

abbrev CompactByAccumulationOfInfiniteSubsets := corollary_4_22

theorem p264_l27 {f : ℝ → ℝ} {E : Set ℝ} (h : ¬ GloballyBoundedOn f E) :
    ∃ u : ℕ → ℝ, ∀ n, u n ∈ E ∧ (n : ℝ) + 1 < |f (u n)| := by
  have hlarge (n : ℕ) : ∃ t ∈ E, (n : ℝ) + 1 < |f t| := by
    by_contra! hn
    exact h ⟨(n : ℝ) + 1, hn⟩
  choose u hu hgt using hlarge
  exact ⟨u, fun n => ⟨hu n, hgt n⟩⟩

abbrev ChoosePointsExceedingCountingBounds := @p264_l27

theorem p264_l22 {f : ℝ → ℝ} {E : Set ℝ} (hc : IsClosed E)
    (hb : Bornology.IsBounded E) (hf : LocallyBoundedOn f E) : GloballyBoundedOn f E := by
  by_contra h
  obtain ⟨u, hu⟩ := p264_l27 h
  have hs := (theorem_4_21 E).mp ⟨hc, hb⟩
  obtain ⟨z, hz, φ, hφ, ht⟩ := @hs u (fun n => (hu n).1)
  obtain ⟨δ, hδ, M, hM⟩ := hf z hz
  have hnear : ∀ᶠ k in atTop, u (φ k) ∈ Ioo (z - δ) (z + δ) :=
    ht.eventually (Ioo_mem_nhds (sub_lt_self z hδ) (lt_add_of_pos_right z hδ))
  have hlarge : Tendsto (fun k => (φ k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  obtain ⟨k, hk, hk'⟩ := (hnear.and (hlarge.eventually_gt_atTop M)).exists
  have hle := hM (u (φ k)) ⟨(hu (φ k)).1, hk⟩
  linarith [(hu (φ k)).2]

abbrev LocalBoundsGlobalBySubsequences := @p264_l22

abbrev p265_l17 (E : ℕ → Set ℝ) : Prop := Antitone E
abbrev DescendingSequenceOfRealSets := p265_l17

theorem example_4_23_intervals :
    let E := fun n : ℕ => Ioo (0 : ℝ) (1 / ((n : ℝ) + 1))
    StrictAnti E ∧ (∀ n, (E n).Nonempty ∧ Bornology.IsBounded (E n) ∧ ¬ IsClosed (E n)) ∧
      (⋂ n, E n) = ∅ := by
  intro E
  refine ⟨?_, ?_, eq_empty_iff_forall_notMem.mpr ?_⟩
  · intro n m hnm
    have hlt : 1 / ((m : ℝ) + 1) < 1 / ((n : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity)
        (by linarith [show (n : ℝ) < m from Nat.cast_lt.mpr hnm])
    refine ⟨Ioo_subset_Ioo le_rfl hlt.le, fun h => ?_⟩
    have hx : 1 / ((m : ℝ) + 1) ∈ E n := ⟨by positivity, hlt⟩
    exact (lt_irrefl _ (h hx).2)
  · intro n
    have h : 0 < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨nonempty_Ioo.mpr h, Metric.isBounded_Ioo _ _, fun hc =>
      h.not_ge (isClosed_Ioo_iff.mp hc)⟩
  · intro x hx
    have hx' := mem_iInter.mp hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hx' 0).1
    exact hn.not_ge (hx' n).2.le

abbrev ShrinkingOpenIntervalsMissTheirEndpoint := example_4_23_intervals

theorem example_4_23_rays :
    let F := fun n : ℕ => Ici ((n : ℝ) + 1)
    StrictAnti F ∧ (∀ n, (F n).Nonempty ∧ IsClosed (F n) ∧ ¬ Bornology.IsBounded (F n)) ∧
      (⋂ n, F n) = ∅ := by
  intro F
  refine ⟨?_, ?_, eq_empty_iff_forall_notMem.mpr ?_⟩
  · intro n m hnm
    have hlt : (n : ℝ) + 1 < (m : ℝ) + 1 := by
      linarith [show (n : ℝ) < m from Nat.cast_lt.mpr hnm]
    exact ⟨Ici_subset_Ici.mpr hlt.le, fun h => hlt.not_ge (h (mem_Ici.mpr le_rfl))⟩
  · exact fun n => ⟨nonempty_Ici, isClosed_Ici, fun hb => not_bddAbove_Ici _ hb.bddAbove⟩
  · intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt x
    have h : (n : ℝ) + 1 ≤ x := mem_iInter.mp hx n
    linarith

abbrev RecedingClosedRaysHaveEmptyIntersection := example_4_23_rays

theorem theorem_4_24 (E : ℕ → Set ℝ) (hne : ∀ n, (E n).Nonempty)
    (hc : ∀ n, IsClosed (E n)) (hb : ∀ n, Bornology.IsBounded (E n)) (hd : Antitone E) :
    (⋂ n, E n).Nonempty := by
  exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed E
    (fun n => hd (Nat.le_succ n)) hne
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hc 0, hb 0⟩) hc

abbrev DescendingCompactSetsMeet := theorem_4_24

theorem p266_l11 {E : ℕ → Set ℝ} {u : ℕ → ℝ} (hu : ∀ n, u n ∈ E n)
    (hc : ∀ n, IsClosed (E n)) (hb : Bornology.IsBounded (E 0)) (hd : Antitone E) :
    ∃ z ∈ ⋂ n, E n, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 z) := by
  have hs := (theorem_4_21 (E 0)).mp ⟨hc 0, hb⟩
  obtain ⟨z, _, φ, hφ, ht⟩ := @hs u (fun n => hd (Nat.zero_le n) (hu n))
  refine ⟨z, mem_iInter.mpr fun m => (hc m).mem_of_tendsto ht ?_, φ, hφ, ht⟩
  filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop m] with k hk
  exact hd hk (hu (φ k))

abbrev SubsequenceOfNestedSelectionsConvergesInIntersection := @p266_l11

theorem p266_l29 {E : Set ℝ} (hne : E.Nonempty) (hc : IsClosed E)
    (hb : Bornology.IsBounded E) :
    IsGreatest E (sSup E) ∧ IsLeast E (sInf E) ∧ Metric.diam E = sSup E - sInf E := by
  exact ⟨hc.isGreatest_csSup hne hb.bddAbove, hc.isLeast_csInf hne hb.bddBelow,
    Real.diam_eq hb⟩

abbrev CompactDiameterAsDifferenceOfExtrema := @p266_l29

-- `Metric.diam` alone would assign zero to unbounded initial terms.
theorem p266_l31 {E : ℕ → Set ℝ} (h : Tendsto (fun n => Metric.ediam (E n)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, Bornology.IsBounded (E n) := by
  filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ⊤ from ENNReal.zero_lt_top))]
    with n hn
  exact Metric.isBounded_iff_ediam_ne_top.mpr (ne_of_lt hn)

abbrev VanishingExtendedDiametersEventuallyBounded := @p266_l31

theorem corollary_4_25 (E : ℕ → Set ℝ) (hne : ∀ n, (E n).Nonempty)
    (hc : ∀ n, IsClosed (E n)) (hd : Antitone E)
    (h : Tendsto (fun n => Metric.ediam (E n)) atTop (𝓝 0)) :
    ∃ z : ℝ, (⋂ n, E n) = {z} := by
  obtain ⟨N, hN⟩ := (p266_l31 h).exists
  obtain ⟨z, hz⟩ := theorem_4_24 (fun n => E (N + n)) (fun _ => hne _) (fun _ => hc _)
    (fun n => hN.subset (hd (Nat.le_add_right N n)))
    (fun i j hij => hd (show N + i ≤ N + j by omega))
  have hz' : z ∈ ⋂ n, E n := mem_iInter.mpr fun n =>
    hd (show n ≤ N + n by omega) (mem_iInter.mp hz n)
  have hzero : Metric.ediam (⋂ n, E n) = 0 :=
    le_antisymm (ge_of_tendsto' h fun n => Metric.ediam_mono (iInter_subset E n)) bot_le
  exact ⟨z, Subset.antisymm
    (fun _ hx => mem_singleton_iff.mpr (Metric.ediam_eq_zero_iff.mp hzero hx hz'))
    (singleton_subset_iff.mpr hz')⟩

abbrev CantorIntersectionTheorem := corollary_4_25

-- The initial enclosing interval is step zero, before any bisections.
theorem p267_l13 {P : ℝ → ℝ → Prop} {a b : ℝ} (hab : a ≤ b) (hp : P a b)
    (hsplit : ∀ c d, c ≤ d → P c d → P c ((c + d) / 2) ∨ P ((c + d) / 2) d) :
    ∃ u v : ℕ → ℝ, u 0 = a ∧ v 0 = b ∧ Antitone (fun n => Icc (u n) (v n)) ∧
      ∀ n, P (u n) (v n) ∧ v n - u n = (b - a) / 2 ^ n := by
  let S := {p : ℝ × ℝ // p.1 ≤ p.2 ∧ P p.1 p.2}
  have hstep (p : S) : ∃ q : S, Icc q.val.1 q.val.2 ⊆ Icc p.val.1 p.val.2 ∧
      q.val.2 - q.val.1 = (p.val.2 - p.val.1) / 2 := by
    rcases p with ⟨⟨c, d⟩, hcd, h⟩
    change c ≤ d at hcd
    rcases hsplit c d hcd h with hl | hr
    · refine ⟨⟨(c, (c + d) / 2), ?_, hl⟩, ?_, ?_⟩
      · change c ≤ (c + d) / 2
        linarith
      · exact Icc_subset_Icc le_rfl (show (c + d) / 2 ≤ d by linarith)
      · change (c + d) / 2 - c = (d - c) / 2
        linarith
    · refine ⟨⟨((c + d) / 2, d), ?_, hr⟩, ?_, ?_⟩
      · change (c + d) / 2 ≤ d
        linarith
      · exact Icc_subset_Icc (show c ≤ (c + d) / 2 by linarith) le_rfl
      · change d - (c + d) / 2 = (d - c) / 2
        linarith
  choose step hsub hlen using hstep
  let I : ℕ → S := Nat.rec (motive := fun _ => S) ⟨(a, b), hab, hp⟩ (fun _ p => step p)
  refine ⟨fun n => (I n).val.1, fun n => (I n).val.2, rfl, rfl,
    antitone_nat_of_succ_le (fun n => hsub (I n)), fun n => ⟨(I n).property.2, ?_⟩⟩
  change (I n).val.2 - (I n).val.1 = (b - a) / 2 ^ n
  induction n with
  | zero => simpa only [pow_zero, div_one] using (rfl : b - a = b - a)
  | succ n ih =>
    exact (hlen (I n)).trans (by rw [ih, div_div, pow_succ])

abbrev PersistentPropertyUnderRepeatedBisection := @p267_l13

theorem p267_l21 {E : Set ℝ} (hc : IsClosed E) {u v : ℕ → ℝ}
    (hd : Antitone (fun n => Icc (u n) (v n)))
    (hne : ∀ n, (E ∩ Icc (u n) (v n)).Nonempty)
    (hlen : Tendsto (fun n => v n - u n) atTop (𝓝 0)) :
    ∃ z : ℝ, (⋂ n, E ∩ Icc (u n) (v n)) = {z} := by
  apply corollary_4_25 _ hne (fun _ => hc.inter isClosed_Icc)
    (fun _ _ hij => inter_subset_inter_right E (hd hij))
  have ht : Tendsto (fun n => Metric.ediam (Icc (u n) (v n))) atTop (𝓝 0) := by
    simpa only [Real.ediam_Icc, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlen
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) (fun _ => Metric.ediam_mono inter_subset_right)

abbrev ShrinkingIntervalsMeetClosedSetInOneCommonPoint := @p267_l21

theorem p267_l06 {f : ℝ → ℝ} {E : Set ℝ} (hc : IsClosed E)
    (hb : Bornology.IsBounded E) (hf : LocallyBoundedOn f E) : GloballyBoundedOn f E := by
  by_contra hun
  let P := fun c d : ℝ => ¬ GloballyBoundedOn f (E ∩ Icc c d)
  have hne {c d : ℝ} (h : P c d) : (E ∩ Icc c d).Nonempty := by
    by_contra hempty
    exact h ⟨0, fun t ht => (hempty ⟨t, ht⟩).elim⟩
  have hstart : P (sInf E) (sSup E) := by
    rintro ⟨M, hM⟩
    exact hun ⟨M, fun t ht => hM t ⟨ht, hb.subset_Icc_sInf_sSup ht⟩⟩
  obtain ⟨x, _, hx⟩ := hne hstart
  have hsplit (c d : ℝ) (_ : c ≤ d) (h : P c d) :
      P c ((c + d) / 2) ∨ P ((c + d) / 2) d := by
    by_cases hl : P c ((c + d) / 2)
    · exact Or.inl hl
    right
    intro hr
    obtain ⟨M, hM⟩ := not_not.mp hl
    obtain ⟨N, hN⟩ := hr
    apply h
    refine ⟨max M N, fun t ht => ?_⟩
    rcases le_total t ((c + d) / 2) with hleft | hright
    · exact (hM t ⟨ht.1, ht.2.1, hleft⟩).trans (le_max_left _ _)
    · exact (hN t ⟨ht.1, hright, ht.2.2⟩).trans (le_max_right _ _)
  obtain ⟨u, v, _, _, hd, hp⟩ := p267_l13 (P := P) (hx.1.trans hx.2) hstart hsplit
  have ht : Tendsto (fun n => v n - u n) atTop (𝓝 0) := by
    simp only [(fun n => (hp n).2)]
    exact (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).const_div_atTop _
  obtain ⟨z, hz⟩ := p267_l21 (u := u) (v := v) hc hd (fun n => hne (hp n).1) ht
  have hz' : ∀ n, z ∈ E ∩ Icc (u n) (v n) :=
    mem_iInter.mp (show z ∈ ⋂ n, E ∩ Icc (u n) (v n) by rw [hz]; exact mem_singleton z)
  obtain ⟨δ, hδ, M, hM⟩ := hf z (hz' 0).1
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  have hsub : Icc (u n) (v n) ⊆ Ioo (z - δ) (z + δ) :=
    Icc_subset_Ioo (by linarith [(hz' n).2.2]) (by linarith [(hz' n).2.1])
  exact (hp n).1 ⟨M, fun t ht => hM t ⟨ht.1, hsub ht.2⟩⟩

abbrev LocalBoundsGlobalByCantorBisection := @p267_l06

end

end Bruckner.ElementaryRealAnalysis.Chapter04
