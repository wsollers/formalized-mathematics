import Bruckner.ElementaryRealAnalysis.Chapter04.CompactSequences
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Topology.Instances.Irrational

/-! Exercises 4.5.1–8. For the direct cover arguments the interval and finite
subfamily conditions are written out, without converting to compactness. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter04

open Set Filter
open scoped Topology

noncomputable section

theorem note_4_5_1 :
    ∃ f : ℝ → ℝ, (∀ x, Irrational x → f x = 0) ∧ ∀ q : ℚ, f q = (q.den : ℝ) := by
  classical
  let f : ℝ → ℝ := fun x =>
    if h : ∃ q : ℚ, (q : ℝ) = x then (h.choose.den : ℝ) else 0
  refine ⟨f, ?_, fun q => ?_⟩
  · intro x hx
    have h : ¬ ∃ q : ℚ, (q : ℝ) = x := hx
    simp only [f, dif_neg h]
  have h : ∃ r : ℚ, (r : ℝ) = q := ⟨q, rfl⟩
  have heq : h.choose = q := Rat.cast_injective h.choose_spec
  simp only [f, dif_pos h, heq]

abbrev DenominatorFunctionOfNoteSeventyEight := note_4_5_1

theorem exercise_4_5_1 :
    ∃ f : ℝ → ℝ, ∀ x δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ t ∈ Ioo (x - δ) (x + δ), M < |f t| := by
  obtain ⟨f, _, hf⟩ := note_4_5_1
  refine ⟨f, fun x δ hδ M => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt M
  obtain ⟨y, hy, hxy, hyx⟩ :=
    exists_irrational_btwn (show x - δ < x + δ by linarith)
  have hsep : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ q : ℚ, q.den ≤ n → ε ≤ dist y q :=
    (hy.eventually_forall_le_dist_cast_rat_of_den_le n).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hε, hq⟩ := (eventually_mem_nhdsWithin.and hsep).exists
  obtain ⟨q, hyq, hq'⟩ := exists_rat_btwn
    (lt_min hyx (lt_add_of_pos_right y (show 0 < ε from hε)))
  have hden : n < q.den := by
    by_contra! hle
    have hd := hq q hle
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hyq)] at hd
    linarith [(lt_min_iff.mp hq').2]
  refine ⟨q, ⟨hxy.trans hyq, (lt_min_iff.mp hq').1⟩, ?_⟩
  rw [hf, abs_of_nonneg (Nat.cast_nonneg _)]
  exact hn.trans (Nat.cast_lt.mpr hden)

abbrev NowhereLocallyBoundedRealFunction := exercise_4_5_1

theorem exercise_4_5_2 : ¬ IsSeqCompact (Ici (0 : ℝ)) := by
  intro h
  let u := fun n : ℕ => (n : ℝ) + 1
  have hu : ∀ n, u n ∈ Ici 0 := fun n => mem_Ici.mpr (add_nonneg (Nat.cast_nonneg n) zero_le_one)
  obtain ⟨z, _, φ, hφ, ht⟩ := @h u hu
  have htop : Tendsto u atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop (R := ℝ))
  exact not_tendsto_nhds_of_tendsto_atTop (htop.comp hφ.tendsto_atTop) z ht

abbrev PositiveIntegersRefuteHalfLineSubsequenceProperty := exercise_4_5_2

theorem exercise_4_5_3 :
    ∃ C : Set (Set ℝ), (∀ U ∈ C, IsOpen U ∧ U.OrdConnected ∧ U.Nonempty) ∧
      Ici 0 ⊆ ⋃₀ C ∧ ¬ ∃ D ⊆ C, D.Finite ∧ Ici 0 ⊆ ⋃₀ D := by
  let C := {U : Set ℝ | ∃ b : ℝ, 0 ≤ b ∧ U = Ioo (-1) (b + 1)}
  refine ⟨C, ?_, ?_, ?_⟩
  · rintro U ⟨b, hb, rfl⟩
    exact ⟨isOpen_Ioo, ordConnected_Ioo, nonempty_Ioo.mpr (by linarith)⟩
  · intro x hx
    refine mem_sUnion.mpr ⟨Ioo (-1) (x + 1), ⟨x, hx, rfl⟩, ?_⟩
    exact ⟨lt_of_lt_of_le neg_one_lt_zero hx, lt_add_one x⟩
  · rintro ⟨D, hD, hfin, hcover⟩
    have hb : Bornology.IsBounded (⋃₀ D) := by
      refine (Bornology.isBounded_sUnion hfin).mpr ?_
      intro U hU
      obtain ⟨b, _, rfl⟩ := hD hU
      exact Metric.isBounded_Ioo _ _
    exact not_bddAbove_Ici 0 (hb.subset hcover).bddAbove

abbrev HalfLineIntervalCoverWithoutFiniteSubcover := exercise_4_5_3

theorem exercise_4_5_4 :
    ∃ C : Set (Set ℝ), (∀ U ∈ C, IsOpen U ∧ U.OrdConnected ∧ U.Nonempty) ∧
      Icc 0 1 ∩ RationalPoints ⊆ ⋃₀ C ∧
      ¬ ∃ D ⊆ C, D.Finite ∧ Icc 0 1 ∩ RationalPoints ⊆ ⋃₀ D := by
  obtain ⟨z, hz, hz0, hz1⟩ := exists_irrational_btwn (zero_lt_one : (0 : ℝ) < 1)
  let C := {U : Set ℝ | (∃ a b : ℝ, a < b ∧ U = Ioo a b) ∧ z ∉ closure U}
  refine ⟨C, ?_, ?_, ?_⟩
  · rintro U ⟨⟨a, b, hab, rfl⟩, _⟩
    exact ⟨isOpen_Ioo, ordConnected_Ioo, nonempty_Ioo.mpr hab⟩
  · intro x hx
    have hne : x ≠ z := fun h => hz (h ▸ hx.2)
    have hx0 := hx.1.1
    have hx1 := hx.1.2
    rcases lt_or_gt_of_ne hne with hl | hr
    · have h : -1 < (x + z) / 2 := by linarith
      refine mem_sUnion.mpr ⟨Ioo (-1) ((x + z) / 2), ⟨⟨_, _, h, rfl⟩, ?_⟩,
        ⟨by linarith, by linarith⟩⟩
      rw [closure_Ioo h.ne]
      exact fun hmem => (show (x + z) / 2 < z by linarith).not_ge hmem.2
    · have h : (x + z) / 2 < 2 := by linarith
      refine mem_sUnion.mpr ⟨Ioo ((x + z) / 2) 2, ⟨⟨_, _, h, rfl⟩, ?_⟩,
        ⟨by linarith, by linarith⟩⟩
      rw [closure_Ioo h.ne]
      exact fun hmem => (show z < (x + z) / 2 by linarith).not_ge hmem.1
  · rintro ⟨D, hD, hfin, hcover⟩
    have hcl : z ∈ closure (Icc 0 1 ∩ RationalPoints) := by
      refine Metric.mem_closure_iff.mpr fun ε hε => ?_
      obtain ⟨q, hq, hqz⟩ := exists_rat_btwn (max_lt hz0 (sub_lt_self z hε))
      refine ⟨q, ⟨⟨(max_lt_iff.mp hq).1.le, (hqz.trans hz1).le⟩, ⟨q, rfl⟩⟩, ?_⟩
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hqz)]
      linarith [(max_lt_iff.mp hq).2]
    have hsub : Icc 0 1 ∩ RationalPoints ⊆ ⋃ U ∈ D, closure U := by
      intro x hx
      obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp (hcover hx)
      exact mem_iUnion₂.mpr ⟨U, hU, subset_closure hxU⟩
    have hclosed : IsClosed (⋃ U ∈ D, closure U) :=
      hfin.isClosed_biUnion (fun _ _ => isClosed_closure)
    obtain ⟨U, hU, hzU⟩ := mem_iUnion₂.mp (closure_minimal hsub hclosed hcl)
    exact (hD hU).2 hzU

abbrev RationalUnitIntervalCoverAvoidingIrrationalLimit := exercise_4_5_4

theorem exercise_4_5_5_i_union {E F : Set ℝ} (hE : IsCompact E) (hF : IsCompact F) :
    IsCompact (E ∪ F) := by
  exact hE.union hF

abbrev UnionOfTwoCompactRealSets := @exercise_4_5_5_i_union

theorem exercise_4_5_5_ii_union {ι : Type*} [Finite ι] (E : ι → Set ℝ)
    (hE : ∀ i, IsCompact (E i)) : IsCompact (⋃ i, E i) := by
  exact isCompact_iUnion hE

abbrev FiniteUnionOfCompactRealSets := @exercise_4_5_5_ii_union

theorem exercise_4_5_5_iii_union :
    ∃ E : ℕ → Set ℝ, (∀ n, IsCompact (E n)) ∧ ¬ IsCompact (⋃ n, E n) := by
  refine ⟨fun n => {(n : ℝ) + 1}, fun _ => isCompact_singleton, fun h => ?_⟩
  obtain ⟨M, hM⟩ := h.isBounded.bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hle : (n : ℝ) + 1 ≤ M := hM (mem_iUnion.mpr ⟨n, rfl⟩)
  linarith

abbrev CountableUnionOfCompactRealSetsCanEscape := exercise_4_5_5_iii_union

theorem exercise_4_5_5_i_inter {E F : Set ℝ} (hE : IsCompact E) (hF : IsCompact F) :
    IsCompact (E ∩ F) := by
  exact hE.inter hF

abbrev IntersectionOfTwoCompactRealSets := @exercise_4_5_5_i_inter

theorem note_4_5_5_closed {E F : Set ℝ} (hE : IsCompact E) (hF : IsClosed F) (h : F ⊆ E) :
    IsCompact F := by
  exact hE.of_isClosed_subset hF h

abbrev ClosedSubsetOfCompactRealSet := @note_4_5_5_closed

theorem note_4_5_5_finite {E : Set ℝ} (h : E.Finite) : IsCompact E := by
  exact h.isCompact

abbrev FiniteRealSetsAreCompact := @note_4_5_5_finite

theorem note_4_5_5_nonempty {ι : Type*} [Nonempty ι] (E : ι → Set ℝ)
    (h : ∀ i, IsCompact (E i)) : IsCompact (⋂ i, E i) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact note_4_5_5_closed (h i) (isClosed_iInter fun j => (h j).isClosed) (iInter_subset E i)

abbrev NonemptyFamilyIntersectionOfCompactRealSets := @note_4_5_5_nonempty

theorem note_4_5_5_empty :
    (∀ E ∈ (∅ : Set (Set ℝ)), IsCompact E) ∧ ¬ IsCompact (⋂₀ (∅ : Set (Set ℝ))) := by
  refine ⟨by simp, ?_⟩
  rw [sInter_empty]
  exact fun h => not_bddAbove_univ h.isBounded.bddAbove

abbrev EmptyFamilyOfCompactSetsIntersectsInTheRealLine := note_4_5_5_empty

theorem exercise_4_5_5_ii_inter {ι : Type*} [Finite ι] [Nonempty ι] (E : ι → Set ℝ)
    (h : ∀ i, IsCompact (E i)) : IsCompact (⋂ i, E i) := by
  exact note_4_5_5_nonempty E h

abbrev NonemptyFiniteIntersectionOfCompactRealSets := @exercise_4_5_5_ii_inter

theorem exercise_4_5_5_iii_inter (E : ℕ → Set ℝ) (h : ∀ n, IsCompact (E n)) :
    IsCompact (⋂ n, E n) := by
  exact note_4_5_5_nonempty E h

abbrev CountableSequenceIntersectionOfCompactRealSets := exercise_4_5_5_iii_inter

theorem exercise_4_5_6 {E F : Set ℝ} (hE : IsSeqCompact E) (hF : IsSeqCompact F) :
    IsSeqCompact (E ∪ F) := by
  intro u hu
  by_cases h : ∃ᶠ n in atTop, u n ∈ E
  · obtain ⟨z, hz, hs⟩ := hE.subseq_of_frequently_in h
    exact ⟨z, Or.inl hz, hs⟩
  · have h' : ∀ᶠ n in atTop, u n ∈ F :=
      (not_frequently.mp h).mono fun n hn => Or.resolve_left (hu n) hn
    obtain ⟨z, hz, hs⟩ := hF.subseq_of_frequently_in h'.frequently
    exact ⟨z, Or.inr hz, hs⟩

abbrev SubsequencePropertyPreservedByPairUnion := @exercise_4_5_6

theorem exercise_4_5_7 {E F : Set ℝ}
    (hE : ∀ C : Set (Set ℝ), (∀ U ∈ C, IsOpen U ∧ U.OrdConnected ∧ U.Nonempty) →
      E ⊆ ⋃₀ C → ∃ D ⊆ C, D.Finite ∧ E ⊆ ⋃₀ D)
    (hF : ∀ C : Set (Set ℝ), (∀ U ∈ C, IsOpen U ∧ U.OrdConnected ∧ U.Nonempty) →
      F ⊆ ⋃₀ C → ∃ D ⊆ C, D.Finite ∧ F ⊆ ⋃₀ D) :
    ∀ C : Set (Set ℝ), (∀ U ∈ C, IsOpen U ∧ U.OrdConnected ∧ U.Nonempty) →
      E ∪ F ⊆ ⋃₀ C → ∃ D ⊆ C, D.Finite ∧ E ∪ F ⊆ ⋃₀ D := by
  intro C hC h
  obtain ⟨A, hA, ha, hEA⟩ := hE C hC (subset_union_left.trans h)
  obtain ⟨B, hB, hb, hFB⟩ := hF C hC (subset_union_right.trans h)
  refine ⟨A ∪ B, union_subset hA hB, ha.union hb, ?_⟩
  rw [sUnion_union]
  exact union_subset_union hEA hFB

abbrev PairUnionByCombiningFiniteIntervalSubcovers := @exercise_4_5_7

theorem note_4_5_8 {U : Set ℝ} (hU : IsOpen U) {x : ℝ} (hx : x ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo (0 : ℝ) δ, Ioo (x - t) (x + t) ⊆ U := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  refine ⟨δ, hδ, fun t ht => ?_⟩
  rw [← Real.ball_eq_Ioo]
  exact (Metric.ball_subset_ball ht.2.le).trans hsub

abbrev OpenCoverMemberStillContainsCenteredIntervals := @note_4_5_8

theorem exercise_4_5_8 (E : Set ℝ) :
    IsClosed E ∧ Bornology.IsBounded E ↔
      ∀ {ι : Type} (U : ι → Set ℝ), (∀ i, IsOpen (U i)) → E ⊆ ⋃ i, U i →
        ∃ D : Finset ι, E ⊆ ⋃ i ∈ D, U i := by
  exact Metric.isCompact_iff_isClosed_bounded.symm.trans isCompact_iff_finite_subcover

abbrev HeineBorelForArbitraryOpenSetCovers := exercise_4_5_8

end

end Bruckner.ElementaryRealAnalysis.Chapter04
