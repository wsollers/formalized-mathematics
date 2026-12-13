import Bruckner.ElementaryRealAnalysis.Chapter04.CompactCover
import Bruckner.ElementaryRealAnalysis.Chapter04.CountableCantor
import Bruckner.ElementaryRealAnalysis.Chapter04.PointExercises
import Bruckner.ElementaryRealAnalysis.Chapter04.TopologyCantor
import Bruckner.ElementaryRealAnalysis.Chapter06.Density
import Mathlib.Topology.GDelta.Basic

/-! ## §6.3 — Nowhere dense sets (PDF 376–378, Note 148 on PDF 415)

Intervals have positive length. In a sequence indexed by `ℕ`, position `i`
represents the book's position `i + 1`; the first `n` positions form `Iio n`.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set Chapter04

theorem p376_l09 {A : Set ℝ} (hA : Dense A) {a b : ℝ} (hab : a < b) :
    (A ∩ Ioo a b).Nonempty :=
  hA.exists_between hab

abbrev DenseSetsMeetArbitrarilySmallIntervals := @p376_l09

theorem definition_6_3 (A : Set ℝ) :
    IsNowhereDense A ↔ ∀ a b : ℝ, a < b →
      ∃ c d : ℝ, c < d ∧ Ioo c d ⊆ Ioo a b ∧ A ∩ Ioo c d = ∅ := by
  rw [IsNowhereDense, interior_eq_empty_iff_dense_compl]
  constructor
  · intro h a b hab
    obtain ⟨x, hx, hxI⟩ := h.exists_between hab
    have ho : IsOpen (Ioo a b ∩ (closure A)ᶜ) :=
      isOpen_Ioo.inter isClosed_closure.isOpen_compl
    obtain ⟨c, d, hcd, hJ⟩ := ho.exists_Ioo_subset ⟨x, hxI, hx⟩
    exact ⟨c, d, hcd, fun _ hy => (hJ hy).1,
      eq_empty_of_forall_notMem fun _ hy => (hJ hy.2).2 (subset_closure hy.1)⟩
  · intro h
    apply dense_iff_inter_open.mpr
    intro U hU hne
    obtain ⟨a, b, hab, hI⟩ := hU.exists_Ioo_subset hne
    obtain ⟨c, d, hcd, hJ, he⟩ := h a b hab
    obtain ⟨x, hx⟩ := nonempty_Ioo.mpr hcd
    have hd := (disjoint_iff_inter_eq_empty.mpr he).closure_left isOpen_Ioo
    exact ⟨x, hI (hJ hx), fun hxA => disjoint_left.mp hd hxA hx⟩

abbrev NowhereDenseByMissingSubintervals := definition_6_3

theorem p376_l15 (A : Set ℝ) :
    IsNowhereDense A ↔ ∀ a b : ℝ, a < b → ¬ Ioo a b ⊆ closure A := by
  constructor
  · intro h a b hab hI
    obtain ⟨x, hx⟩ := nonempty_Ioo.mpr hab
    have hi : x ∈ interior (closure A) := interior_maximal hI isOpen_Ioo hx
    rw [show interior (closure A) = ∅ from h] at hi
    exact hi
  · intro h
    unfold IsNowhereDense
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨a, b, hab, hI⟩ := isOpen_interior.exists_Ioo_subset
      (show (interior (closure A)).Nonempty from ⟨x, hx⟩)
    exact h a b hab (hI.trans interior_subset)

abbrev NowhereDenseByNoOpenIntervalInClosure := p376_l15

theorem exercise_6_3_4 (A : Set ℝ) :
    (IsNowhereDense A ↔ ∀ I : Set ℝ, I.OrdConnected → I.Nontrivial → ¬ I ⊆ closure A) ∧
    (IsNowhereDense A ↔ interior (closure A) = ∅) := by
  refine ⟨?_, Iff.rfl⟩
  rw [p376_l15]
  constructor
  · intro h I hI hnt hsub
    obtain ⟨a, ha, b, hb, hab⟩ := hnt.exists_lt
    exact h a b hab (Ioo_subset_Icc_self.trans ((hI.out ha hb).trans hsub))
  · intro h a b hab
    exact h _ ordConnected_Ioo (Ioo_infinite hab).nontrivial

abbrev NowhereDenseByIntervalsOrEmptyClosureInterior := exercise_6_3_4

theorem p376_l10 (A : Set ℝ) :
    IsNowhereDense A ↔ ∀ I : Set ℝ, I.OrdConnected → I.Nontrivial → ¬ DenseIn A I :=
  (exercise_6_3_4 A).1

abbrev NowhereDenseMeansDenseInNoInterval := p376_l10

theorem example_6_4_1 {A : Set ℝ} (hA : A.Finite) : IsNowhereDense A :=
  hA.isClosed.isNowhereDense_iff.mpr
    (interior_eq_empty_iff_dense_compl.mpr (hA.countable.dense_compl ℝ))

abbrev FiniteRealSetsAreNowhereDense := @example_6_4_1

theorem example_6_4_2 : IsNowhereDense CountingPoints :=
  p271_l04.1.isNowhereDense_iff.mpr example_4_2_3

abbrev CountingNumbersAreNowhereDense := example_6_4_2

theorem example_6_4_3 : IsNowhereDense ReciprocalCountingPoints := by
  have hd : derivedSet ReciprocalCountingPoints = {0} := exercise_4_2_1_a.2.1
  rw [IsNowhereDense, closure_eq_self_union_derivedSet, hd, union_singleton]
  exact exercise_4_2_1_b.1

abbrev PositiveReciprocalsAreNowhereDense := example_6_4_3

theorem p376_l23 :
    (∀ A : Set ℝ, A.Finite → A.Countable) ∧ CountingPoints.Countable ∧
      ReciprocalCountingPoints.Countable :=
  ⟨fun _ h => h.countable, countable_range _, countable_range _⟩

abbrev AllThreeNowhereDenseExamplesAreCountable := p376_l23

theorem p376_l24 : ¬ cantorSet.Countable ∧ IsNowhereDense cantorSet := by
  refine ⟨exercise_4_6_5.2, (p376_l15 _).mpr ?_⟩
  rw [isClosed_cantorSet.closure_eq]
  intro a b hab hI
  obtain ⟨x, hax, hxb⟩ := exists_between hab
  obtain ⟨y, hxy, hyb⟩ := exists_between hxb
  obtain ⟨c, d, hxc, hcd, hdy, hgap⟩ :=
    exercise_4_4_9_e x y (hI ⟨hax, hxb⟩) (hI ⟨hax.trans hxy, hyb⟩) hxy
  obtain ⟨z, hcz, hzd⟩ := exists_between hcd
  exact disjoint_left.mp hgap ⟨hcz, hzd⟩
    (hI ⟨hax.trans (hxc.trans hcz), hzd.trans (hdy.trans hyb)⟩)

abbrev CantorSetIsUncountableAndNowhereDense := p376_l24

/-- Start with the given interval at position zero. Each refinement
misses the next set and retains every earlier exclusion. -/
theorem p377_l08 (A : ℕ → Set ℝ) (hA : ∀ i, IsNowhereDense (A i))
    {a b : ℝ} (hab : a < b) :
    ∃ J : ℕ → Set ℝ, J 0 = Ioo a b ∧ Antitone J ∧
      (∀ n, ∃ c d : ℝ, c < d ∧ J n = Ioo c d) ∧
      ∀ n, (⋃ i ∈ Iio n, A i) ∩ J n = ∅ := by
  let S := {I : Set ℝ | ∃ c d : ℝ, c < d ∧ I = Ioo c d}
  have step : ∀ i (I : S), ∃ J : S, J.val ⊆ I.val ∧ A i ∩ J.val = ∅ := by
    intro i I
    obtain ⟨l, r, hlr, he⟩ := I.property
    obtain ⟨c, d, hcd, hsub, hd⟩ := (definition_6_3 _).mp (hA i) l r hlr
    exact ⟨⟨Ioo c d, c, d, hcd, rfl⟩, hsub.trans he.symm.subset, hd⟩
  let J : ℕ → S := Nat.rec (motive := fun _ => S) ⟨Ioo a b, a, b, hab, rfl⟩
    (fun i I => Classical.choose (step i I))
  have hs : ∀ i, (J (i + 1)).val ⊆ (J i).val ∧ A i ∩ (J (i + 1)).val = ∅ :=
    fun i => Classical.choose_spec (step i (J i))
  have hm : Antitone (fun n => (J n).val) := antitone_nat_of_succ_le fun i => (hs i).1
  refine ⟨fun n => (J n).val, rfl, hm, fun n => (J n).property, ?_⟩
  intro n
  apply eq_empty_of_forall_notMem
  rintro x ⟨hx, hxn⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨hin, hxi⟩ := mem_iUnion.mp hi
  exact disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr (hs i).2) hxi
    (hm (Nat.succ_le_of_lt hin) hxn)

abbrev NestedOpenIntervalsAvoidSuccessiveFinitePrefixes := @p377_l08

theorem theorem_6_5 {ι : Type*} (F : Set ι) (hF : F.Finite) (A : ι → Set ℝ)
    (hA : ∀ i ∈ F, IsNowhereDense (A i)) : IsNowhereDense (⋃ i ∈ F, A i) := by
  revert hA
  induction F, hF using Set.Finite.induction_on with
  | empty =>
    intro _
    rw [biUnion_empty]
    exact isNowhereDense_empty
  | @insert i F _ _ ih =>
    intro h
    have ht := ih fun j hj => h j (mem_insert_of_mem i hj)
    unfold IsNowhereDense at ht
    rw [biUnion_insert, IsNowhereDense, closure_union,
      interior_union_isClosed_of_interior_empty isClosed_closure ht]
    exact h i (mem_insert i F)

abbrev FiniteIndexedUnionOfNowhereDenseSets := @theorem_6_5

theorem p376_l25 (F : Set (Set ℝ)) (hF : F.Finite) (h : ∀ A ∈ F, IsNowhereDense A) :
    IsNowhereDense (⋃₀ F) := by
  rw [sUnion_eq_biUnion]
  exact theorem_6_5 F hF (fun A => A) h

abbrev FiniteFamilyOfNowhereDenseSetsHasNowhereDenseUnion := p376_l25

private theorem dense_not_nowhere {A : Set ℝ} (h : Dense A) : ¬ IsNowhereDense A := by
  intro hA
  exact (p376_l15 _).mp hA 0 1 zero_lt_one (fun x _ => h x)

/-- The finite upper bound printed in Note 148 cannot exhaust the rationals. -/
theorem note_148_obstruction (q : ℕ → ℚ) (n : ℕ) :
    IsNowhereDense (⋃ i ∈ Iio n, {(q i : ℝ)}) ∧
      (⋃ i ∈ Iio n, {(q i : ℝ)}) ≠ RationalPoints := by
  have h := theorem_6_5 (Iio n) (finite_lt_nat n) (fun i => {(q i : ℝ)})
    (fun _ _ => example_6_4_1 (finite_singleton _))
  refine ⟨h, fun he => ?_⟩
  rw [he] at h
  exact dense_not_nowhere Chapter01.theorem_1_15 h

abbrev NoFinitePrefixOfRationalSingletonsSuffices := note_148_obstruction

theorem note_148_corrected (q : ℕ → ℚ) (hq : Function.Surjective q) :
    (∀ i, IsNowhereDense ({(q i : ℝ)} : Set ℝ)) ∧
      (⋃ i, {(q i : ℝ)}) = RationalPoints ∧
      Dense (⋃ i, {(q i : ℝ)}) ∧ ¬ IsNowhereDense (⋃ i, {(q i : ℝ)}) := by
  have he : (⋃ i, {(q i : ℝ)}) = RationalPoints := by
    rw [iUnion_singleton_eq_range]
    apply Subset.antisymm
    · rintro _ ⟨i, rfl⟩
      exact ⟨q i, rfl⟩
    · rintro _ ⟨r, rfl⟩
      obtain ⟨i, rfl⟩ := hq r
      exact ⟨i, rfl⟩
  have hd : Dense (⋃ i, {(q i : ℝ)}) := by
    rw [he]
    exact Chapter01.theorem_1_15
  exact ⟨fun _ => example_6_4_1 (finite_singleton _), he, hd, dense_not_nowhere hd⟩

abbrev RationalSingletonsHaveDenseCountableUnion := note_148_corrected

theorem exercise_6_3_1 :
    ∃ A : ℕ → Set ℝ, (∀ i, IsNowhereDense (A i)) ∧ ¬ IsNowhereDense (⋃ i, A i) := by
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  obtain ⟨hs, _, _, hu⟩ := note_148_corrected q hq
  exact ⟨fun i => {(q i : ℝ)}, hs, hu⟩

abbrev SequenceOfNowhereDenseSetsWithNonNowhereDenseUnion := exercise_6_3_1

theorem p376_l26 :
    ∃ F : Set (Set ℝ), F.Countable ∧ (∀ A ∈ F, IsNowhereDense A) ∧
      ¬ IsNowhereDense (⋃₀ F) := by
  obtain ⟨A, hs, hu⟩ := exercise_6_3_1
  refine ⟨range A, countable_range A, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hs i
  · rwa [sUnion_range]

abbrev CountableUnionsNeedNotBeNowhereDense := p376_l26

end Bruckner.ElementaryRealAnalysis.Chapter06
