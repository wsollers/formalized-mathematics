import Bruckner.ElementaryRealAnalysis.Chapter06.CategoryStrategies

/-! §6.4 and §6.4.2. Sequences start at index zero. The equality in Definition
6.8(1) is stronger in form than Mathlib's countable *cover* characterization.
Theorem 6.11 below uses the game; Exercise 6.4.3 gives a separate argument. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set Filter
open Bruckner.ElementaryRealAnalysis.Chapter04 (RationalPoints)

abbrev definition_6_8_1 (A : Set ℝ) : Prop := IsMeagre A

abbrev FirstCategory := definition_6_8_1

theorem p381_l17 (A : Set ℝ) :
    IsMeagre A ↔ ∃ Q : ℕ → Set ℝ, (∀ n, IsNowhereDense (Q n)) ∧ A = ⋃ n, Q n := by
  constructor
  · intro h
    obtain ⟨S, hS, hc, hsub⟩ := isMeagre_iff_countable_union_isNowhereDense.mp h
    obtain ⟨U, hU⟩ := (hc.insert ∅).exists_eq_range ⟨∅, mem_insert _ _⟩
    refine ⟨fun n => A ∩ U n, ?_, ?_⟩
    · intro n
      have hn : U n ∈ insert ∅ S := by rw [hU]; exact mem_range_self n
      apply IsNowhereDense.mono inter_subset_right
      rcases mem_insert_iff.mp hn with he | hs
      · rw [he]
        exact isNowhereDense_empty
      · exact hS _ hs
    · ext x
      constructor
      · intro hx
        obtain ⟨E, he, hxe⟩ := mem_sUnion.mp (hsub hx)
        have hm : E ∈ range U := by rw [← hU]; exact mem_insert_of_mem _ he
        obtain ⟨n, rfl⟩ := hm
        exact mem_iUnion.mpr ⟨n, hx, hxe⟩
      · intro hx
        obtain ⟨n, hn⟩ := mem_iUnion.mp hx
        exact hn.1
  · rintro ⟨Q, hQ, rfl⟩
    exact isMeagre_iUnion fun n => (hQ n).isMeagre

abbrev FirstCategoryIffExactNowhereDenseUnion := p381_l17

abbrev definition_6_8_2 (A : Set ℝ) : Prop := ¬ IsMeagre A

abbrev SecondCategory := definition_6_8_2

theorem p381_l13 (A : Set ℝ) :
    (FirstCategory A ∨ SecondCategory A) ∧ ¬ (FirstCategory A ∧ SecondCategory A) :=
  ⟨Classical.em (IsMeagre A), fun h => h.2 h.1⟩

abbrev CategoryClassificationIsExclusiveAndExhaustive := p381_l13

abbrev definition_6_8_3 (A : Set ℝ) : Prop := A ∈ residual ℝ

abbrev ResidualInReals := definition_6_8_3

theorem p381_l19 (A : Set ℝ) : A ∈ residual ℝ ↔ IsMeagre Aᶜ := by
  rw [IsMeagre, compl_compl]

abbrev ResidualIffComplementFirstCategory := p381_l19

theorem lemma_6_9 {A : ℕ → Set ℝ} (hA : ∀ n, IsMeagre (A n)) :
    IsMeagre (⋃ n, A n) :=
  isMeagre_iUnion hA

abbrev FirstCategoryClosedUnderSequenceUnions := @lemma_6_9

theorem lemma_6_10 {B : ℕ → Set ℝ} (hB : ∀ n, B n ∈ residual ℝ) :
    (⋂ n, B n) ∈ residual ℝ :=
  countable_iInter_mem.mpr hB

abbrev ResidualClosedUnderSequenceIntersections := @lemma_6_10

theorem p382_l07 {X : Set ℝ} (hX : X ∈ residual ℝ) :
    ∃ Q : ℕ → Set ℝ, (∀ n, IsNowhereDense (Q n)) ∧ X = (⋃ n, Q n)ᶜ := by
  obtain ⟨Q, hQ, he⟩ := (p381_l17 Xᶜ).mp ((p381_l19 X).mp hX)
  exact ⟨Q, hQ, by rw [← he, compl_compl]⟩

abbrev ResidualAsComplementOfNowhereDenseSequence := @p382_l07

theorem p382_l13 {X : Set ℝ} (Q : ℕ → Set ℝ) (hQ : ∀ n, IsNowhereDense (Q n))
    (hX : X = (⋃ n, Q n)ᶜ) (J : CategoryInterval) :
    (∃ I : CategoryInterval, I.carrier ⊆ J.carrier ∧ Disjoint I.carrier (Q 0)) ∧
    ∀ I : CategoryInterval, I.carrier ⊆ J.carrier → Disjoint I.carrier (Q 0) →
      ∃ σ : CategoryStrategy, σ.first = I ∧
        (∀ n K k, k ≤ n → Disjoint (σ.reply n K).carrier (Q k)) ∧
        WinningFirstStrategy (X ∩ J.carrier) σ := by
  refine ⟨categoryRefine (hQ 0) J, ?_⟩
  intro I hI _
  obtain ⟨σ, hfirst, hd, hw⟩ := p380_l21 Q ((p380_l31 Q).mpr hQ) I
  refine ⟨σ, hfirst, hd, ?_⟩
  rw [hX]
  intro P hP
  obtain ⟨x, hx, hcommon⟩ := hw P hP
  exact ⟨x, ⟨hx.1, hI hx.2⟩, hcommon⟩

abbrev ResidualTargetWinsInsideAnyClosedInterval := @p382_l13

theorem p382_l14 {X : Set ℝ} (hX : X ∈ residual ℝ) (J : CategoryInterval) :
    (X ∩ J.carrier).Nonempty := by
  obtain ⟨Q, hQ, he⟩ := p382_l07 hX
  obtain ⟨⟨I, hI, hd⟩, hwin⟩ := p382_l13 Q hQ he J
  obtain ⟨σ, _, _, hw⟩ := hwin I hI hd
  exact categoryStrategyHits hw

abbrev ResidualMeetsEachClosedInterval := @p382_l14

theorem categoryDenseOfClosedIntervals {X : Set ℝ}
    (h : ∀ J : CategoryInterval, (X ∩ J.carrier).Nonempty) : Dense X := by
  apply dense_iff_inter_open.mpr
  intro U ho hne
  obtain ⟨J, hJ⟩ := categoryIntervalInside ho hne
  obtain ⟨x, hx, hmem⟩ := h J
  exact ⟨x, hJ hmem, hx⟩

theorem theorem_6_11 {X : Set ℝ} (hX : X ∈ residual ℝ) : Dense X :=
  categoryDenseOfClosedIntervals (p382_l14 hX)

abbrev BaireCategoryTheorem := @theorem_6_11

theorem p381_l09 {ι : Type*} [Countable ι] {Q : ι → Set ℝ}
    (hQ : ∀ i, IsNowhereDense (Q i)) : Dense (⋃ i, Q i)ᶜ :=
  theorem_6_11 (isMeagre_iUnion fun i => (hQ i).isMeagre)

abbrev CountableNowhereDenseUnionLeavesDenseComplement := @p381_l09

theorem p381_l08 {ι : Type*} [Countable ι] {Q : ι → Set ℝ}
    (hQ : ∀ i, IsNowhereDense (Q i)) : (⋃ i, Q i) ≠ univ := by
  obtain ⟨x, hx⟩ := (p381_l09 hQ).nonempty
  intro he
  exact hx (he.symm ▸ mem_univ x)

abbrev NoCountableNowhereDenseCoverOfReals := @p381_l08

theorem p378_l21 {Q : ℕ → Set ℝ} (hQ : ∀ n, IsNowhereDense (Q n)) :
    interior (⋃ n, Q n) = ∅ ∧
    ∀ I : Set ℝ, I.OrdConnected → I.Nontrivial → ¬ I ⊆ ⋃ n, Q n := by
  have hd := p381_l09 hQ
  refine ⟨interior_eq_empty_iff_dense_compl.mpr hd, ?_⟩
  intro I hI hnt hsub
  obtain ⟨a, ha, b, hb, hab⟩ := hnt.exists_lt
  obtain ⟨x, hx, hx'⟩ := hd.exists_between hab
  exact hx (hsub (hI.out ha hb (Ioo_subset_Icc_self hx')))

abbrev NowhereDenseSequenceCannotFillAnInterval := @p378_l21

theorem p378_l23 {F : ℕ → Set ℝ} (hF : ∀ n, (F n).Finite) :
    ∀ I : Set ℝ, I.OrdConnected → I.Nontrivial → ¬ I ⊆ ⋃ n, F n :=
  (p378_l21 fun n => example_6_4_1 (hF n)).2

abbrev FiniteSequenceTermsCannotCoverAnInterval := @p378_l23

theorem p380_l18 :
    ∃ A : Set ℝ, ¬ A.Countable ∧ ¬ (Aᶜ).Countable ∧
      ∃ σ : CategoryStrategy, WinningFirstStrategy A σ := by
  have hu {S : Set ℝ} {a b : ℝ} (hab : a < b) (h : Ioo a b ⊆ S) : ¬ S.Countable := by
    intro hc
    obtain ⟨q, hq⟩ := hc.exists_eq_range ((nonempty_Ioo.mpr hab).mono h)
    apply p378_l23 (F := fun n => {q n}) (fun n => finite_singleton _)
      (Ioo a b) ordConnected_Ioo (Ioo_infinite hab).nontrivial
    rw [iUnion_singleton_eq_range, ← hq]
    exact h
  let A := Ioo (0 : ℝ) 1
  have hsub : Ioo (1 : ℝ) 2 ⊆ Aᶜ := fun _ hx ha => hx.1.not_ge ha.2.le
  refine ⟨A, hu zero_lt_one Subset.rfl, hu one_lt_two hsub, p379_l25 ?_⟩
  intro hd
  obtain ⟨x, hx, hmem⟩ := hd.exists_between (zero_lt_one : (0 : ℝ) < 1)
  exact hx hmem

abbrev BothTargetsMayBeUncountableWhenFirstPlayerWins := p380_l18

theorem p380_l17 : ¬ (RationalPointsᶜ).Countable ∧ RationalPoints.Countable := by
  have hr : RationalPoints.Countable := countable_range _
  refine ⟨?_, hr⟩
  intro hi
  obtain ⟨A, hA, _⟩ := p380_l18
  apply hA
  apply (hr.union hi).mono
  rw [union_compl_self]
  exact subset_univ _

abbrev IrrationalsUncountableAndRationalsCountable := p380_l17

/-- The two sufficient conditions for the informal expectation on p. 357.
No converse or assertion of determinacy for arbitrary sets is needed. -/
theorem p379_l22 (A : Set ℝ) :
    (A ∈ residual ℝ → ∃ σ : CategoryStrategy, WinningFirstStrategy A σ) ∧
    (Aᶜ ∈ residual ℝ → ∃ τ : ℕ → CategoryInterval → CategoryInterval,
      (∀ n J, (τ n J).carrier ⊆ J.carrier) ∧
      ∀ P : CategoryPlay, (∀ n, P.move (2 * n + 1) = τ n (P.move (2 * n))) →
        ¬ FirstPlayerWins A P) := by
  constructor
  · intro h
    obtain ⟨Q, hQ, he⟩ := (p381_l17 Aᶜ).mp ((p381_l19 A).mp h)
    simpa only [compl_compl] using p380_l28 Q he hQ
  · intro h
    obtain ⟨Q, hQ, he⟩ := (p381_l17 A).mp h
    choose τ hsub hd using fun n J => categoryRefine (hQ n) J
    refine ⟨τ, hsub, ?_⟩
    rintro P hP ⟨x, hx, hcommon⟩
    rw [he] at hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    have hm := mem_iInter.mp hcommon (2 * n + 1)
    rw [hP n] at hm
    exact disjoint_left.mp (hd n _) hm hn

abbrev EachPlayerWinsWithAResidualTarget := p379_l22

theorem p382_l18 {A B : Set ℝ} (hA : A ∈ residual ℝ) (hB : B ∈ residual ℝ) :
    Dense (A ∩ B) :=
  theorem_6_11 (inter_mem hA hB)

abbrev TwoResidualSetsHaveDenseIntersection := @p382_l18

theorem p382_l19 {ι : Type*} [Countable ι] {A : ι → Set ℝ}
    (hA : ∀ i, A i ∈ residual ℝ) : Dense (⋂ i, A i) :=
  theorem_6_11 (countable_iInter_mem.mpr hA)

abbrev CountablyManyResidualSetsHaveDenseIntersection := @p382_l19

end Bruckner.ElementaryRealAnalysis.Chapter06
