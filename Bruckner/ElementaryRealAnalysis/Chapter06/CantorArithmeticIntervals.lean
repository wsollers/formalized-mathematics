import Bruckner.ElementaryRealAnalysis.Chapter04.Components
import Bruckner.ElementaryRealAnalysis.Chapter06.CantorArithmetic

/-! ## §6.5.2 · Open gaps, Exercise 6.5.10 and Note 157

For a bounded open set with uncountable boundary, enumerate its components
and distinguish taking the closure of the union from closing each interval.
This listing also applies to the positive-measure variant on PDF 390.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set Chapter04

namespace CantorArithmeticProof

theorem gapClosure {K : Set ℝ} (hc : IsClosed K) (hn : IsNowhereDense K) :
    closure (Ioo (0 : ℝ) 1 \ K) = Icc 0 1 := by
  refine (closure_minimal (sdiff_subset.trans Ioo_subset_Icc_self) isClosed_Icc).antisymm ?_
  have hd := (isClosed_isNowhereDense_iff_compl.mp ⟨hc, hn⟩).2
  rw [← closure_Ioo zero_ne_one]
  exact closure_minimal (hd.open_subset_closure_inter isOpen_Ioo) isClosed_closure

abbrev GapClosure := @gapClosure

private theorem bounded_interval {I : Set ℝ} (hI : I.Nonempty) (ho : IsOpen I)
    (hc : I.OrdConnected) (hs : I ⊆ Icc 0 1) :
    sInf I < sSup I ∧ I = Ioo (sInf I) (sSup I) := by
  have hl : BddBelow I := ⟨0, fun _ hx => (hs hx).1⟩
  have hr : BddAbove I := ⟨1, fun _ hx => (hs hx).2⟩
  have hi := interior_maximal (subset_Icc_csInf_csSup hl hr) ho
  rw [interior_Icc] at hi
  have hcon : IsConnected I := ⟨hI, hc.isPreconnected⟩
  exact ⟨nonempty_Ioo.mp (hI.mono hi), hi.antisymm (hcon.Ioo_csInf_csSup_subset hl hr)⟩

private theorem cannot_close_termwise {ι : Type} [Countable ι] {G : Set ℝ}
    (hu : ¬ (closure G \ G).Countable) (a b : ι → ℝ) (hab : ∀ i, a i < b i)
    (he : G = ⋃ i, Ioo (a i) (b i)) : closure G ≠ ⋃ i, Icc (a i) (b i) := by
  intro hc
  apply hu
  refine ((countable_range a).union (countable_range b)).mono ?_
  rintro x ⟨hx, hn⟩
  rw [hc] at hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  have hp : x ∈ Icc (a i) (b i) \ Ioo (a i) (b i) :=
    ⟨hi, fun h => hn (he.symm ▸ mem_iUnion.mpr ⟨i, h⟩)⟩
  rw [Icc_sdiff_Ioo_same (hab i).le] at hp
  rcases hp with ha | hb
  · exact Or.inl ⟨i, ha.symm⟩
  · exact Or.inr ⟨i, (mem_singleton_iff.mp hb).symm⟩

theorem gapListing {G : Set ℝ} (ho : IsOpen G) (hs : G ⊆ Icc 0 1)
    (hu : ¬ (closure G \ G).Countable) :
    ∃ a b : ℕ → ℝ, (∀ n, a n < b n) ∧
      (∀ i j, i ≠ j → Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))) ∧
      G = (⋃ n, Ioo (a n) (b n)) ∧ closure G ≠ ⋃ n, Icc (a n) (b n) := by
  have hne : G.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, closure_empty, empty_sdiff] at hu
    exact hu countable_empty
  obtain ⟨S, ⟨_, hct, _, hI, hd, he⟩, _⟩ := theorem_4_15 ho hne
  let a (I : S) := sInf I.val
  let b (I : S) := sSup I.val
  have h (I : S) : a I < b I ∧ I.val = Ioo (a I) (b I) := by
    obtain ⟨hne', ho', hc⟩ := hI I I.property
    refine bounded_interval hne' ho' hc ?_
    intro x hx
    exact hs (he ▸ mem_sUnion_of_mem hx I.property)
  have hg : G = ⋃ I : S, Ioo (a I) (b I) := by
    ext x
    rw [← he, mem_sUnion, mem_iUnion]
    constructor
    · rintro ⟨J, hJ, hx⟩
      refine ⟨⟨J, hJ⟩, ?_⟩
      rw [← (h ⟨J, hJ⟩).2]
      exact hx
    · rintro ⟨I, hx⟩
      exact ⟨I.val, I.property, (h I).2.symm ▸ hx⟩
  letI : _root_.Countable S := hct.to_subtype
  haveI : _root_.Infinite S := by
    refine ⟨fun hf => ?_⟩
    letI : _root_.Finite S := hf
    apply cannot_close_termwise hu a b (fun I => (h I).1) hg
    rw [hg, closure_iUnion_of_finite]
    exact iUnion_congr fun I => closure_Ioo (h I).1.ne
  obtain ⟨e⟩ : Nonempty (ℕ ≃ S) := inferInstance
  have he' : G = ⋃ n, Ioo (a (e n)) (b (e n)) := by
    rw [hg]
    exact (e.surjective.iUnion_comp (fun I => Ioo (a I) (b I))).symm
  refine ⟨a ∘ e, b ∘ e, fun n => (h (e n)).1, ?_, he',
    cannot_close_termwise hu _ _ (fun n => (h (e n)).1) he'⟩
  intro i j hij
  simp only [Function.comp_apply, ← (h (e i)).2, ← (h (e j)).2]
  exact hd (e i).property (e j).property (fun eq => hij (e.injective (Subtype.ext eq)))

abbrev GapListing := @gapListing

end CantorArithmeticProof

open CantorArithmeticProof

theorem note_6_5_10 :
    IsOpen (Ioo (0 : ℝ) 1 \ cantorSet) ∧
    closure (Ioo (0 : ℝ) 1 \ cantorSet) = Icc 0 1 ∧
    closure CantorGapOpenSet \ CantorGapOpenSet = cantorSet := by
  have he : closure CantorGapOpenSet = Icc 0 1 :=
    gapClosure isClosed_cantorSet p385_l15.2.2.1
  exact ⟨(p257_l15 0).1, he, by rw [he]; exact p386_l32.1.symm⟩

abbrev ClosureOfOpenUnitIntervalMinusCantorSet := note_6_5_10

theorem exercise_6_5_10 :
    (∀ a b : ℝ, a < b → closure (Ioo a b) = Icc a b) ∧
    IsOpen CantorGapOpenSet ∧ ¬ (closure CantorGapOpenSet \ CantorGapOpenSet).Countable ∧
    ∃ a b : ℕ → ℝ, (∀ n, a n < b n) ∧
      (∀ i j, i ≠ j → Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))) ∧
      CantorGapOpenSet = (⋃ n, Ioo (a n) (b n)) ∧
      closure CantorGapOpenSet ≠ ⋃ n, Icc (a n) (b n) := by
  have hu : ¬ (closure CantorGapOpenSet \ CantorGapOpenSet).Countable := by
    rw [note_6_5_10.2.2]
    exact p389_l38
  exact ⟨fun _ _ hab => closure_Ioo hab.ne, note_6_5_10.1, hu,
    gapListing note_6_5_10.1 ((p257_l15 0).2.1.trans Ioo_subset_Icc_self) hu⟩

abbrev CountableIntervalUnionNeedNotCloseTermwise := exercise_6_5_10

end Bruckner.ElementaryRealAnalysis.Chapter06
