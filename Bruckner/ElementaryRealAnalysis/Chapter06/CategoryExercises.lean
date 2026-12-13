import Bruckner.ElementaryRealAnalysis.Chapter06.Category
import Mathlib.Data.Set.Lattice.Image

/-! §6.4.2, Exercises 6.4.1–5 and Notes 150–154. Both indices of a double
sequence are shifted by one: `(0, 0)` represents the entry at `(1, 1)`. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set
open Bruckner.ElementaryRealAnalysis.Chapter04 (RationalPoints)

theorem note_150 (E : ℕ → ℕ → Set ℝ) (hE : ∀ n k, IsNowhereDense (E n k)) :
    (⋃ n, ⋃ k, E n k) = (⋃ p : ℕ × ℕ, E p.1 p.2) ∧
    IsMeagre (⋃ n, ⋃ k, E n k) := by
  have he := (iUnion_prod' (fun p : ℕ × ℕ => E p.1 p.2)).symm
  refine ⟨he, ?_⟩
  rw [he]
  exact isMeagre_iUnion fun p => (hE p.1 p.2).isMeagre

abbrev FlattenDoubleUnionOfNowhereDenseSets := note_150

theorem exercise_6_4_1 (A : ℕ → Set ℝ) (hA : ∀ n, IsMeagre (A n)) :
    IsMeagre (⋃ n, A n) := by
  choose E hE he using fun n => (p381_l17 (A n)).mp (hA n)
  rw [iUnion_congr he]
  exact (note_150 E hE).2

abbrev UnionOfFirstCategorySequenceByDoubleIndexing := exercise_6_4_1

theorem note_151 (B : ℕ → Set ℝ) (hB : ∀ n, B n ∈ residual ℝ) :
    ∃ E : ℕ → ℕ → Set ℝ, (∀ n k, IsNowhereDense (E n k)) ∧
      (∀ n, B n = (⋃ k, E n k)ᶜ) ∧ (⋂ n, B n)ᶜ = ⋃ n, ⋃ k, E n k := by
  choose E hE he using fun n => p382_l07 (hB n)
  refine ⟨E, hE, he, ?_⟩
  rw [compl_iInter]
  apply iUnion_congr
  intro n
  rw [he n, compl_compl]

abbrev DeMorganForResidualSequence := note_151

theorem exercise_6_4_2 (B : ℕ → Set ℝ) (hB : ∀ n, B n ∈ residual ℝ) :
    (⋂ n, B n) ∈ residual ℝ := by
  obtain ⟨E, hE, _, he⟩ := note_151 B hB
  apply (p381_l19 _).mpr
  rw [he]
  exact (note_150 E hE).2

abbrev IntersectionOfResidualSequenceByComplements := exercise_6_4_2

theorem note_152 {X : Set ℝ} (Q : ℕ → Set ℝ) (hQ : ∀ n, IsNowhereDense (Q n))
    (hX : X = (⋃ n, Q n)ᶜ) (J : CategoryInterval) :
    ∃ I : ℕ → CategoryInterval,
      (∀ n, (I (n + 1)).carrier ⊆ (I n).carrier) ∧
      (∀ n, (I n).carrier ⊆ J.carrier ∧ Disjoint (I n).carrier (Q n)) ∧
      ∃ x ∈ X ∩ J.carrier, ∀ n, x ∈ (I n).carrier := by
  choose refineAt hsub hmiss using fun n K => categoryRefine (hQ n) K
  let I : ℕ → CategoryInterval :=
    Nat.rec (motive := fun _ => CategoryInterval) (refineAt 0 J)
      (fun n K => refineAt (n + 1) K)
  have hstep (n : ℕ) : (I (n + 1)).carrier ⊆ (I n).carrier := hsub (n + 1) (I n)
  have hI (n : ℕ) : (I n).carrier ⊆ J.carrier ∧ Disjoint (I n).carrier (Q n) := by
    induction n with
    | zero => exact ⟨hsub 0 J, hmiss 0 J⟩
    | succ n ih => exact ⟨(hstep n).trans ih.1, hmiss (n + 1) (I n)⟩
  obtain ⟨x, hx⟩ := categoryNestedIntersection I hstep
  refine ⟨I, hstep, hI, x, ⟨?_, (hI 0).1 (mem_iInter.mp hx 0)⟩, mem_iInter.mp hx⟩
  rw [hX]
  intro h
  obtain ⟨n, hn⟩ := mem_iUnion.mp h
  exact disjoint_left.mp (hI n).2 (mem_iInter.mp hx n) hn

abbrev DescendingClosedSubintervalsAvoidNowhereDenseTerms := @note_152

theorem exercise_6_4_3 {X : Set ℝ} (hX : X ∈ residual ℝ) : Dense X := by
  obtain ⟨Q, hQ, he⟩ := p382_l07 hX
  apply categoryDenseOfClosedIntervals
  intro J
  obtain ⟨_, _, _, x, hx, _⟩ := note_152 Q hQ he J
  exact ⟨x, hx⟩

abbrev BaireByNestedIntervalsAlone := @exercise_6_4_3

theorem note_153 :
    Dense RationalPoints ∧ Dense RationalPointsᶜ ∧
    RationalPoints ∩ RationalPointsᶜ = ∅ ∧
    RationalPoints ∉ residual ℝ ∧ RationalPointsᶜ ∈ residual ℝ := by
  have hi : RationalPointsᶜ ∈ residual ℝ := eventually_residual_irrational
  refine ⟨p379_l29.2.1, p379_l29.1, inter_compl_self _, ?_, hi⟩
  intro h
  obtain ⟨x, hx, hx'⟩ := (p382_l18 h hi).nonempty
  exact hx' hx

abbrev OnlyIrrationalsResidualInDensePartition := note_153

theorem p382_l17 : ∃ A B : Set ℝ, Dense A ∧ Dense B ∧ A ∩ B = ∅ :=
  ⟨RationalPoints, RationalPointsᶜ, note_153.1, note_153.2.1, note_153.2.2.1⟩

abbrev TwoDenseSetsCanBeDisjoint := p382_l17

theorem exercise_6_4_4 :
    (∃ A B : Set ℝ, Dense A ∧ Dense B ∧ ¬ Dense (A ∩ B) ∧
      ¬ (A ∈ residual ℝ ∧ B ∈ residual ℝ)) ∧
    (∀ A B : Set ℝ, A ∈ residual ℝ → B ∈ residual ℝ → Dense (A ∩ B)) := by
  obtain ⟨hq, hi, _, hn, _⟩ := note_153
  refine ⟨⟨RationalPoints, RationalPointsᶜ, hq, hi, ?_, fun h => hn h.1⟩,
    fun _ _ => p382_l18⟩
  intro hd
  obtain ⟨x, hx, hx'⟩ := hd.nonempty
  exact hx' hx

abbrev DenseCounterexampleDoesNotContradictBaire := exercise_6_4_4

theorem note_154 {A : ℕ → Set ℝ} {c d : ℝ} (hcd : c < d)
    (hcover : Ioo c d ⊆ ⋃ n, A n) :
    ∃ n, ¬ IsNowhereDense (A n ∩ Ioo c d) := by
  by_contra h
  have hnd (n : ℕ) : IsNowhereDense (A n ∩ Ioo c d) :=
    Classical.byContradiction fun hn => h ⟨n, hn⟩
  obtain ⟨x, hx, hmem⟩ := (p381_l09 hnd).exists_between hcd
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hcover hmem)
  exact hx (mem_iUnion.mpr ⟨n, hn, hmem⟩)

abbrev RestrictCoverBeforeApplyingBaire := @note_154

theorem exercise_6_4_5 {A : ℕ → Set ℝ} {c d : ℝ} (hcd : c < d)
    (hcover : Ioo c d ⊆ ⋃ n, A n) :
    ∃ n : ℕ, ∃ c' d' : ℝ, c' < d' ∧ Ioo c' d' ⊆ Ioo c d ∧
      Ioo c' d' ⊆ closure (A n) := by
  obtain ⟨n, hn⟩ := note_154 hcd hcover
  let U := interior (closure (A n ∩ Ioo c d))
  obtain ⟨x, hx⟩ : U.Nonempty := nonempty_iff_ne_empty.mpr hn
  have hc : x ∈ closure (A n ∩ Ioo c d) := interior_subset hx
  obtain ⟨y, hy, _, hyI⟩ := mem_closure_iff.mp hc U isOpen_interior hx
  have ho : IsOpen (Ioo c d ∩ U) := isOpen_Ioo.inter isOpen_interior
  obtain ⟨a, b, hab, hsub⟩ := ho.exists_Ioo_subset ⟨y, hyI, hy⟩
  exact ⟨n, a, b, hab, hsub.trans inter_subset_left,
    (hsub.trans inter_subset_right).trans (interior_subset.trans (closure_mono inter_subset_left))⟩

abbrev CoveringTermDenseInSomeOpenSubinterval := @exercise_6_4_5

end Bruckner.ElementaryRealAnalysis.Chapter06
