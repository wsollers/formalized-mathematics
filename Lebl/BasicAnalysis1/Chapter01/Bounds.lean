import Lebl.BasicAnalysis1.Chapter01.Completeness
import Mathlib.Algebra.Order.Group.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.EReal.Operations

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter01
open Set

abbrev p032_l40 (x : ℝ) (A : Set ℝ) := (fun y => x + y) '' A
abbrev TranslateSet := p032_l40
abbrev p032_l41 (x : ℝ) (A : Set ℝ) := (fun y => x * y) '' A
abbrev ScaleSet := p032_l41

theorem p032_l42 : TranslateSet 5 {1, 2, 3} = {6, 7, 8} ∧
    ScaleSet 3 {1, 2, 3} = {3, 6, 9} := by
  norm_num [TranslateSet, ScaleSet, p032_l40, p032_l41, image_insert_eq]
abbrev ThreePointAffineImages := p032_l42

variable {A B : Set ℝ} {x ε : ℝ}

theorem proposition_1_2_6_i (hn : A.Nonempty) (h : BddAbove A) (x : ℝ) :
    IsLUB (TranslateSet x A) (x + sSup A) :=
  (OrderIso.addLeft x).isLUB_image'.mpr (isLUB_csSup hn h)
abbrev TranslationSupremum := @proposition_1_2_6_i

theorem proposition_1_2_6_ii (hn : A.Nonempty) (h : BddBelow A) (x : ℝ) :
    IsGLB (TranslateSet x A) (x + sInf A) :=
  (OrderIso.addLeft x).isGLB_image'.mpr (isGLB_csInf hn h)
abbrev TranslationInfimum := @proposition_1_2_6_ii

theorem proposition_1_2_6_iii (hn : A.Nonempty) (h : BddAbove A) (hx : 0 ≤ x) :
    IsLUB (ScaleSet x A) (x * sSup A) := (isLUB_csSup hn h).mul_left hx
abbrev NonnegativeScaleSupremum := @proposition_1_2_6_iii

theorem proposition_1_2_6_iv (hn : A.Nonempty) (h : BddBelow A) (hx : 0 ≤ x) :
    IsGLB (ScaleSet x A) (x * sInf A) := (isGLB_csInf hn h).mul_left hx
abbrev NonnegativeScaleInfimum := @proposition_1_2_6_iv

theorem proposition_1_2_6_v (hn : A.Nonempty) (h : BddBelow A) (hx : x < 0) :
    IsLUB (ScaleSet x A) (x * sInf A) := by
  constructor
  · rintro _ ⟨y, hy, rfl⟩
    exact mul_le_mul_of_nonpos_left (csInf_le h hy) hx.le
  · intro b hb
    apply (div_le_iff_of_neg' hx).mp
    exact le_csInf hn fun y hy => (div_le_iff_of_neg' hx).mpr (hb ⟨y, hy, rfl⟩)
abbrev NegativeScaleSupremum := @proposition_1_2_6_v

theorem proposition_1_2_6_vi (hn : A.Nonempty) (h : BddAbove A) (hx : x < 0) :
    IsGLB (ScaleSet x A) (x * sSup A) := by
  constructor
  · rintro _ ⟨y, hy, rfl⟩
    exact mul_le_mul_of_nonpos_left (le_csSup h hy) hx.le
  · intro b hb
    apply (le_div_iff_of_neg' hx).mp
    exact csSup_le hn fun y hy => (le_div_iff_of_neg' hx).mpr (hb ⟨y, hy, rfl⟩)
abbrev NegativeScaleInfimum := @proposition_1_2_6_vi

theorem p032_l50 (A : Set ℝ) (b : ℝ) :
    (IsLUB A b → A.Nonempty ∧ BddAbove A) ∧ (IsGLB A b → A.Nonempty ∧ BddBelow A) :=
  ⟨fun h => ⟨h.nonempty, b, h.1⟩, fun h => ⟨h.nonempty, b, h.1⟩⟩
abbrev ExistenceImpliesOneSidedBound := p032_l50

theorem proposition_1_2_7 (ha : A.Nonempty) (hb : B.Nonempty)
    (h : ∀ a ∈ A, ∀ b ∈ B, a ≤ b) : BddAbove A ∧ BddBelow B ∧ sSup A ≤ sInf B := by
  obtain ⟨a, ha'⟩ := ha
  obtain ⟨b, hb'⟩ := hb
  exact ⟨⟨b, fun _ hx => h _ hx _ hb'⟩, ⟨a, fun _ hy => h _ ha' _ hy⟩,
    csSup_le ⟨a, ha'⟩ fun _ hx => le_csInf ⟨b, hb'⟩ (h _ hx)⟩
abbrev SeparatedSetsBounds := @proposition_1_2_7

theorem p033_l19 :
    (∀ a ∈ ({0} : Set ℝ), ∀ b ∈ reciprocals, a < b) ∧
    IsLUB ({0} : Set ℝ) 0 ∧ IsGLB reciprocals 0 := by
  refine ⟨?_, isLUB_singleton, corollary_1_2_5.2.2⟩
  intro a ha
  rw [mem_singleton_iff.mp ha]
  exact corollary_1_2_5.2.1
abbrev StrictSeparationCanLoseStrictness := p033_l19

theorem proposition_1_2_8 (hn : A.Nonempty) (h : BddAbove A) (he : 0 < ε) :
    ∃ x ∈ A, sSup A - ε < x ∧ x ≤ sSup A :=
  (isLUB_csSup hn h).exists_between_sub_self he
abbrev ApproximateSupremum := @proposition_1_2_8

theorem p033_l23 (hn : A.Nonempty) (h : BddBelow A) (he : 0 < ε) :
    ∃ x ∈ A, sInf A ≤ x ∧ x < sInf A + ε :=
  (isGLB_csInf hn h).exists_between_self_add he
abbrev ApproximateInfimum := @p033_l23

abbrev p033_l36 := EReal
abbrev ExtendedRealLine := p033_l36

theorem p033_l38 (x : ℝ) :
    (⊥ : EReal) < ⊤ ∧ (⊥ : EReal) < x ∧ (x : EReal) < ⊤ :=
  ⟨bot_lt_top, EReal.bot_lt_coe _, EReal.coe_lt_top _⟩
abbrev InfinityOrder := p033_l38

def extended (A : Set ℝ) : Set EReal := (fun x : ℝ => (x : EReal)) '' A

theorem definition_1_2_9 (A : Set ℝ) :
    (A = ∅ → sSup (extended A) = ⊥) ∧ (¬ BddAbove A → sSup (extended A) = ⊤) ∧
    (A = ∅ → sInf (extended A) = ⊤) ∧ (¬ BddBelow A → sInf (extended A) = ⊥) := by
  refine ⟨by rintro rfl; simp [extended], ?_, by rintro rfl; simp [extended], ?_⟩
  · intro hu
    have h : ∀ z ∈ upperBounds (extended A), z = ⊤ := by
      intro z hz
      cases z with
      | bot => exact (hu ⟨0, fun x hx => ((EReal.bot_lt_coe x).not_ge (hz ⟨x, hx, rfl⟩)).elim⟩).elim
      | coe b => exact (hu ⟨b, fun x hx => EReal.coe_le_coe_iff.mp (hz ⟨x, hx, rfl⟩)⟩).elim
      | top => rfl
    exact h _ (isLUB_sSup _).1
  · intro hu
    have h : ∀ z ∈ lowerBounds (extended A), z = ⊥ := by
      intro z hz
      cases z with
      | bot => rfl
      | coe b => exact (hu ⟨b, fun x hx => EReal.coe_le_coe_iff.mp (hz ⟨x, hx, rfl⟩)⟩).elim
      | top => exact (hu ⟨0, fun x hx => ((EReal.coe_lt_top x).not_ge (hz ⟨x, hx, rfl⟩)).elim⟩).elim
    exact h _ (isGLB_sInf _).1
abbrev EmptyAndUnboundedExtrema := definition_1_2_9

theorem p034_l03 (A : Set EReal) :
    IsLUB A (sSup A) ∧ IsGLB A (sInf A) ∧
    (⊤ : EReal) + (0 : ℝ) = ⊤ + (1 : ℝ) ∧ ((0 : ℝ) : EReal) ≠ ((1 : ℝ) : EReal) :=
  ⟨isLUB_sSup _, isGLB_sInf _, (EReal.top_add_coe _).trans (EReal.top_add_coe _).symm, by simp⟩
abbrev ExtendedCompletenessAndFailureOfCancellation := p034_l03

theorem p028_l18 :
    IsLUB (∅ : Set ℕ∞) 0 ∧ (¬ ∃ x, IsLUB (∅ : Set ℝ) x) ∧ IsLUB (∅ : Set EReal) ⊥ :=
  ⟨exercise_1_1_13.2.2.2.2, fun ⟨_,h⟩ => not_nonempty_empty h.nonempty, by
    simpa using isLUB_sSup (∅ : Set EReal)⟩
abbrev ThreeEmptySupremumConventions := p028_l18

def infiniteEnd (x : EReal) := x = ⊥ ∨ x = ⊤

def p034_l06 (x y : EReal) : Prop × Prop × Prop :=
  (infiniteEnd x ∧ x = y,
   (x = 0 ∧ infiniteEnd y) ∨ (y = 0 ∧ infiniteEnd x),
   infiniteEnd x ∧ infiniteEnd y)
abbrev ForbiddenExtendedDifferenceProductQuotient := p034_l06

theorem p034_l14_counterexample : (∅ : Set ℝ).Finite ∧
    ¬ (∃ a ∈ (∅ : Set ℝ), IsGLB ∅ a) ∧ ¬ (∃ b ∈ (∅ : Set ℝ), IsLUB ∅ b) := by simp
abbrev EmptyFiniteSetHasNoExtrema := p034_l14_counterexample

theorem p034_l14_corrected (hf : A.Finite) (hn : A.Nonempty) :
    (∃ a ∈ A, IsGLB A a) ∧ (∃ b ∈ A, IsLUB A b) := (exercise_1_1_2 A hf hn).2
abbrev NonemptyFiniteRealExtrema := @p034_l14_corrected

theorem p034_l16 (A : Set ℝ) (a : ℝ) :
    (IsGreatest A a ↔ IsLUB A a ∧ a ∈ A) ∧ (IsLeast A a ↔ IsGLB A a ∧ a ∈ A) :=
  ⟨⟨fun h => ⟨h.isLUB, h.1⟩, fun h => ⟨h.2, h.1.1⟩⟩,
    ⟨fun h => ⟨h.isGLB, h.1⟩, fun h => ⟨h.2, h.1.1⟩⟩⟩
abbrev MaximumMinimumCharacterization := p034_l16

theorem p034_l20 :
    IsGreatest {1, 2.4, Real.pi, 100} 100 ∧ IsLeast {1, 2.4, Real.pi, 100} 1 := by
  refine ⟨⟨by simp, ?_⟩, ⟨by simp, ?_⟩⟩ <;> intro x hx <;> simp at hx <;>
    rcases hx with rfl | rfl | rfl | rfl <;> linarith [Real.pi_gt_three, Real.pi_lt_four]
abbrev FourNumberExtrema := p034_l20

end Lebl.BasicAnalysis1.Chapter01
