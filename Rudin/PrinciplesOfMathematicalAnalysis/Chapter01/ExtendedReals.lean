import Rudin.PrinciplesOfMathematicalAnalysis.Chapter01.Decimals
import Mathlib.Data.EReal.Inv

/-! Definition 1.23 and its consequences, PDF 20–21. -/

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter01

def definition_1_23 : Type := EReal
abbrev ExtendedRealNumbers := @definition_1_23

theorem order_1_23 (x : ℝ) : (⊥ : EReal) < x ∧ (x : EReal) < ⊤ :=
  ⟨EReal.bot_lt_coe x, EReal.coe_lt_top x⟩
abbrev FiniteRealsLieStrictlyBetweenInfinities := @order_1_23

theorem embedding_1_23 (x y : ℝ) : ((x : EReal) ≤ y ↔ x ≤ y) := EReal.coe_le_coe_iff
abbrev ExtendedRealOrderPreservesRealOrder := @embedding_1_23

theorem claim_P021L003 (E : Set EReal) : (⊤ : EReal) ∈ upperBounds E :=
  fun _ _ => le_top
abbrev PositiveInfinityBoundsEveryExtendedRealSet := @claim_P021L003

theorem claim_P021L004 {E : Set EReal} (_hne : E.Nonempty) : ∃ a, IsLUB E a :=
  ⟨sSup E, isLUB_sSup E⟩
abbrev ExtendedRealsHaveLeastUpperBounds := @claim_P021L004

theorem claim_P021L005 {E : Set ℝ} (hne : E.Nonempty) (hb : ¬ BddAbove E) :
    IsLUB ((fun x : ℝ => (x : EReal)) '' E) ⊤ := by
  refine ⟨fun _ _ => le_top, ?_⟩
  intro y hy
  induction y using EReal.rec with
  | bot =>
    obtain ⟨x, hx⟩ := hne
    exact ((not_le_of_gt (EReal.bot_lt_coe x)) (hy ⟨x, hx, rfl⟩)).elim
  | coe b =>
    exact (hb ⟨b, fun x hx => EReal.coe_le_coe_iff.mp (hy ⟨x, hx, rfl⟩)⟩).elim
  | top => exact le_rfl
abbrev UnboundedRealSetHasSupremumPositiveInfinity := @claim_P021L005

theorem claim_P021L008_bounds (E : Set EReal) : (⊥ : EReal) ∈ lowerBounds E :=
  fun _ _ => bot_le
abbrev NegativeInfinityBoundsEveryExtendedRealSet := @claim_P021L008_bounds

theorem claim_P021L008_infimum {E : Set EReal} (_hne : E.Nonempty) : ∃ a, IsGLB E a :=
  ⟨sInf E, isGLB_sInf E⟩
abbrev ExtendedRealsHaveGreatestLowerBounds := @claim_P021L008_infimum

theorem claim_P021L008_unbounded {E : Set ℝ} (hne : E.Nonempty) (hb : ¬ BddBelow E) :
    IsGLB ((fun x : ℝ => (x : EReal)) '' E) ⊥ := by
  refine ⟨fun _ _ => bot_le, ?_⟩
  intro y hy
  induction y using EReal.rec with
  | bot => exact le_rfl
  | coe b =>
    exact (hb ⟨b, fun x hx => EReal.coe_le_coe_iff.mp (hy ⟨x, hx, rfl⟩)⟩).elim
  | top =>
    obtain ⟨x, hx⟩ := hne
    exact ((not_le_of_gt (EReal.coe_lt_top x)) (hy ⟨x, hx, rfl⟩)).elim
abbrev UnboundedBelowRealSetHasInfimumNegativeInfinity := @claim_P021L008_unbounded

theorem claim_P021L010 :
    ¬ (∀ a b c : EReal, a + c = b + c → a = b) := by
  intro h
  have he : (0 : EReal) + ⊤ = 1 + ⊤ := by
    rw [zero_add, EReal.add_top_of_ne_bot (show (1 : EReal) ≠ ⊥ from (EReal.bot_lt_coe 1).ne')]
  have hz := h 0 1 ⊤ he
  exact zero_ne_one hz
abbrev ExtendedRealAdditionFailsFieldCancellation := @claim_P021L010

theorem convention_1_23a (x : ℝ) :
    (x : EReal) + ⊤ = ⊤ ∧ (x : EReal) - ⊤ = ⊥ ∧
    (x : EReal) / ⊤ = 0 ∧ (x : EReal) / ⊥ = 0 := by
  simp [sub_eq_add_neg, div_eq_mul_inv]
abbrev FiniteRealArithmeticWithInfinities := @convention_1_23a

theorem convention_1_23b {x : ℝ} (hx : 0 < x) :
    (x : EReal) * ⊤ = ⊤ ∧ (x : EReal) * ⊥ = ⊥ :=
  ⟨EReal.coe_mul_top_of_pos hx, EReal.coe_mul_bot_of_pos hx⟩
abbrev PositiveRealMultiplicationByInfinities := @convention_1_23b

theorem convention_1_23c {x : ℝ} (hx : x < 0) :
    (x : EReal) * ⊤ = ⊥ ∧ (x : EReal) * ⊥ = ⊤ :=
  ⟨EReal.coe_mul_top_of_neg hx, EReal.coe_mul_bot_of_neg hx⟩
abbrev NegativeRealMultiplicationByInfinities := @convention_1_23c

def definition_P021L021 (x : EReal) : Prop := ∃ r : ℝ, (r : EReal) = x
abbrev FiniteExtendedReal := @definition_P021L021

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter01
