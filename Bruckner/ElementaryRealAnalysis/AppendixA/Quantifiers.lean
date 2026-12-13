import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Appendix A.9: scope, witnesses and negations of quantifiers. -/

namespace Bruckner.ElementaryRealAnalysis.AppendixA

theorem p987_l18 : ∀ x : ℝ, (x + 1) ^ 2 = x ^ 2 + 2 * x + 1 := by
  intro x
  ring

abbrev UniversalBinomialIdentity := p987_l18

theorem p987_l20 : ∃ x : ℝ, x ^ 2 + 2 * x + 1 = 0 := by
  exact ⟨-1, by norm_num⟩

abbrev QuadraticHasRealRoot := p987_l20

theorem p988_l16 {α : Type*} (B : Set α) (P : α → Prop) :
    (¬ ∀ b ∈ B, P b) ↔ ∃ b ∈ B, ¬ P b := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := not_forall.mp h
    have hmem : b ∈ B := by
      by_contra hn
      exact hb (fun h' => (hn h').elim)
    exact ⟨b, hmem, fun hp => hb (fun _ => hp)⟩
  · rintro ⟨b, hb, hn⟩ h
    exact hn (h b hb)

abbrev NegateBoundedUniversal := @p988_l16

theorem p988_l25 {α : Type*} (B : Set α) (P : α → Prop) :
    (¬ ∃ b ∈ B, P b) ↔ ∀ b ∈ B, ¬ P b := by
  constructor
  · exact fun h b hb hp => h ⟨b, hb, hp⟩
  · rintro h ⟨b, hb, hp⟩
    exact h b hb hp

abbrev NegateBoundedExistential := @p988_l25

theorem p989_l4 {α β γ : Type*} (A : Set α) (B : Set β) (C : Set γ)
    (P : α → β → γ → Prop) :
    (¬ ∃ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, P a b c) ↔
      ∀ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, ¬ P a b c := by
  simp only [p988_l25, p988_l16]

abbrev NegateThreeNestedQuantifiers := @p989_l4

theorem exercise_A_9_1_a : ¬ (∀ x : ℝ, x ≥ 0) := by
  intro h
  have hneg := h (-1)
  norm_num at hneg

abbrev NotEveryRealIsNonnegative := exercise_A_9_1_a

theorem exercise_A_9_1_b : ∃ x : ℝ, x ≥ 0 := by
  exact ⟨0, le_rfl⟩

abbrev SomeRealIsNonnegative := exercise_A_9_1_b

theorem exercise_A_9_1_c : ∀ x : ℝ, x ^ 2 ≥ 0 := by
  exact fun x => sq_nonneg x

abbrev EveryRealSquareIsNonnegative := exercise_A_9_1_c

theorem exercise_A_9_1_d : ¬ (∀ x y : ℝ, x + y = 1) := by
  intro h
  have hzero := h 0 0
  norm_num at hzero

abbrev NotEveryPairSumsToOne := exercise_A_9_1_d

theorem exercise_A_9_1_e : ∀ x : ℝ, ∃ y : ℝ, x + y = 1 := by
  exact fun x => ⟨1 - x, by ring⟩

abbrev EachRealHasComplementToOne := exercise_A_9_1_e

theorem exercise_A_9_1_f : ¬ (∃ x : ℝ, ∀ y : ℝ, x + y = 1) := by
  rintro ⟨x, h⟩
  have hzero := h (-x)
  rw [add_neg_cancel] at hzero
  exact zero_ne_one hzero

abbrev NoUniversalComplementToOne := exercise_A_9_1_f

theorem exercise_A_9_1_g : ∃ x y : ℝ, x + y = 1 := by
  exact ⟨0, 1, zero_add _⟩

abbrev SomePairSumsToOne := exercise_A_9_1_g

private theorem negateTrue {P N : Prop} (h : (¬ P) ↔ N) (hp : P) : ((¬ P) ↔ N) ∧ ¬ N := by
  exact ⟨h, fun hn => h.mpr hn hp⟩

private theorem negateFalse {P N : Prop} (h : (¬ P) ↔ N) (hp : ¬ P) : ((¬ P) ↔ N) ∧ N := by
  exact ⟨h, h.mp hp⟩

theorem exercise_A_9_2_a :
    ((¬ ∀ x : ℝ, x ≥ 0) ↔ ∃ x : ℝ, x < 0) ∧ (∃ x : ℝ, x < 0) := by
  exact negateFalse (by simp only [ge_iff_le, not_forall, not_le]) exercise_A_9_1_a

abbrev NegativeRealExists := exercise_A_9_2_a

theorem exercise_A_9_2_b :
    ((¬ ∃ x : ℝ, x ≥ 0) ↔ ∀ x : ℝ, x < 0) ∧ ¬ (∀ x : ℝ, x < 0) := by
  exact negateTrue (by simp only [ge_iff_le, not_exists, not_le]) exercise_A_9_1_b

abbrev NotAllRealsAreNegative := exercise_A_9_2_b

theorem exercise_A_9_2_c :
    ((¬ ∀ x : ℝ, x ^ 2 ≥ 0) ↔ ∃ x : ℝ, x ^ 2 < 0) ∧ ¬ (∃ x : ℝ, x ^ 2 < 0) := by
  exact negateTrue (by simp only [ge_iff_le, not_forall, not_le]) exercise_A_9_1_c

abbrev NoNegativeRealSquare := exercise_A_9_2_c

theorem exercise_A_9_2_d :
    ((¬ ∀ x y : ℝ, x + y = 1) ↔ ∃ x y : ℝ, x + y ≠ 1) ∧
      (∃ x y : ℝ, x + y ≠ 1) := by
  exact negateFalse (by simp only [not_forall, ne_eq]) exercise_A_9_1_d

abbrev SomePairMissesOne := exercise_A_9_2_d

theorem exercise_A_9_2_e :
    ((¬ ∀ x : ℝ, ∃ y : ℝ, x + y = 1) ↔ ∃ x : ℝ, ∀ y : ℝ, x + y ≠ 1) ∧
      ¬ (∃ x : ℝ, ∀ y : ℝ, x + y ≠ 1) := by
  exact negateTrue (by simp only [not_forall, not_exists, ne_eq]) exercise_A_9_1_e

abbrev NoRealLacksComplementToOne := exercise_A_9_2_e

theorem exercise_A_9_2_f :
    ((¬ ∃ x : ℝ, ∀ y : ℝ, x + y = 1) ↔ ∀ x : ℝ, ∃ y : ℝ, x + y ≠ 1) ∧
      (∀ x : ℝ, ∃ y : ℝ, x + y ≠ 1) := by
  exact negateFalse (by simp only [not_exists, not_forall, ne_eq]) exercise_A_9_1_f

abbrev EachRealHasPartnerMissingOne := exercise_A_9_2_f

theorem exercise_A_9_2_g :
    ((¬ ∃ x y : ℝ, x + y = 1) ↔ ∀ x y : ℝ, x + y ≠ 1) ∧
      ¬ (∀ x y : ℝ, x + y ≠ 1) := by
  exact negateTrue (by simp only [not_exists, ne_eq]) exercise_A_9_1_g

abbrev NotEveryPairMissesOne := exercise_A_9_2_g

theorem exercise_A_9_3_a {α : Type*} (S : Set α) (P : α → Prop) :
    ((∀ s ∈ S, P s) ↔ ∀ s : S, P s) ∧
    ((¬ ∀ s ∈ S, P s) ↔ ∃ s ∈ S, ¬ P s) := by
  exact ⟨by simp only [SetCoe.forall], p988_l16 S P⟩

abbrev ProveOrDisproveBoundedUniversal := @exercise_A_9_3_a

theorem exercise_A_9_3_b {α : Type*} (S : Set α) (P : α → Prop) :
    ((∃ s ∈ S, P s) ↔ ∃ s : S, P s) ∧
    ((¬ ∃ s ∈ S, P s) ↔ ∀ s ∈ S, ¬ P s) := by
  exact ⟨by simp only [SetCoe.exists, exists_prop], p988_l25 S P⟩

abbrev ProveOrDisproveBoundedExistential := @exercise_A_9_3_b

theorem exercise_A_9_4 {α : Type*} (P : α → Prop) :
    (∀ s ∈ (∅ : Set α), P s) ∧ ¬ (∃ s ∈ (∅ : Set α), P s) := by
  exact ⟨Set.forall_mem_empty.mpr trivial, (p988_l25 ∅ P).mpr (fun _ h => False.elim h)⟩

abbrev QuantifiersOverEmptySet := @exercise_A_9_4

end Bruckner.ElementaryRealAnalysis.AppendixA
