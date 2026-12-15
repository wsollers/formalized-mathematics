import Bartle.RealAnalysis.AppendixA.Implications
import Mathlib.Order.Interval.Set.Basic

/-! Appendix A: the domain, dependence on earlier variables and negation. -/
namespace Bartle.RealAnalysis.AppendixA
open Set

theorem p349_l57 {M : Type*} [Monoid M] (x : M) : x ^ 2 = 1 ↔ x * x = 1 := by
  rw [pow_two]

abbrev p350_l24 {α : Type*} (P : α → Prop) := ∀ x, P x
abbrev p350_l25 {α : Type*} (P : α → Prop) := ∃ x, P x

theorem p350_l10 : ¬∀ x : ℤ, x ^ 2 = 1 := fun h => p347_l21.2 (h 3)

theorem p350_l12 :
    (∃ x : ℤ, x ^ 2 = 1) ∧ (1 : ℤ) ^ 2 = 1 ∧ (-1 : ℤ) ^ 2 = 1 :=
  ⟨⟨1, p347_l21.1⟩, p347_l21.1, by norm_num⟩

theorem p350_l38_i : ∀ x : ℤ, ∃ y : ℤ, x + y = 0 :=
  fun x => ⟨-x, add_neg_cancel x⟩

theorem p350_l46_ii : ¬∃ y : ℤ, ∀ x : ℤ, x + y = 0 := by
  rintro ⟨y, h⟩
  have h₂ := h 2
  have h₃ := h 3
  omega

theorem p350_l52 :
    ¬∀ R : ℤ → ℤ → Prop, (∀ x, ∃ y, R x y) ↔ (∃ y, ∀ x, R x y) :=
  fun h => p350_l46_ii ((h (fun x y => x + y = 0)).mp p350_l38_i)

theorem p350_l57 :
    (∀ x y : ℤ, x + y = 0 ↔ y = -x) ∧
    (∀ y : ℤ, 2 + y = 0 ↔ y = -2) ∧ (∀ y : ℤ, 3 + y = 0 ↔ y = -3) := by
  have h : ∀ x y : ℤ, x + y = 0 ↔ y = -x := fun x y => by
    rw [add_comm, add_eq_zero_iff_eq_neg]
  exact ⟨h, h 2, h 3⟩

theorem p351_l14 {α : Type*} (P : α → Prop) : (¬∀ x, P x) ↔ ∃ x, ¬P x :=
  not_forall

theorem p351_l16 {α : Type*} (P : α → Prop) : (¬∃ x, P x) ↔ ∀ x, ¬P x :=
  not_exists

theorem p351_l06_a {α : Type*} (A : Set α) (P : α → Prop) :
    (¬∀ x ∈ A, P x) ↔ ∃ x ∈ A, ¬P x :=
  (p351_l14 (fun x => x ∈ A → P x)).trans (exists_congr fun x => p348_l44 _ _)

theorem p351_l10_b {α : Type*} (A : Set α) (P : α → Prop) :
    (¬∃ y ∈ A, P y) ↔ ∀ y ∈ A, ¬P y :=
  (p351_l16 (fun y => y ∈ A ∧ P y)).trans (forall_congr' fun _ => not_and)

theorem p351_l21 :
    (¬∀ x : ℤ, ∃ y : ℤ, x + y = 0) ↔ ∃ x : ℤ, ∀ y : ℤ, x + y ≠ 0 :=
  calc
    (¬∀ x : ℤ, ∃ y : ℤ, x + y = 0) ↔ ∃ x : ℤ, ¬∃ y : ℤ, x + y = 0 := p351_l14 _
    _ ↔ ∃ x : ℤ, ∀ y : ℤ, ¬(x + y = 0) := exists_congr fun _ => p351_l16 _
    _ ↔ ∃ x : ℤ, ∀ y : ℤ, x + y ≠ 0 := Iff.rfl

theorem p351_l32 : ¬∃ x : ℤ, ∀ y : ℤ, x + y ≠ 0 :=
  fun h => p351_l21.mpr h p350_l38_i

theorem p351_l35 :
    (¬∃ y : ℤ, ∀ x : ℤ, x + y = 0) ↔ ∀ y : ℤ, ∃ x : ℤ, x + y ≠ 0 :=
  calc
    (¬∃ y : ℤ, ∀ x : ℤ, x + y = 0) ↔ ∀ y : ℤ, ¬∀ x : ℤ, x + y = 0 := p351_l16 _
    _ ↔ ∀ y : ℤ, ∃ x : ℤ, ¬(x + y = 0) := forall_congr' fun _ => p351_l14 _
    _ ↔ ∀ y : ℤ, ∃ x : ℤ, x + y ≠ 0 := Iff.rfl

theorem p351_l45 :
    (∀ y : ℤ, ∃ x : ℤ, x + y ≠ 0) ∧ (∀ y : ℤ, (1 - y) + y ≠ 0) ∧
    ¬∃ x : ℤ, ∀ y : ℤ, x + y ≠ 0 :=
  ⟨p351_l35.mp p350_l46_ii, fun y => by omega, p351_l32⟩

theorem p351_l47 (A : Set ℝ) :
    (¬∀ δ : ℝ, 0 < δ → ∃ y ∈ A, y ∈ Ioo (-δ) δ) ↔
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ A, y ∉ Ioo (-δ) δ :=
  (p351_l06_a (Ioi (0 : ℝ)) (fun δ => ∃ y ∈ A, y ∈ Ioo (-δ) δ)).trans
    (exists_congr fun δ => and_congr Iff.rfl (p351_l10_b A (fun y => y ∈ Ioo (-δ) δ)))

theorem p352_l08 (A : Set ℝ) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ A, y ∉ Ioo (-δ) δ) ↔
    ∃ δ : ℝ, 0 < δ ∧ A ∩ Ioo (-δ) δ = ∅ := by
  refine exists_congr fun δ => and_congr Iff.rfl ?_
  calc
    (∀ y ∈ A, y ∉ Ioo (-δ) δ) ↔ ¬(A ∩ Ioo (-δ) δ).Nonempty :=
      (p351_l10_b A (fun y => y ∈ Ioo (-δ) δ)).symm
    _ ↔ A ∩ Ioo (-δ) δ = ∅ := Set.not_nonempty_iff_eq_empty

abbrev SquareInContext := @p349_l57
abbrev UniversalQuantifier := @p350_l24
abbrev ExistentialQuantifier := @p350_l25
abbrev NotEverySquareIsOne := @p350_l10
abbrev BothUnitSquareWitnesses := @p350_l12
abbrev DependentAdditiveInverse := @p350_l38_i
abbrev NoUniformAdditiveInverse := @p350_l46_ii
abbrev MixedQuantifiersDoNotCommute := @p350_l52
abbrev ForcedInverseValues := @p350_l57
abbrev NegateUniversal := @p351_l14
abbrev NegateExistential := @p351_l16
abbrev CounterexampleInDomain := @p351_l06_a
abbrev ExcludeEveryCandidate := @p351_l10_b
abbrev NegateDependentCancellation := @p351_l21
abbrev NoUniversalNoncanceller := @p351_l32
abbrev NegateUniformCancellation := @p351_l35
abbrev DependentNoncanceller := @p351_l45
abbrev MissingSymmetricInterval := @p351_l47
abbrev EmptySymmetricIntersection := @p352_l08

end Bartle.RealAnalysis.AppendixA
