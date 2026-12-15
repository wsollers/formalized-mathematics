import Bartle.RealAnalysis.AppendixA.Statements
import Bartle.RealAnalysis.Chapter01.Sets

/-! Appendix A: conditionals, their reversals and the biconditional. -/
namespace Bartle.RealAnalysis.AppendixA

abbrev p348_l26 (P Q : Prop) := P → Q

theorem p348_l34 (win buy : Prop) :
    (win ∧ ¬buy → ¬(win → buy)) ∧ (¬win → (win → buy)) :=
  ⟨fun h promise => h.2 (promise h.1), fun miss won => (miss won).elim⟩

theorem p348_l44 (P Q : Prop) : ¬(P → Q) ↔ P ∧ ¬Q := Classical.not_imp

theorem p348_l50 (P Q : Prop) : (P → Q) ↔ ¬(P ∧ ¬Q) := not_and_not_right.symm

theorem p348_l55 (P Q : Prop) : (P → Q) ↔ ¬P ∨ Q :=
  calc
    (P → Q) ↔ ¬(P ∧ ¬Q) := p348_l50 P Q
    _ ↔ ¬P ∨ ¬¬Q := p348_l10 P (¬Q)
    _ ↔ ¬P ∨ Q := or_congr Iff.rfl (p347_l42 Q).symm

theorem p349_l07 (P Q : Prop) : (P → Q) ↔ (¬Q → ¬P) := not_imp_not.symm

theorem p349_l15 {α : Type*} (city state : Set α) :
    city ⊆ state ↔ ∀ x, x ∉ state → x ∉ city :=
  ⟨fun h x => (p349_l07 _ _).mp (fun hx => h hx),
    fun h x => (p349_l07 _ _).mpr (h x)⟩

abbrev p349_l23 (P Q : Prop) := Q → P

theorem p349_l29 : ∃ P Q : Prop, (P → Q) ∧ (¬Q → ¬P) ∧ ¬p349_l23 P Q :=
  ⟨False, True, fun _ => trivial, fun _ h => h, fun h => h trivial⟩

theorem p349_l32 {α : Type*} (city state : Set α) (h : city ⊂ state) :
    city ⊆ state ∧ (∀ x, x ∉ state → x ∉ city) ∧
    ∃ x, x ∈ state ∧ x ∉ city ∧ ¬(x ∈ state → x ∈ city) := by
  obtain ⟨sub, x, hs, hc⟩ := (Chapter01.p013_l54 city state).mp h
  exact ⟨sub, (p349_l15 city state).mp sub, x, hs, hc, fun rev => hc (rev hs)⟩

theorem p349_l39 (P Q : Prop) : (P ↔ Q) ↔ (P → Q) ∧ (Q → P) := by
  rw [← iff_iff_implies_and_implies]

theorem p349_l46 (P Q : Prop) : (P ↔ Q) ↔ (P ∧ Q) ∨ (¬P ∧ ¬Q) :=
  iff_iff_and_or_not_and_not

abbrev MaterialConditional := @p348_l26
abbrev ConditionalPromise := @p348_l34
abbrev ConditionalFailure := @p348_l44
abbrev ConditionalExcludesCountercase := @p348_l50
abbrev ConditionalAsDisjunction := @p348_l55
abbrev ContrapositiveEquivalence := @p349_l07
abbrev OutsideStateOutsideCity := @p349_l15
abbrev ConverseConditional := @p349_l23
abbrev ConverseCountervaluation := @p349_l29
abbrev StateBeyondCity := @p349_l32
abbrev BiconditionalDirections := @p349_l39
abbrev BiconditionalTruthCases := @p349_l46

end Bartle.RealAnalysis.AppendixA
