import Mathlib.Computability.Halting
import Mathlib.Computability.Reduce
import Mathlib.ModelTheory.Complexity

noncomputable section
namespace Enderton.AMathematicalIntroductionToLogic.Chapter03

open FirstOrder FirstOrder.Language Nat.Partrec.Code
open Nat.Partrec (Code)

def p203_l40 {L : Language} (T : L.Theory) : Prop :=
  ∀ p : L.BoundedFormula ℕ 0, ∃ q : L.BoundedFormula ℕ 0, q.IsQF ∧ (p ⇔[T] q)
abbrev EliminatesQuantifiers := @p203_l40

def p214_l16 (D : Set ℕ) := ∃ p : ℕ, 0 < p ∧ ∀ n, n ∈ D ↔ n + p ∈ D
abbrev PeriodicSet := @p214_l16

def p214_l17 (D : Set ℕ) := ∃ M p : ℕ, 0 < M ∧ 0 < p ∧ ∀ n > M, n ∈ D ↔ n + p ∈ D
abbrev EventuallyPeriodic := @p214_l17

theorem p214_l27_complement {D : Set ℕ} (h : p214_l17 D) : p214_l17 Dᶜ := by
  obtain ⟨M, p, hm, hp, step⟩ := h
  exact ⟨M, p, hm, hp, fun n hn => not_congr (step n hn)⟩
abbrev ComplementPeriod := @p214_l27_complement

theorem theorem_35F {α : Type*} [Primcodable α] (R : α → Prop) :
    ComputablePred R ↔ REPred R ∧ REPred (fun a => ¬ R a) :=
  ComputablePred.computable_iff_re_compl_re'
abbrev ComplementaryEnumeration := @theorem_35F

theorem corollary_36G : ¬ ComputablePred (fun a : Code × ℕ => (eval a.1 a.2).Dom) := by
  intro h
  apply ComputablePred.halting_problem 0
  exact ComputablePred.computable_of_manyOneReducible
    ⟨fun c => (c, 0), Computable.id.pair (Computable.const 0), fun _ => Iff.rfl⟩ h
abbrev HaltingRelationUndecidable := @corollary_36G

theorem theorem_36H {α : Type*} [Primcodable α] (R : α → Prop) :
    REPred R ↔ ∃ f : α →. Unit, Partrec f ∧ ∀ a, R a ↔ (f a).Dom := by
  constructor
  · intro h
    exact ⟨fun a => Part.assert (R a) (fun _ => Part.some ()), h, fun _ =>
      ⟨fun ha => ⟨ha, trivial⟩, fun ha => ha.elim (fun h _ => h)⟩⟩
  · rintro ⟨f, hf, he⟩
    exact hf.dom_re.of_eq fun a => (he a).symm
abbrev SemidecisionDomain := @theorem_36H

theorem lemma_36I_a {A B : ℕ → Prop} (h : ManyOneReducible A B) (hb : ComputablePred B) :
    ComputablePred A := ComputablePred.computable_of_manyOneReducible h hb
abbrev RecursivePullback := @lemma_36I_a

theorem lemma_36I_b {A B : ℕ → Prop} (h : ManyOneReducible A B) (hb : REPred B) : REPred A := by
  obtain ⟨f, hf, equiv⟩ := h
  obtain ⟨g, hg, dom⟩ := (theorem_36H B).mp hb
  exact (theorem_36H A).mpr ⟨fun x => g (f x), hg.comp hf, fun x => (equiv x).trans (dom _)⟩
abbrev EnumerablePullback := @lemma_36I_b

theorem theorem_36J (C : Set Code) (extensional : ∀ c d, eval c = eval d → (c ∈ C ↔ d ∈ C)) :
    ComputablePred (fun c => c ∈ C) ↔ C = ∅ ∨ C = Set.univ :=
  ComputablePred.rice₂ C extensional
abbrev RiceIndexTheorem := @theorem_36J

end Enderton.AMathematicalIntroductionToLogic.Chapter03
