import Mathlib.ModelTheory.Complexity

noncomputable section
namespace Enderton.AMathematicalIntroductionToLogic.Chapter02

open FirstOrder FirstOrder.Language
universe u v
variable {L : Language.{u,u}} {V W : Type*} {M N : Type*}
  [L.Structure M] [L.Structure N]

abbrev p087_l13 (L : Language) (V : Type*) := L.Term V
abbrev TermSyntax := @p087_l13

abbrev p088_l15 (L : Language) (V : Type*) := L.Formula V
abbrev FormulaSyntax := @p088_l15

structure p094_l04 (L : Language) where
  carrier : Type v
  inhabitedCarrier : Nonempty carrier
  interpretation : L.Structure carrier
abbrev Interpretation := @p094_l04

abbrev p096_l12 (t : L.Term V) (s : V → M) := t.realize s
abbrev TermValue := @p096_l12

abbrev p097_l04 (p : L.Formula V) (s : V → M) := p.Realize s
abbrev Satisfaction := @p097_l04

theorem theorem_22A [DecidableEq V] (p : L.BoundedFormula V 0) (s t : V → M)
    (agree : ∀ x ∈ p.freeVarFinset, s x = t x) :
    p.Realize s default ↔ p.Realize t default := by
  have hs := BoundedFormula.realize_restrictFreeVar (φ := p) (f := id)
    (v := fun a => s a.val) (xs := default) s (fun _ => rfl)
  have ht := BoundedFormula.realize_restrictFreeVar (φ := p) (f := id)
    (v := fun a => s a.val) (xs := default) t (fun a => agree a.val a.property)
  exact hs.symm.trans ht
abbrev AgreementOnFreeVariables := @theorem_22A

theorem corollary_22B (p : L.Sentence) (M : Type*) [L.Structure M] :
    (∀ s : Empty → M, Formula.Realize p s) ∨ (∀ s : Empty → M, ¬ Formula.Realize p s) := by
  rcases Classical.em (Formula.Realize p (default : Empty → M)) with h | h
  · exact Or.inl fun s => by rw [Subsingleton.elim s default]; exact h
  · exact Or.inr fun s => by rw [Subsingleton.elim s default]; exact h
abbrev SentenceDichotomy := @corollary_22B

theorem p100_l42 (p q : L.Formula V) (s : V → M) :
    (p ⊓ q).Realize s ↔ p.Realize s ∧ q.Realize s := Formula.realize_inf
abbrev ConjunctionTruth := @p100_l42

def p101_l16 (Γ : Set (L.Formula V)) (p : L.Formula V) : Prop :=
  ∀ (A : Type u) [Nonempty A] [L.Structure A] (s : V → A),
    (∀ q ∈ Γ, q.Realize s) → p.Realize s
abbrev Consequence := @p101_l16

def p101_l24 (p q : L.Formula V) := p101_l16 {p} q ∧ p101_l16 {q} p
abbrev LogicalEquivalence := @p101_l24

def p101_l26 (p : L.Formula V) := p101_l16 ∅ p
abbrev Valid := @p101_l26

theorem corollary_22C (T : L.Theory) (p : L.Sentence) :
    T ⊨ᵇ p ↔ ∀ A : Theory.ModelType.{u,u,u} T, A ⊨ p := Theory.models_sentence_iff
abbrev ModelsDetermineConsequence := @corollary_22C

theorem p101_l45 (p : L.Formula V) : p101_l26 (p.not.not.imp p) := by
  intro A inst str s _
  rw [Formula.realize_imp, Formula.realize_not, Formula.realize_not]
  exact Classical.byContradiction
abbrev DoubleNegation := @p101_l45

theorem corollary_22D (e : M ≃[L] N) : M ≅[L] N := StrongHomClass.elementarilyEquivalent e
abbrev IsomorphismPreservesTheory := @corollary_22D

theorem exercise_2_2_1_a (Γ : Set (L.Formula V)) (p q : L.Formula V) :
    p101_l16 (insert p Γ) q ↔ p101_l16 Γ (p.imp q) := by
  constructor
  · intro h A inst str s hs
    rw [Formula.realize_imp]
    intro hp
    apply h A s
    intro r hr
    rcases Set.mem_insert_iff.mp hr with rfl | hr
    · exact hp
    · exact hs r hr
  · intro h A inst str s hs
    exact Formula.realize_imp.mp (h A s (fun r hr => hs r (Set.mem_insert_of_mem _ hr)))
      (hs p (Set.mem_insert p Γ))
abbrev ConditionalConsequence := @exercise_2_2_1_a

theorem exercise_2_2_1_b (p q : L.Formula V) : p101_l24 p q ↔ p101_l26 (p.iff q) := by
  constructor
  · intro h A inst str s _
    rw [Formula.realize_iff]
    constructor
    · intro hp
      apply h.1 A s
      intro r hr
      rw [Set.mem_singleton_iff.mp hr]
      exact hp
    · intro hq
      apply h.2 A s
      intro r hr
      rw [Set.mem_singleton_iff.mp hr]
      exact hq
  · intro h
    constructor
    · intro A inst str s hs
      exact (Formula.realize_iff.mp (h A s (by simp))).mp (hs p rfl)
    · intro A inst str s hs
      exact (Formula.realize_iff.mp (h A s (by simp))).mpr (hs q rfl)
abbrev ValidBiconditional := @exercise_2_2_1_b

inductive p124_l18 (Γ Λ : Set (L.Formula V)) : L.Formula V → Prop where
  | initial {p} : p ∈ Γ ∪ Λ → p124_l18 Γ Λ p
  | mp {p q} : p124_l18 Γ Λ (p.imp q) → p124_l18 Γ Λ p → p124_l18 Γ Λ q
abbrev Generated := @p124_l18

theorem p124_l36 {Γ Λ D : Set (L.Formula V)} (base : Γ ∪ Λ ⊆ D)
    (mp : ∀ p q : L.Formula V, p.imp q ∈ D → p ∈ D → q ∈ D)
    {q : L.Formula V} (h : p124_l18 Γ Λ q) : q ∈ D := by
  induction h with
  | initial h => exact base h
  | mp _ _ hi hj => exact mp _ _ hi hj
abbrev DeductionInduction := @p124_l36

theorem lemma_25B (t : L.Term V) (σ : V → L.Term W) (s : W → M) :
    (t.subst σ).realize s = t.realize (fun x => (σ x).realize s) := Term.realize_subst
abbrev TermSubstitution := @lemma_25B

theorem p146_l34 {n : ℕ} (p : L.BoundedFormula V n) (σ : V → L.Term W) (s : W → M) (b : Fin n → M) :
    (p.subst σ).Realize s b ↔ p.Realize (fun x => (σ x).realize s) b :=
  BoundedFormula.realize_subst
abbrev SemanticSubstitution := @p146_l34

theorem compactness_a_sentences (T : L.Theory) (p : L.Sentence) (h : T ⊨ᵇ p) :
    ∃ F : Finset L.Sentence, (F : L.Theory) ⊆ T ∧ (F : L.Theory) ⊨ᵇ p :=
  Theory.models_iff_finset_models.mp h
abbrev FiniteSentenceSupport := @compactness_a_sentences

theorem p155_l08 (T : L.Theory) : T.IsSatisfiable ↔ T.IsFinitelySatisfiable :=
  Theory.isSatisfiable_iff_isFinitelySatisfiable
abbrev SentenceCompactness := @p155_l08

abbrev p173_l18 (p : L.BoundedFormula V 0) := p.IsPrenex
abbrev Prenex := @p173_l18

theorem p173_l21 (p : L.BoundedFormula V 0) : ∃ q, p173_l18 q ∧ (p ⇔[∅] q) :=
  ⟨p.toPrenex, p.toPrenex_isPrenex, p.iff_toPrenex⟩
abbrev PrenexNormalForm := @p173_l21

end Enderton.AMathematicalIntroductionToLogic.Chapter02
