import Halmos.NaiveSetTheory.Section17.Criteria

/-! Sequences on predecessor segments and transfinite recursion. -/
namespace Halmos.NaiveSetTheory.Section18
universe u v
variable {W : Type u} {X : Type v} [PartialOrder W]

abbrev definition_P078L011 (a : W) (X : Type v) := Set.Iio a → X
abbrev SequenceOfOrderTypePoint := @definition_P078L011

def NaturalSegmentEquiv (n : ℕ) : Set.Iio (n : WithTop ℕ) ≃ Fin n where
  toFun a := ⟨a.val.untop (ne_top_of_lt a.property), by
    apply WithTop.coe_lt_coe.mp
    rw [WithTop.coe_untop]
    exact a.property⟩
  invFun a := ⟨a.val, WithTop.coe_lt_coe.mpr a.isLt⟩
  left_inv a := by apply Subtype.ext; exact WithTop.coe_untop _ _
  right_inv a := by apply Fin.ext; rfl

def OmegaSegmentEquiv : Set.Iio (⊤ : WithTop ℕ) ≃ ℕ where
  toFun a := a.val.untop (ne_top_of_lt a.property)
  invFun a := ⟨a, WithTop.coe_lt_top a⟩
  left_inv a := by apply Subtype.ext; exact WithTop.coe_untop _ _
  right_inv a := WithTop.untop_coe _ _

theorem theorem_P078L012 (X : Type v) :
    (∀ n : ℕ, Nonempty ((Set.Iio (n : WithTop ℕ) → X) ≃ (Fin n → X))) ∧
    Nonempty ((Set.Iio (⊤ : WithTop ℕ) → X) ≃ (ℕ → X)) :=
  ⟨fun n => ⟨Equiv.arrowCongr (NaturalSegmentEquiv n) (Equiv.refl X)⟩,
    ⟨Equiv.arrowCongr OmegaSegmentEquiv (Equiv.refl X)⟩⟩
abbrev NaturalTypedSequencesRecoverSequences := theorem_P078L012

abbrev notation_P078L017 (U : W → X) (a : W) := (Set.Iio a).restrict U
abbrev PredecessorRestrictionNotation := @notation_P078L017

abbrev definition_P078L018 (W : Type u) (X : Type v) [PartialOrder W] :=
  (a : W) → (Set.Iio a → X) → X
abbrev SequenceFunction := definition_P078L018

def SequenceGraph (s : Σ a : W, Set.Iio a → X) : Set (W × X) :=
  Set.range (fun b : Set.Iio s.1 => (b.val,s.2 b))

theorem SequenceGraphInjective [IsWellOrder W (· < ·)] :
    Function.Injective (SequenceGraph (W := W) (X := X)) := by
  rintro ⟨a,t⟩ ⟨b,s⟩ he
  have hab : a = b := by
    rcases trichotomous_of (· < ·) a b with h | h | h
    · have hm : (a,s ⟨a,h⟩) ∈ SequenceGraph ⟨a,t⟩ := by
        rw [he]
        exact ⟨⟨a,h⟩,rfl⟩
      obtain ⟨c,hc⟩ := hm
      have hv : c.val = a := congrArg Prod.fst hc
      exact False.elim (lt_irrefl a (lt_of_eq_of_lt hv.symm c.property))
    · exact h
    · have hm : (b,t ⟨b,h⟩) ∈ SequenceGraph ⟨b,s⟩ := by
        rw [← he]
        exact ⟨⟨b,h⟩,rfl⟩
      obtain ⟨c,hc⟩ := hm
      have hv : c.val = b := congrArg Prod.fst hc
      exact False.elim (lt_irrefl b (lt_of_eq_of_lt hv.symm c.property))
  subst b
  congr 1
  funext c
  have hm : (c.val,t c) ∈ SequenceGraph ⟨a,s⟩ := he ▸ Set.mem_range_self c
  obtain ⟨d,hd⟩ := hm
  have hv : d = c := Subtype.ext (congrArg Prod.fst hd)
  subst d
  exact (congrArg Prod.snd hd).symm

theorem theorem_P079L007 [WellFoundedLT W] (f : SequenceFunction W X)
    (U V : W → X)
    (hU : ∀ a, U a = f a (PredecessorRestrictionNotation U a))
    (hV : ∀ a, V a = f a (PredecessorRestrictionNotation V a)) : U = V := by
  funext a
  apply wellFounded_lt.induction a
  intro a ih
  rw [hU, hV]
  congr 1
  funext b
  exact ih b b.property
abbrev TransfiniteRecursionUnique := @theorem_P079L007

def definition_P079L010 (f : SequenceFunction W X) (A : Set (W × X)) : Prop :=
  ∀ a (t : Set.Iio a → X), (∀ b, (b.val, t b) ∈ A) → (a, f a t) ∈ A
abbrev SequenceRuleClosedRelation := @definition_P079L010

def definition_P079L013 (f : SequenceFunction W X) : Set (W × X) :=
  ⋂₀ {A | SequenceRuleClosedRelation f A}
abbrev LeastSequenceRuleClosedRelation := @definition_P079L013

theorem prose_candidate_P079L014 (f : SequenceFunction W X) :
    SequenceRuleClosedRelation f (LeastSequenceRuleClosedRelation f) ∧
    (∀ A, SequenceRuleClosedRelation f A → LeastSequenceRuleClosedRelation f ⊆ A) ∧
    SequenceRuleClosedRelation f Set.univ := by
  refine ⟨?_, fun A hA p hp => hp A hA, fun _ _ _ => Set.mem_univ _⟩
  intro a t ht A hA
  exact hA a t (fun b => ht b A hA)
abbrev LeastSequenceRuleRelationClosed := @prose_candidate_P079L014

noncomputable def RecursionSolution [WellFoundedLT W] (f : SequenceFunction W X) : W → X :=
  wellFounded_lt.fix (fun a ih => f a (fun b => ih b b.property))

theorem RecursionSolutionEquation [WellFoundedLT W] (f : SequenceFunction W X) (a : W) :
    RecursionSolution f a = f a (PredecessorRestrictionNotation (RecursionSolution f) a) :=
  WellFounded.fix_eq _ _ _

theorem LeastSequenceRuleGraph [WellFoundedLT W] (f : SequenceFunction W X) :
    LeastSequenceRuleClosedRelation f = {p | p.2 = RecursionSolution f p.1} := by
  apply Set.Subset.antisymm
  · apply (LeastSequenceRuleRelationClosed f).2.1
    intro a t ht
    change f a t = RecursionSolution f a
    rw [RecursionSolutionEquation]
    congr 1
    funext b
    exact ht b
  · rintro ⟨a,x⟩ (hx : x = RecursionSolution f a)
    subst x
    apply wellFounded_lt.induction a
    intro a ih
    rw [RecursionSolutionEquation]
    exact (LeastSequenceRuleRelationClosed f).1 a _ (fun b => ih b b.property)

theorem prose_candidate_P079L019 [WellFoundedLT W] (f : SequenceFunction W X) (a : W) :
    ∃! x, (a,x) ∈ LeastSequenceRuleClosedRelation f := by
  rw [LeastSequenceRuleGraph]
  exact ⟨RecursionSolution f a, rfl, fun _ h => h⟩
abbrev LeastSequenceRuleRelationUniqueValues := @prose_candidate_P079L019

theorem theorem_P078L023 [WellFoundedLT W] (f : SequenceFunction W X) :
    ∃! U : W → X, ∀ a, U a = f a (PredecessorRestrictionNotation U a) :=
  ⟨RecursionSolution f, RecursionSolutionEquation f,
    fun V hV => TransfiniteRecursionUnique f V _ hV (RecursionSolutionEquation f)⟩
abbrev TransfiniteRecursion := @theorem_P078L023

noncomputable abbrev prose_candidate_P079L031 := @RecursionSolution
noncomputable abbrev DefinitionByTransfiniteInduction := @prose_candidate_P079L031

end Halmos.NaiveSetTheory.Section18
