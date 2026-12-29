import Laures.ABasicCourseInTopology.Chapter08.Regularity
import Mathlib.Tactic.FinCases

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open CategoryTheory
universe u
abbrev SheetLabel := Fin 3
abbrev SheetMap := SheetLabel → SheetLabel
def threeEntryMap (i j k : SheetLabel) : SheetMap := fun l => if l = 0 then i else if l = 1 then j else k
def cycle := threeEntryMap 1 2 0
def inverseCycle := threeEntryMap 2 0 1
def swapFirstTwo := threeEntryMap 1 0 2
def swapLastTwo := threeEntryMap 0 2 1
def intertwines (f a b : SheetMap) := ∀ i, f (a i) = b (f i)
instance (f a b : SheetMap) : Decidable (intertwines f a b) := by unfold intertwines; infer_instance

variable {B : Type u} [TopologicalSpace B] {b : B}
structure Diagram (P : Cover.{u,u} B) (a d : FundamentalGroup B b) (A D : SheetMap) where
  label : Fiber P.p b ≃ SheetLabel
  alongA : ∀ x, label (P.covering.monodromy a x) = A (label x)
  alongD : ∀ x, label (P.covering.monodromy d x) = D (label x)

abbrev figure_8_5 (P : Cover.{u,u} B) (a d : FundamentalGroup B b) :=
  Diagram P a d swapFirstTwo swapLastTwo
abbrev ChainDiagram := @figure_8_5
abbrev example_8_3_2_left (P : Cover.{u,u} B) (a d : FundamentalGroup B b) :=
  Diagram P a d cycle id
abbrev FirstTripleDiagram := @example_8_3_2_left
abbrev example_8_3_2_right (P : Cover.{u,u} B) (a d : FundamentalGroup B b) :=
  Diagram P a d swapLastTwo inverseCycle
abbrev SecondTripleDiagram := @example_8_3_2_right

variable {P Q : Cover.{u,u} B} {a d : FundamentalGroup B b} {A D U V : SheetMap}

def onLabels (F : Diagram P a d A D) (G : Diagram Q a d U V) (f : P ⟶ Q) : SheetMap :=
  G.label ∘ onFiber (P := P) (Q := Q) f.val f.property b ∘ F.label.symm

lemma intertwiner (F : Diagram P a d A D) (G : Diagram Q a d U V) (f : P ⟶ Q) :
    intertwines (onLabels F G f) A U ∧ intertwines (onLabels F G f) D V := by
  constructor
  · intro i
    obtain ⟨x,rfl⟩ := F.label.surjective i
    simp only [onLabels,Function.comp_apply,← F.alongA,Equiv.symm_apply_apply,
      ← p175_l14 f,G.alongA]
  · intro i
    obtain ⟨x,rfl⟩ := F.label.surjective i
    simp only [onLabels,Function.comp_apply,← F.alongD,Equiv.symm_apply_apply,
      ← p175_l14 f,G.alongD]

lemma reconstructTable (f : SheetMap) : threeEntryMap (f 0) (f 1) (f 2) = f := by funext i; fin_cases i <;> rfl

lemma trivialDeckFromTable (F : Diagram P a d A D) [ConnectedSpace P.total]
    (fixedLabelCriterion : ∀ i j k, intertwines (threeEntryMap i j k) A A → intertwines (threeEntryMap i j k) D D → i = 0) :
    Subsingleton (Deck P.p) := by
  have equalsIdentity (g : Deck P.p) : g = 1 := by
    let f : P ⟶ P := ⟨⟨g.val,g.val.continuous⟩,g.property⟩
    let inducedMap := onLabels F F f
    have intertwining := intertwiner F F f
    have fixesFirstLabel : inducedMap 0 = 0 := fixedLabelCriterion (inducedMap 0) (inducedMap 1) (inducedMap 2) (by rw [reconstructTable]; exact intertwining.1)
      (by rw [reconstructTable]; exact intertwining.2)
    exact deckDeterminedAt P.covering (F.label.symm 0).val
      (congrArg Subtype.val (F.label.injective (fixesFirstLabel.trans (F.label.apply_symm_apply _).symm)))
  exact ⟨fun g k => (equalsIdentity g).trans (equalsIdentity k).symm⟩

theorem exercise_8_1_134 (F : figure_8_5 P a d) [ConnectedSpace P.total] :
    Subsingleton (Deck P.p) := trivialDeckFromTable F (by decide)
abbrev ChainDeckTrivial := @exercise_8_1_134

theorem exercise_8_4_142 (F : example_8_3_2_left P a d) (G : example_8_3_2_right Q a d) :
    IsEmpty (P ≅ Q) := by
  refine ⟨fun i => ?_⟩
  let f := onLabels F G i.hom
  have fixedPointEquation := (intertwiner F G i.hom).2 0
  exact (show ∀ j, j ≠ inverseCycle j by decide) (f 0) fixedPointEquation
abbrev DifferentTripleTransports := @exercise_8_4_142

theorem exercise_8_5_145_regular (F : example_8_3_2_right P a d) : ¬ Regular P.p := by
  intro regular
  letI := regular.2.1
  letI := trivialDeckFromTable F (by decide)
  obtain ⟨g,deckEquation⟩ := regular.2.2 b (F.label.symm 0) (F.label.symm 1)
  rw [Subsingleton.elim g 1] at deckEquation
  exact zero_ne_one (F.label.symm.injective (Subtype.ext deckEquation) : (0 : SheetLabel) = 1)
abbrev SecondTripleNotRegular := @exercise_8_5_145_regular

theorem p184_l28 : intertwines inverseCycle cycle cycle ∧ intertwines inverseCycle id id ∧
    (∀ i, inverseCycle (inverseCycle (inverseCycle i)) = i) ∧ ∀ i j, j = i ∨ j = inverseCycle i ∨ j = inverseCycle (inverseCycle i) := by
  decide
abbrev BackwardCycleActsTransitively := p184_l28

-- In degree three, an intransitive action has a singleton orbit.
def matchesStandardPair (f u v : SheetMap) := intertwines f u cycle ∧ intertwines f v id ∨
  intertwines f u swapLastTwo ∧ intertwines f v inverseCycle
instance (f u v : SheetMap) : Decidable (matchesStandardPair f u v) := by unfold matchesStandardPair; infer_instance

def isPermutationTable (u : SheetMap) := (∀ i, u i = i) ∨ (∀ i, u i = cycle i) ∨ (∀ i, u i = inverseCycle i) ∨
  (∀ i, u i = swapFirstTwo i) ∨ (∀ i, u i = swapLastTwo i) ∨ (∀ i, u i = threeEntryMap 2 1 0 i)
instance (u : SheetMap) : Decidable (isPermutationTable u) := by unfold isPermutationTable; infer_instance

theorem enumeratePermutations (p : Equiv.Perm SheetLabel) : isPermutationTable p := by
  have exhaustive : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → isPermutationTable (threeEntryMap i j k) := by decide
  rw [← reconstructTable p]
  exact exhaustive _ _ _ (p.injective.ne (by decide)) (p.injective.ne (by decide))
    (p.injective.ne (by decide))

theorem p189_l07 (u v : Equiv.Perm SheetLabel)
    (kleinRelation : ∀ i, v (u (v i)) = u i) (noCommonFixedPoint : ∀ i, u i ≠ i ∨ v i ≠ i) :
    ∃ f : SheetMap, Function.Bijective f ∧ matchesStandardPair f u v := by
  have classifyPairs (r s : SheetMap) (firstTable : isPermutationTable r) (secondTable : isPermutationTable s)
      (relation : ∀ i, s (r (s i)) = r i) (movesEveryLabel : ∀ i, r i ≠ i ∨ s i ≠ i) :
      matchesStandardPair id r s ∨ matchesStandardPair cycle r s ∨ matchesStandardPair inverseCycle r s ∨ matchesStandardPair swapFirstTwo r s ∨
      matchesStandardPair swapLastTwo r s ∨ matchesStandardPair (threeEntryMap 2 1 0) r s := by
    rcases firstTable with row|row|row|row|row|row <;>
      rcases secondTable with column|column|column|column|column|column <;>
      rw [funext row,funext column] at relation movesEveryLabel ⊢ <;>
      revert relation movesEveryLabel <;> decide
  rcases classifyPairs u v (enumeratePermutations u) (enumeratePermutations v) kleinRelation noCommonFixedPoint with
    matchPair|matchPair|matchPair|matchPair|matchPair|matchPair <;>
    refine ⟨_,?_,matchPair⟩ <;> unfold Function.Bijective Function.Injective Function.Surjective <;> decide
abbrev TwoTransitiveKleinTables := @p189_l07
end Laures.ABasicCourseInTopology.Chapter08
