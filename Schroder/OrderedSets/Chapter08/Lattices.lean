import Mathlib.Topology.Order
import Schroder.OrderedSets.Chapter04.Retractions
import Schroder.OrderedSets.Chapter03.Bounds
import Mathlib.Order.FixedPoints
import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.Sublattice
import Mathlib.SetTheory.Cardinal.SchroederBernstein

namespace Schroder.OrderedSets.Chapter08

open Set Chapter01
variable {P : Type*} [PartialOrder P]

abbrev definition_8_1 (L : Type*) := Lattice L
abbrev LatticeStructure := definition_8_1

abbrev p210_l16 (L : Type*) := CompleteLattice L
abbrev CompleteLatticeStructure := p210_l16

theorem example_8_2_2 (X : Type*) : Nonempty (CompleteLattice (Set X)) := ⟨inferInstance⟩
abbrev CompletePowerset := example_8_2_2

theorem proposition_8_5 (L : Type*) [CompleteLattice L] :
    (∃ a : L, IsTop a) ∧ ∃ b : L, IsBot b := ⟨⟨⊤, fun _ => le_top⟩, ⟨⊥, fun _ => bot_le⟩⟩
abbrev CompleteLatticeEndpoints := proposition_8_5

theorem proposition_8_7 (h : ∀ A : Set P, ∃ x, IsLUB A x) :
    ∀ A : Set P, (∃ x, IsLUB A x) ∧ ∃ y, IsGLB A y := by
  intro A
  obtain ⟨y, hy⟩ := h (lowerBounds A)
  exact ⟨h A, y, fun _ ha => hy.2 (fun _ hl => hl ha), hy.1⟩
abbrev SupremaSupplyInfima := @proposition_8_7

theorem theorem_8_10_forward (L : Type*) [CompleteLattice L] : definition_1_18 L := by
  intro f hf
  let g : L →o L := ⟨f, hf⟩
  exact ⟨g.lfp, g.isFixedPt_lfp⟩
abbrev TarskiExistence := theorem_8_10_forward

theorem theorem_8_10_fixed {L : Type*} [CompleteLattice L] (f : L →o L) :
    Nonempty (CompleteLattice (Function.fixedPoints f)) := ⟨inferInstance⟩
abbrev TarskiFixedLattice := @theorem_8_10_fixed

abbrev definition_8_11 (P : Type*) := Preorder P
abbrev PreorderStructure := definition_8_11

theorem example_8_12 : (∀ A : Set P, p020_l45 A A) ∧
    ∀ A B C : Set P, p020_l45 A B → p020_l45 B C → p020_l45 A C :=
  ⟨proposition_1_3.1, proposition_1_3.2.1⟩
abbrev DominationPreorder := @example_8_12

theorem theorem_8_14 {A B : Type*} {f : A → B} {g : B → A}
    (hf : Function.Injective f) (hg : Function.Injective g) : ∃ h : A → B, Function.Bijective h :=
  Function.Embedding.schroeder_bernstein hf hg
abbrev CantorSchroederBernstein := @theorem_8_14

def definition_8_16 (P : Type*) [PartialOrder P] : Prop :=
  ∀ A : Set P, BddAbove A → A.Nonempty → ∃ x, IsLUB A x
abbrev BoundedNonemptyJoins := @definition_8_16

def definition_8_21 (P : Type*) [PartialOrder P] : Set (Set P) :=
  {A | A = lowerBounds (upperBounds A)}
abbrev MacNeilleCuts := @definition_8_21

theorem theorem_8_23_principal (x : P) : Iic x ∈ definition_8_21 P := by
  change Iic x = lowerBounds (upperBounds (Iic x))
  ext y
  exact ⟨fun h _ hu => hu h, fun h => h (show x ∈ upperBounds (Iic x) from fun _ hz => hz)⟩
abbrev PrincipalCut := @theorem_8_23_principal

def definition_8_28 (x : P) : Prop := ∀ A : Set P, IsLUB A x → x ∈ A
abbrev CompletelyJoinIrreducible := @definition_8_28

def p224_l12 (x : P) : Prop := ∀ A : Set P, IsGLB A x → x ∈ A
abbrev CompletelyMeetIrreducible := @p224_l12

abbrev definition_8_35 (L : Type*) := DistribLattice L
abbrev DistributiveStructure := definition_8_35

theorem example_8_36_1 (X : Type*) : Nonempty (DistribLattice (Set X)) := ⟨inferInstance⟩
abbrev PowersetDistributive := example_8_36_1

abbrev definition_8_38 (A : Set P) := IsLowerSet A
abbrev DownSet := @definition_8_38

variable {L : Type*} [Lattice L]

theorem lemma_8_41_1 (a b c : L) : (a ⊓ b) ⊔ (a ⊓ c) ≤ a ⊓ (b ⊔ c) :=
  sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)
abbrev MeetOverJoinInequality := @lemma_8_41_1

theorem lemma_8_41_2 (a b c : L) : a ⊔ (b ⊓ c) ≤ (a ⊔ b) ⊓ (a ⊔ c) :=
  le_inf (sup_le_sup_left inf_le_left _) (sup_le_sup_left inf_le_right _)
abbrev JoinOverMeetInequality := @lemma_8_41_2

theorem lemma_8_41_3 (a b : L) : a ⊔ b = b ⊔ a ∧ a ⊓ b = b ⊓ a := ⟨sup_comm a b, inf_comm a b⟩
abbrev CommutativeOperations := @lemma_8_41_3

theorem lemma_8_41_4 (a b c : L) : (a ⊔ b) ⊔ c = a ⊔ (b ⊔ c) ∧ (a ⊓ b) ⊓ c = a ⊓ (b ⊓ c) :=
  ⟨sup_assoc a b c, inf_assoc a b c⟩
abbrev AssociativeOperations := @lemma_8_41_4

theorem lemma_8_41_5 (a b : L) : (a = a ⊔ b ↔ b ≤ a) ∧ (a = a ⊓ b ↔ a ≤ b) :=
  ⟨eq_comm.trans sup_eq_left, eq_comm.trans inf_eq_left⟩
abbrev AbsorptionTests := @lemma_8_41_5

abbrev definition_8_43 (L : Type*) [Lattice L] := Sublattice L
abbrev ClosedUnderBothOperations := @definition_8_43

theorem theorem_8_23_order (x y : P) :
    (⟨Iic x, theorem_8_23_principal x⟩ : definition_8_21 P) ≤
      ⟨Iic y, theorem_8_23_principal y⟩ ↔ x ≤ y := Iic_subset_Iic
abbrev PrincipalCutsReflectOrder := @theorem_8_23_order

def p224_l14 (x : P) : Prop := definition_8_28 x ∨ p224_l12 x
abbrev IrreduciblePoint := @p224_l14

def definition_8_20 (P L : Type*) [PartialOrder P] [CompleteLattice L] : Prop := Nonempty (P ↪o L)
abbrev Completion := @definition_8_20

def definition_8_25 (S : Set P) : Prop := ∀ x : P, ∃ A ⊆ S, IsLUB A x
abbrev JoinDense := @definition_8_25

def definition_8_25_meet (S : Set P) : Prop := ∀ x : P, ∃ A ⊆ S, IsGLB A x
abbrev MeetDense := @definition_8_25_meet

def p224_l13 (P : Type*) [PartialOrder P] := ({x : P | definition_8_28 x}, {x : P | p224_l12 x})
abbrev IrreducibleSets := @p224_l13

theorem exercise_8_2_b (X : Type*) : Nonempty (CompleteLattice (TopologicalSpace X)) :=
  ⟨inferInstance⟩
abbrev LatticeOfTopologies := exercise_8_2_b

theorem exercise_8_4 {A : Type*} [CompleteLattice A] (e : A ↪o P) :
    Chapter04.p092_l15 (range e) := by
  let lower : P → Set A := fun x => {a | e a ≤ x}
  let r : P → A := fun x => sSup (lower x)
  have mr : Monotone r := by
    intro x y h
    exact sSup_le_sSup (show lower x ⊆ lower y from fun _ k => le_trans k h)
  have re (a : A) : r (e a) = a :=
    le_antisymm (sSup_le (fun _ h => e.le_iff_le.mp h)) (le_sSup (show a ∈ lower (e a) from le_rfl))
  exact (Chapter04.exercise_4_1 (⟨r, mr⟩ : P →o A) (⟨e, e.monotone⟩ : A →o P) re).1
abbrev CompleteSublatticeRetract := @exercise_8_4

theorem proposition_8_26 :
    let i : P → definition_8_21 P := fun x => ⟨Iic x, theorem_8_23_principal x⟩
    definition_8_25 (range i) ∧ definition_8_25_meet (range i) := by
  intro i
  constructor
  · intro X
    have cut : X.val = lowerBounds (upperBounds X.val) := X.property
    refine ⟨i '' X.val, image_subset_range _ _, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      intro y hy
      have lx : x ∈ lowerBounds (upperBounds X.val) := (Set.ext_iff.mp cut x).mp hx
      exact (Set.ext_iff.mp cut y).mpr (fun _ h => le_trans hy (lx h))
    · intro Y hy x hx
      exact (show Iic x ⊆ Y.val from hy (mem_image_of_mem i hx)) le_rfl
  · intro X
    refine ⟨i '' upperBounds X.val, image_subset_range _ _, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact fun _ h => hx h
    · intro Y hy y mem
      have cut : X.val = lowerBounds (upperBounds X.val) := X.property
      apply (Set.ext_iff.mp cut y).mpr
      intro x hx
      exact (show Y.val ⊆ Iic x from hy (mem_image_of_mem i hx)) mem
abbrev PrincipalCutsAreDense := @proposition_8_26

end Schroder.OrderedSets.Chapter08
