import Schroder.OrderedSets.Chapter09.Truncations
import Mathlib.Data.Real.Basic

namespace Schroder.OrderedSets.AppendixB

open Set Chapter09
variable {V : Type*} {S : Set (Set V)}

abbrev definition_B_1 (a : S) (d : ℕ) := definition_9_12 S a d
abbrev DimensionLabel := @definition_B_1

private def facet (a b : S) : Prop := a.val ⊂ b.val ∧ Nat.card b.val = Nat.card a.val + 1

def definition_B_2 (φ : S → ℝ) : Prop := ∀ a : S,
  {b : S | facet a b ∧ φ b ≤ φ a}.Subsingleton ∧
  {b : S | facet b a ∧ φ a ≤ φ b}.Subsingleton
abbrev DiscreteMorseFunction := @definition_B_2

def definition_B_4 (φ : S → ℝ) (a : S) : Prop :=
  (∀ b, facet a b → φ a < φ b) ∧ (∀ b, facet b a → φ b < φ a)
abbrev CriticalSimplex := @definition_B_4

def definition_B_5 (P : Set (S × S)) : Prop :=
  (∀ e ∈ P, facet e.1 e.2) ∧ ∀ a : S, {e ∈ P | a = e.1 ∨ a = e.2}.Subsingleton
abbrev DiscreteVectorField := @definition_B_5

def definition_B_6 (φ : S → ℝ) : Set (S × S) := {e | facet e.1 e.2 ∧ φ e.2 ≤ φ e.1}
abbrev GradientPairs := @definition_B_6

def definition_B_9 (φ : S → ℝ) := definition_B_2 φ ∧ ∃! a, definition_B_4 φ a
abbrev CollapsingScheme := @definition_B_9

theorem exercise_B_3_b (φ : S → ℝ) (a : S) (hm : IsMax a)
    (hu : ∀ b : S, b ≠ a → φ b < φ a) : definition_B_4 φ a := by
  constructor
  · intro b ab
    have h : a < b := ab.1
    exact (h.not_ge (hm h.le)).elim
  · intro b ba
    exact hu b (show b < a from ba.1).ne
abbrev UniqueMaximalPeakIsCritical := @exercise_B_3_b

def definition_B_11_1 (a b : S) : Prop := a < b ∧ ∀ c : S, a < c → c = b
abbrev FreeFaceAndCoface := @definition_B_11_1

def definition_B_11_2 (S T : Set (Set V)) : Prop :=
  ∃ a b : S, definition_B_11_1 a b ∧ T = S \ {a.val, b.val}
abbrev ElementaryCollapse := @definition_B_11_2

abbrev definition_B_11_3 (S T : Set (Set V)) := Relation.ReflTransGen definition_B_11_2 S T
abbrev CollapseSequence := @definition_B_11_3

def definition_B_11_4 (S : Set (Set V)) : Prop := ∃ v, definition_B_11_3 S {{v}}
abbrev WhiteheadCollapsible := @definition_B_11_4

def definition_B_15 (S : Set (Set V)) : Prop := ∃ v, ∀ a ∈ S, a ∪ {v} ∈ S
abbrev Cone := @definition_B_15

def definition_B_19 (P : Set (S × S)) {r : ℕ} (a : Fin (r + 1) → S) : Prop :=
  Function.Injective a ∧ (∀ i : Fin r, if i.val % 2 = 0 then (a i.castSucc, a i.succ) ∈ P
    else facet (a i.succ) (a i.castSucc)) ∧ ¬ ∃ y, (a (Fin.last r), y) ∈ P
abbrev Straightening := @definition_B_19

theorem p391_l50 (P : Set (S × S)) (x : S) (h : ¬∃ y, (x,y) ∈ P) :
    definition_B_19 P (r := 0) (fun _ => x) :=
  ⟨fun i j _ => (Fin.eq_zero i).trans (Fin.eq_zero j).symm, fun i => Fin.elim0 i, h⟩
abbrev StationaryStraightening := @p391_l50

noncomputable def definition_B_20 (P : Set (S × S)) (x y : S) :=
  Nat.card {p : Σ r : ℕ, Fin (r + 1) → S //
    definition_B_19 P p.2 ∧ p.2 0 = x ∧ p.2 (Fin.last p.1) = y}
noncomputable abbrev StraighteningMultiplicity := @definition_B_20

def definition_B_24 (φ : S → ℝ) (f : V → V) (hf : definition_9_16 S S f) (a b : S) : Prop :=
  (facet a b ∨ a = b) ∧ Nat.card (f '' a.val) = Nat.card a.val ∧
  0 < definition_B_20 (definition_B_6 φ) ⟨f '' a.val, hf _ a.property⟩ b
abbrev Hit := @definition_B_24

theorem definition_B_6_critical (φ : S → ℝ) (a : S) :
    definition_B_4 φ a ↔ (∀ b, (a,b) ∉ definition_B_6 φ) ∧ (∀ b, (b,a) ∉ definition_B_6 φ) := by
  constructor
  · intro h
    exact ⟨fun b e => (h.1 b e.1).not_ge e.2, fun b e => (h.2 b e.1).not_ge e.2⟩
  · intro h
    exact ⟨fun b e => lt_of_not_ge (fun k => h.1 b ⟨e,k⟩),
      fun b e => lt_of_not_ge (fun k => h.2 b ⟨e,k⟩)⟩
abbrev CriticalExactlyWhenUnpaired := @definition_B_6_critical

def definition_B_7 (P : Set (S × S)) {r : ℕ} (a : Fin (r + 2) → S) (b : Fin (r + 1) → S) : Prop :=
  ∀ i, (a i.castSucc, b i) ∈ P ∧ facet (a i.succ) (b i) ∧ a i.succ ≠ a i.castSucc
abbrev VectorFieldPath := @definition_B_7

def definition_B_7_closed (P : Set (S × S)) {r : ℕ} (a : Fin (r + 2) → S)
    (b : Fin (r + 1) → S) : Prop :=
  definition_B_7 P a b ∧ 1 ≤ r ∧ a 0 = a (Fin.last (r + 1))
abbrev ClosedVectorFieldPath := @definition_B_7_closed

noncomputable def p395_l45 (φ : S → ℝ) (f : V → V) (hf : definition_9_16 S S f) (a b : S) : ℕ := by
  classical
  exact if definition_B_24 φ f hf a b then
    definition_B_20 (definition_B_6 φ) ⟨f '' a.val, hf _ a.property⟩ b else 0
noncomputable abbrev HitMultiplicity := @p395_l45

theorem exercise_B_14 {P : Set (S × S)} {r : ℕ} {a : Fin (r + 1) → S}
    (path : definition_B_19 P a) (i : Fin r) :
    (∃ b, (a i.castSucc, b) ∈ P) ∨ (∃ b, (b, a i.castSucc) ∈ P) := by
  by_cases even : i.val % 2 = 0
  · have step := path.2.1 i
    rw [if_pos even] at step
    exact Or.inl ⟨_, step⟩
  · let j : Fin r := ⟨i.val - 1, by omega⟩
    have je : j.val % 2 = 0 := by dsimp [j]; omega
    have eq : j.succ = i.castSucc := by apply Fin.ext; simp [j]; omega
    have step := path.2.1 j
    rw [if_pos je, eq] at step
    exact Or.inr ⟨_, step⟩
abbrev CriticalOnlyAtLastStep := @exercise_B_14

end Schroder.OrderedSets.AppendixB
