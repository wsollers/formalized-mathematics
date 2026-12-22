import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.WellFounded

noncomputable section
namespace Manin.ACourseInLogicForMathematicians.Chapter03

open Cardinal
universe u
variable {B : Type*} [CompleteBooleanAlgebra B]

theorem item_3_1_2_a (a b : Cardinal) : (a ≤ b ∨ b ≤ a) ∧ (a ≤ b → b ≤ a → a = b) :=
  ⟨le_total _ _, le_antisymm⟩
abbrev CardinalComparability := @item_3_1_2_a

theorem item_3_1_2_b (A : Type u) : #A < #(Set A) ∧ ∀ a : Cardinal.{u}, ∃ b, a < b :=
  ⟨by rw [Cardinal.mk_set]; exact Cardinal.cantor _, fun a => ⟨_, Cardinal.cantor a⟩⟩
abbrev CardinalGrowth := @item_3_1_2_b

theorem item_3_1_2_c_corrected (S : Set Cardinal) (h : S.Nonempty) : ∃ c, IsLeast S c := by
  obtain ⟨c,hc,least⟩ := Cardinal.lt_wf.has_min S h
  exact ⟨c,hc,fun x hx => le_of_not_gt (least x hx)⟩
abbrev LeastCardinal := @item_3_1_2_c_corrected

def item_3_1_5 : Prop := (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁
abbrev ContinuumHypothesis := @item_3_1_5

def item_3_1_5_gch : Prop := ∀ a : Cardinal.{u}, ℵ₀ ≤ a → 2^a = Order.succ a
abbrev GeneralizedContinuumHypothesis := @item_3_1_5_gch.{u}

theorem p125_l16 (a b : B) : a ≤ b ↔ a ⊓ b = a := inf_eq_left.symm
abbrev BooleanValueOrder := @p125_l16

def item_3_2_9 {V : Type*} (p : V → B) := ∀ v, p v = ⊤
abbrev EverywhereTrue := @item_3_2_9

theorem item_3_3_3 {V : Type*} (a b : B) (p : V → B) :
    (a = ⊤ → aᶜ ⊔ b = ⊤ → b = ⊤) ∧ ((∀ v, p v = ⊤) → (⨅ v, p v) = ⊤) := by
  constructor
  · rintro rfl h
    simpa using h
  · exact fun h => iInf_eq_top.mpr h
abbrev BooleanInference := @item_3_3_3

def item_3_6_2 {A : Type*} (eqv : A → A → B) (W : A → B) := ∀ x y, W x ⊓ eqv x y = W y ⊓ eqv x y
abbrev RandomClass := @item_3_6_2

def item_3_6_2_b {A : Type*} (mem : A → A → B) (W : A → B) (z : A) := ∀ x, W x = mem x z
abbrev RepresentsClass := @item_3_6_2_b

theorem item_3_6_3_b {A : Type*} [Nontrivial B] (mem : A → A → B) (h : ∀ x, mem x x = ⊥) :
    ¬∃ z, item_3_6_2_b mem (fun _ => ⊤) z := by
  rintro ⟨z,hz⟩
  exact top_ne_bot ((hz z).trans (h z))
abbrev UniversalClassObstruction := @item_3_6_3_b

def item_3_8_2_a (B : Type u) [CompleteBooleanAlgebra B] := ∀ (I : Type u) (a : I → B),
  (∀ i, a i ≠ ⊥) → (∀ i j, i ≠ j → a i ⊓ a j = ⊥) → Countable I
abbrev CountableChainCondition := @item_3_8_2_a

def item_3_9_4 {P : Type*} [PartialOrder P] [OrderTop P] (ground : Set (Set P)) (G : Set P) :=
  ⊤ ∈ G ∧ (∀ p ∈ G, ∀ q, p ≤ q → q ∈ G) ∧
  (∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, r ≤ p ∧ r ≤ q) ∧
  ∀ D ∈ ground, (∀ p, ∃ q ∈ D, q ≤ p) → (G ∩ D).Nonempty
abbrev GenericFilter := @item_3_9_4

end Manin.ACourseInLogicForMathematicians.Chapter03
