import Schroder.OrderedSets.Chapter10.Dimension

namespace Schroder.OrderedSets.Chapter11

open Set Chapter01
variable {P C : Type*} [PartialOrder P] [LinearOrder C]

abbrev definition_11_1 (a b : P) (_ : a ≤ b) := Icc a b
abbrev ClosedOrderInterval := @definition_11_1

def definition_11_2 (l u : P → C) : Prop :=
  (∀ x, l x ≤ u x) ∧ Function.Injective (fun x => (l x, u x)) ∧
  ∀ x y, x ≤ y ↔ u x ≤ l y ∨ x = y
abbrev IntervalRepresentation := @definition_11_2

theorem example_11_3_1 (C : Type*) [LinearOrder C] : definition_11_2 (id : C → C) id := by
  refine ⟨fun _ => le_rfl, fun _ _ e => congrArg Prod.fst e, ?_⟩
  exact fun _ _ => ⟨Or.inl, fun h => h.elim id (fun e => e.le)⟩
abbrev ChainAsPointIntervals := example_11_3_1

theorem example_11_3_3 {l u : P → C} (h : definition_11_2 l u) (S : Set P) :
    definition_11_2 (fun x : S => l x) (fun x : S => u x) := by
  refine ⟨fun x => h.1 x, fun _ _ e => Subtype.ext (h.2.1 e), ?_⟩
  intro x y
  exact (h.2.2 x y).trans (or_congr Iff.rfl Subtype.ext_iff.symm)
abbrev RestrictIntervalRepresentation := @example_11_3_3

theorem theorem_11_5_necessity {l u : P → C} (h : definition_11_2 l u)
    {a b c d : P} (ab : a < b) (cd : c < d) : a ≤ d ∨ c ≤ b := by
  have ha := ((h.2.2 a b).mp ab.le).resolve_right ab.ne
  have hc := ((h.2.2 c d).mp cd.le).resolve_right cd.ne
  rcases le_total (u a) (u c) with ac | ca
  · exact Or.inl ((h.2.2 _ _).2 (Or.inl (ac.trans hc)))
  · exact Or.inr ((h.2.2 _ _).2 (Or.inl (ca.trans ha)))
abbrev NoInducedTwoPlusTwo := @theorem_11_5_necessity

theorem scholium_11_8 {l u : P → C} (h : definition_11_2 l u) {x y : P}
    (n : ¬p019_l20 x y) : Ioi x ⊆ Ioi y ∨ Ioi y ⊆ Ioi x := by
  have step (a b : P) (inc : ¬a ≤ b) (ba : u b ≤ u a) : Ioi a ⊆ Ioi b := by
    intro z hz
    have az : a < z := hz
    have k := ((h.2.2 a z).mp az.le).resolve_right az.ne
    exact lt_of_le_not_ge ((h.2.2 b z).2 (.inl (ba.trans k))) (fun e => inc (az.le.trans e))
  rcases le_total (u y) (u x) with e | e
  · exact .inl (step x y (fun a => n (.inl a)) e)
  · exact .inr (step y x (fun a => n (.inr a)) e)
abbrev NestedStrictFilters := @scholium_11_8

noncomputable def definition_11_13 (P : Type*) [PartialOrder P] [Finite P] (k : ℕ) :=
  Nat.card {x : P // Nat.card (Iic x) = k}
noncomputable abbrev IdealHistogram := @definition_11_13

theorem corollary_11_9_minima {l u : P → C} (h : definition_11_2 l u) {x y : P}
    (mx : IsMin x) (my : IsMin y) (ne : x ≠ y) : Ioi x ⊆ Ioi y ∨ Ioi y ⊆ Ioi x := by
  apply scholium_11_8 h
  rintro (xy | yx)
  · exact ne (le_antisymm xy (my xy))
  · exact ne (le_antisymm (mx yx) yx)
abbrev MinimalPointsHaveNestedFilters := @corollary_11_9_minima

universe u

def definition_11_18 (P : Type u) [PartialOrder P] (k : ℕ) : Prop :=
  IsLeast {n : ℕ | 0 < n ∧ ∃ (C : Fin n → Type u) (ord : ∀ i, LinearOrder (C i))
    (l u : ∀ i, P → C i), letI : ∀ i, LinearOrder (C i) := ord;
    (∀ i x, l i x ≤ u i x) ∧
    (∀ i, Function.Injective (fun x => (l i x, u i x))) ∧
    ∀ x y, x ≤ y ↔ ∀ i, u i x ≤ l i y ∨ x = y} k
abbrev IntervalDimension := @definition_11_18

theorem exercise_11_17_a (J : Set (Set P)) (h : ∀ A ∈ J, ∃ a b, a ≤ b ∧ A = Icc a b) :
    IsPartialOrder J (fun X Y => p020_l45 X.val Y.val) := by
  refine { refl := fun X => (proposition_1_3 (P := P)).1 X.val
           trans := fun X Y Z => (proposition_1_3 (P := P)).2.1 X.val Y.val Z.val
           antisymm := ?_ }
  intro X Y xy yx
  have sub (A B : Set P) (hb : B ∈ J) (ab : p020_l45 A B) (ba : p020_l45 B A) : A ⊆ B := by
    obtain ⟨a, b, _, rfl⟩ := h B hb
    intro t ht
    obtain ⟨s, hs, ts⟩ := ab.1 t ht
    obtain ⟨r, hr, rt⟩ := ba.2 t ht
    exact ⟨hr.1.trans rt, ts.trans hs.2⟩
  exact Subtype.ext (Subset.antisymm (sub X.val Y.val Y.property xy yx) (sub Y.val X.val X.property yx xy))
abbrev DominationOrdersIntervals := @exercise_11_17_a

def definition_11_15 {ι : Type*} (F : ι → Type*) [∀ i, PartialOrder (F i)]
    [∀ i, Finite (F i)] : Prop :=
  ∀ i j, SameDeck (F i) (F j) → Nonempty (F i ≃o F j)
abbrev WeakReconstructibility := @definition_11_15

end Schroder.OrderedSets.Chapter11
