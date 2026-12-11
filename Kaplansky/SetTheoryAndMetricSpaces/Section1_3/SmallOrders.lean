import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.FiniteOrderType

/-! Two-element orders, printed 10 (PDF 24, line 23).
The carrier is exhaustively enumerated by two distinct elements.
-/
set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3
universe u
variable {α : Type u}

theorem twoPointDichotomy (P : PartialOrderData α) (a b : α)
    (hall : ∀ x, x = a ∨ x = b) : totallyUnordered P ∨ chain P := by
  classical
  by_cases hab : P.le a b
  · right
    intro x y
    rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl
    · exact Or.inl (P.refl _)
    · exact Or.inl hab
    · exact Or.inr hab
    · exact Or.inl (P.refl _)
  · by_cases hba : P.le b a
    · right
      intro x y
      rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl
      · exact Or.inl (P.refl _)
      · exact Or.inr hba
      · exact Or.inl hba
      · exact Or.inl (P.refl _)
    · left
      intro x y
      constructor
      · intro h
        rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl
        · rfl
        · exact False.elim (hab h)
        · exact False.elim (hba h)
        · rfl
      · intro h
        subst y
        exact P.refl x

theorem twoCanonicalOrdersDistinct :
    ¬ Nonempty (OrderIsomorphism (naturalFiniteOrder 2) (equalityPartialOrder (Fin 2))) := by
  rintro ⟨f⟩
  have he : f.toFun 0 = f.toFun 1 := (f.map_le_iff 0 1).mpr (by change 0 ≤ 1; decide)
  have h := f.injective 0 1 he
  exact (by decide : (0 : Fin 2) ≠ 1) h

theorem twoElementPartialOrders (P : PartialOrderData α) (a b : α)
    (hne : a ≠ b) (hall : ∀ x, x = a ∨ x = b) :
    (Nonempty (OrderIsomorphism (equalityPartialOrder (Fin 2)) P) ∨
      Nonempty (OrderIsomorphism (naturalFiniteOrder 2) P)) ∧
    ¬ Nonempty (OrderIsomorphism (naturalFiniteOrder 2) (equalityPartialOrder (Fin 2))) := by
  classical
  refine ⟨?_, twoCanonicalOrdersDistinct⟩
  rcases twoPointDichotomy P a b hall with hu | hc
  · left
    let f : Fin 2 → α := fun i => if i = 0 then a else b
    have hi : ∀ i : Fin 2, i = 0 ∨ i = 1 := by intro i; omega
    have hinj : ∀ i j, f i = f j → i = j := by
      intro i j he
      rcases hi i with rfl | rfl <;> rcases hi j with rfl | rfl
      · rfl
      · exact False.elim (hne (by simpa [f] using he))
      · exact False.elim (hne (by simpa [f] using he.symm))
      · rfl
    refine ⟨⟨f, hinj, ?_, ?_⟩⟩
    · intro x
      rcases hall x with rfl | rfl
      · exact ⟨0, by simp [f]⟩
      · exact ⟨1, by simp [f]⟩
    · intro i j
      constructor
      · intro h
        exact hinj i j ((hu (f i) (f j)).mp h)
      · intro h
        change i = j at h
        subst j
        exact P.refl (f i)
  · right
    exact finiteChainOrderType P hc [a, b] (by simp [hne]) (by
      intro x
      simpa using hall x)
abbrev TwoElementPartialOrders := @twoElementPartialOrders

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3
