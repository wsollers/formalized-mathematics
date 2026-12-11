import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.FiniteExamples
import Init.Data.List.Sort.Lemmas
import Init.Data.List.Nat.Pairwise
import Lean.Elab.Tactic.Omega

/-! The order type of a finite chain, printed 10 (PDF 24, lines 18-21).
A duplicate-free exhaustive list represents its finite cardinality exactly.
`Fin n` is indexed 0,...,n-1; adding one gives the book's 1,...,n.
-/

set_option autoImplicit false

namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3

universe u v
variable {α : Type u} {β : Type v}

structure OrderIsomorphism (P : PartialOrderData α) (Q : PartialOrderData β) where
  toFun : α → β
  injective : ∀ a b, toFun a = toFun b → a = b
  surjective : ∀ b, ∃ a, toFun a = b
  map_le_iff : ∀ a b, Q.le (toFun a) (toFun b) ↔ P.le a b

def naturalFiniteOrder (n : Nat) : PartialOrderData (Fin n) where
  le := fun a b => a.val ≤ b.val
  refl := fun a => Nat.le_refl a.val
  antisymm := fun h k => Fin.ext (Nat.le_antisymm h k)
  trans := Nat.le_trans

theorem finiteChainOrderType (P : PartialOrderData α) (hc : chain P)
    (xs : List α) (hunique : xs.Nodup) (hall : ∀ a, a ∈ xs) :
    Nonempty (OrderIsomorphism (naturalFiniteOrder xs.length) P) := by
  classical
  let cmp : α → α → Bool := fun a b => decide (P.le a b)
  let ys := xs.mergeSort cmp
  have hlen : ys.length = xs.length := List.length_mergeSort xs
  have hperm : ys.Perm xs := List.mergeSort_perm xs cmp
  have hnodup : ys.Nodup := hperm.symm.nodup hunique
  have hsorted : ys.Pairwise (fun a b => cmp a b = true) := List.pairwise_mergeSort (le := cmp)
    (fun a b c hab hbc => by
      exact decide_eq_true (P.trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (fun a b => by
      cases hc a b with
      | inl h => simp [cmp, h]
      | inr h => simp [cmp, h]) xs
  let f : Fin xs.length → α := fun i => ys[i.val]'(by omega)
  have hinj : ∀ i j, f i = f j → i = j := by
    intro i j he
    exact Fin.ext ((List.getElem_inj hnodup).mp he)
  have hmono : ∀ i j : Fin xs.length, i.val ≤ j.val → P.le (f i) (f j) := by
    intro i j hij
    by_cases he : i.val = j.val
    · have he' : i = j := Fin.ext he
      subst j
      exact P.refl (f i)
    · exact of_decide_eq_true
        ((List.pairwise_iff_getElem.mp hsorted) i.val j.val (by omega) (by omega) (by omega))
  refine ⟨⟨f, hinj, ?_, ?_⟩⟩
  · intro a
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (hperm.mem_iff.mpr (hall a))
    exact ⟨⟨i, by omega⟩, he⟩
  · intro i j
    constructor
    · intro hij
      by_cases hle : i.val ≤ j.val
      · exact hle
      · have hji : j.val ≤ i.val := by omega
        have he := hinj i j (P.antisymm hij (hmono j i hji))
        subst j
        exact Nat.le_refl i.val
    · exact hmono i j
abbrev FiniteChainOrderType := @finiteChainOrderType

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3
