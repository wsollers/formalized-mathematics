import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.FiniteChainCriterion
import Init.Data.List.FinRange
import Init.Data.List.Erase

/-! Exercise 15, printed 14 (PDF 28). Chain lengths count elements.
A finite subchain is represented by its strictly decreasing enumeration.
The carrier itself need not be finite, and height zero allows an empty carrier.
-/
set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3
universe u
variable {α : Type u}

def descendingChain (P : PartialOrderData α) (xs : List α) : Prop :=
  xs.Pairwise (fun a b => strictComparison P b a)

theorem boundedNatMaximum (S : Nat → Prop) (n : Nat)
    (hne : ∃ k, S k) (hb : ∀ k, S k → k ≤ n) :
    ∃ k, S k ∧ ∀ j, S j → j ≤ k := by
  classical
  induction n with
  | zero =>
    obtain ⟨k, hk⟩ := hne
    have he : k = 0 := Nat.eq_zero_of_le_zero (hb k hk)
    exact ⟨0, he ▸ hk, hb⟩
  | succ n ih =>
    by_cases h : S (n + 1)
    · exact ⟨n + 1, h, hb⟩
    · apply ih
      intro k hk
      have hle := hb k hk
      have hne : k ≠ n + 1 := fun he => h (he ▸ hk)
      omega

theorem extendDescendingChain (P : PartialOrderData α) {a b : α} {xs : List α}
    (hab : strictComparison P a b) (hxs : descendingChain P (a :: xs)) :
    descendingChain P (b :: a :: xs) := by
  obtain ⟨hall, htail⟩ := List.pairwise_cons.mp hxs
  apply List.pairwise_cons.mpr
  refine ⟨?_, List.pairwise_cons.mpr ⟨hall, htail⟩⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hab
  · have hxa := hall x hx
    refine ⟨P.trans hxa.1 hab.1, ?_⟩
    intro he
    exact hab.2 (P.antisymm hab.1 (he ▸ hxa.1))

theorem finiteHeightRank (P : PartialOrderData α) (n : Nat)
    (hb : ∀ xs, descendingChain P xs → xs.length ≤ n) :
    ∃ r : α → Fin n, ∀ a b, strictComparison P a b → (r a).val < (r b).val := by
  classical
  have hex : ∀ a : α, ∃ k, (∃ xs : List α, descendingChain P (a :: xs) ∧ xs.length = k) ∧
      ∀ j, (∃ xs : List α, descendingChain P (a :: xs) ∧ xs.length = j) → j ≤ k := by
    intro a
    apply boundedNatMaximum _ n
    · exact ⟨0, [], by simp [descendingChain], rfl⟩
    · intro k hk
      obtain ⟨xs, hs, rfl⟩ := hk
      have h := hb (a :: xs) hs
      simp only [List.length_cons] at h
      omega
  let r : α → Nat := fun a => Classical.choose (hex a)
  have hr := fun a => Classical.choose_spec (hex a)
  have hlt : ∀ a, r a < n := by
    intro a
    obtain ⟨xs, hs, he⟩ := (hr a).1
    have h := hb (a :: xs) hs
    simp only [List.length_cons] at h
    change xs.length = r a at he
    omega
  refine ⟨fun a => ⟨r a, hlt a⟩, ?_⟩
  intro a b hab
  obtain ⟨xs, hs, he⟩ := (hr a).1
  have h := (hr b).2 (xs.length + 1)
    ⟨a :: xs, extendDescendingChain P hab hs, List.length_cons⟩
  change xs.length = r a at he
  change xs.length + 1 ≤ r b at h
  change r a < r b
  omega

theorem nodupListLengthBound {β : Type u} [BEq β] [LawfulBEq β]
    (xs ys : List β) (hn : xs.Nodup) (hs : ∀ x, x ∈ xs → x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp hn
    have hay := hs a (by simp)
    have hsub : ∀ x, x ∈ xs → x ∈ ys.erase a := by
      intro x hx
      have hne : x ≠ a := fun he => ha (he ▸ hx)
      apply (List.mem_erase_of_ne hne).mpr
      exact hs x (List.mem_cons_of_mem a hx)
    have hlen := ih (ys.erase a) hn hsub
    rw [List.length_erase_of_mem hay] at hlen
    have hpos : 0 < ys.length := List.length_pos_of_mem hay
    simp only [List.length_cons]
    omega

def antichainCover (P : PartialOrderData α) {n : Nat} (A : Fin n → SetOf α) : Prop :=
  (∀ i, antichainSubset P (A i)) ∧ ∀ x, ∃ i, A i x

theorem rankAntichainPartition (P : PartialOrderData α) {n : Nat}
    (r : α → Fin n) (hr : ∀ a b, strictComparison P a b → (r a).val < (r b).val) :
    antichainCover P (fun i x => r x = i) ∧
    (∀ i j x, r x = i → r x = j → i = j) := by
  refine ⟨⟨?_, fun x => ⟨r x, rfl⟩⟩, fun _ _ _ hi hj => hi.symm.trans hj⟩
  intro i a b
  constructor
  · intro hab
    apply Subtype.ext
    apply Classical.byContradiction
    intro hne
    have hlt := hr a.val b.val ⟨hab, hne⟩
    have he : r a.val = r b.val := a.property.trans b.property.symm
    rw [he] at hlt
    exact Nat.lt_irrefl _ hlt
  · intro he
    subst b
    exact P.refl a.val

theorem antichainCoverChainBound (P : PartialOrderData α) {m : Nat}
    (A : Fin m → SetOf α) (hA : antichainCover P A)
    (xs : List α) (hxs : descendingChain P xs) : xs.length ≤ m := by
  classical
  let c : α → Fin m := fun x => Classical.choose (hA.2 x)
  have hc : ∀ x, A (c x) x := fun x => Classical.choose_spec (hA.2 x)
  have hne : ∀ a b, strictComparison P b a → c a ≠ c b := by
    intro a b hab he
    have hb : A (c a) b := he.symm ▸ hc b
    have heq := ((hA.1 (c a)) ⟨b, hb⟩ ⟨a, hc a⟩).mp hab.1
    exact hab.2 (congrArg Subtype.val heq)
  have hn : (xs.map c).Nodup := List.Pairwise.map c hne hxs
  have hlen := nodupListLengthBound (xs.map c) (List.finRange m) hn
    (fun x _ => List.mem_finRange x)
  simpa using hlen

theorem exercise_15 (P : PartialOrderData α) (n : Nat)
    (hbound : ∀ xs, descendingChain P xs → xs.length ≤ n)
    (hattain : ∃ xs, descendingChain P xs ∧ xs.length = n) :
    (∃ A : Fin n → SetOf α, antichainCover P A ∧
      ∀ i j x, A i x → A j x → i = j) ∧
    (∀ m, ∀ A : Fin m → SetOf α, antichainCover P A → n ≤ m) := by
  obtain ⟨r, hr⟩ := finiteHeightRank P n hbound
  refine ⟨⟨fun i x => r x = i, rankAntichainPartition P r hr⟩, ?_⟩
  intro m A hA
  obtain ⟨xs, hxs, he⟩ := hattain
  rw [← he]
  exact antichainCoverChainBound P A hA xs hxs
abbrev FiniteHeightAntichainDecomposition := @exercise_15

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3
