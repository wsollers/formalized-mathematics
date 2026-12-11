import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.InfiniteRamsey

/-! Supporting results for Section 1.3 Exercise 16 (PDF 28).
These prove the lower bound and existence of a minimum finite chain cover;
the equality with maximum antichain size is proved in FiniteDilworth.lean.
-/
set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3
universe u
variable {α : Type u}

def chainCover (P : PartialOrderData α) {n : Nat} (C : Fin n → SetOf α) : Prop :=
  (∀ i, subchain P (C i)) ∧ ∀ x, ∃ i, C i x

def antichainList (P : PartialOrderData α) (xs : List α) : Prop :=
  xs.Pairwise (fun a b => ¬ P.le a b ∧ ¬ P.le b a)

theorem chainCoverAntichainBound (P : PartialOrderData α) {m : Nat}
    (C : Fin m → SetOf α) (hC : chainCover P C)
    (xs : List α) (hxs : antichainList P xs) : xs.length ≤ m := by
  classical
  let c : α → Fin m := fun x => Classical.choose (hC.2 x)
  have hc : ∀ x, C (c x) x := fun x => Classical.choose_spec (hC.2 x)
  have hne : ∀ a b, (¬ P.le a b ∧ ¬ P.le b a) → c a ≠ c b := by
    intro a b hab he
    have hb : C (c a) b := he.symm ▸ hc b
    have hcmp := (hC.1 (c a)) ⟨a, hc a⟩ ⟨b, hb⟩
    exact hcmp.elim hab.1 hab.2
  have hn : (xs.map c).Nodup := List.Pairwise.map c hne hxs
  have hlen := nodupListLengthBound (xs.map c) (List.finRange m) hn
    (fun x _ => List.mem_finRange x)
  simpa using hlen

theorem chainCoverDisjointRefinement (P : PartialOrderData α) {n : Nat}
    (C : Fin n → SetOf α) (hC : chainCover P C) :
    ∃ D : Fin n → SetOf α, chainCover P D ∧
      (∀ i x, D i x → C i x) ∧
      (∀ i j x, D i x → D j x → i = j) := by
  classical
  let c : α → Fin n := fun x => Classical.choose (hC.2 x)
  have hc : ∀ x, C (c x) x := fun x => Classical.choose_spec (hC.2 x)
  refine ⟨fun i x => C i x ∧ c x = i, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i a b
    exact (hC.1 i) ⟨a.val, a.property.1⟩ ⟨b.val, b.property.1⟩
  · intro x
    exact ⟨c x, hc x, rfl⟩
  · intro i x hx
    exact hx.1
  · intro i j x hi hj
    exact hi.2.symm.trans hj.2

theorem finiteSingletonChainCover (P : PartialOrderData α) (xs : List α)
    (hall : ∀ x, x ∈ xs) : ∃ C : Fin xs.length → SetOf α, chainCover P C := by
  refine ⟨fun i x => x = xs[i.val], ?_, ?_⟩
  · intro i a b
    left
    have he : a.val = b.val := a.property.trans b.property.symm
    change P.le a.val b.val
    rw [he]
    exact P.refl b.val
  · intro x
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (hall x)
    exact ⟨⟨i, hi⟩, he.symm⟩

theorem minimumFiniteChainCover (P : PartialOrderData α) (xs : List α)
    (hall : ∀ x, x ∈ xs) :
    ∃ m, ∃ C : Fin m → SetOf α, chainCover P C ∧
      (∀ i j x, C i x → C j x → i = j) ∧
      (∀ k, ∀ D : Fin k → SetOf α, chainCover P D → m ≤ k) := by
  obtain ⟨m, ⟨C, hC⟩, hmin⟩ := natPredicateMinimum
    (fun n => ∃ C : Fin n → SetOf α, chainCover P C)
    ⟨xs.length, finiteSingletonChainCover P xs hall⟩
  obtain ⟨D, hD, _, hdisjoint⟩ := chainCoverDisjointRefinement P C hC
  exact ⟨m, D, hD, hdisjoint, fun k E hE => hmin k ⟨E, hE⟩⟩

theorem maximumFiniteAntichain (P : PartialOrderData α) (xs : List α)
    (hall : ∀ x, x ∈ xs) :
    ∃ n, (∃ ys : List α, antichainList P ys ∧ ys.length = n) ∧
      ∀ ys : List α, antichainList P ys → ys.length ≤ n := by
  classical
  have hb : ∀ ys : List α, antichainList P ys → ys.length ≤ xs.length := by
    intro ys hy
    have hn : ys.Nodup := hy.imp (by
      intro a b h he
      subst b
      exact h.1 (P.refl a))
    exact nodupListLengthBound ys xs hn (fun x _ => hall x)
  obtain ⟨n, hn, hmax⟩ := boundedNatMaximum
    (fun n => ∃ ys : List α, antichainList P ys ∧ ys.length = n) xs.length
    ⟨0, [], by simp [antichainList], rfl⟩
    (by intro n hn; obtain ⟨ys, hy, rfl⟩ := hn; exact hb ys hy)
  exact ⟨n, hn, fun ys hy => hmax ys.length ⟨ys, hy, rfl⟩⟩

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3
