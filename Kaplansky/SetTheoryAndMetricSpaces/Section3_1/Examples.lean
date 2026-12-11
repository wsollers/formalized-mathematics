import Kaplansky.SetTheoryAndMetricSpaces.Section3_1.WellOrders
import Mathlib.Order.WellFoundedSet
import Mathlib.Data.Fintype.Sort
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Order.SuccPred.LinearLocallyFinite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section3_1
open Set Function
universe u

theorem leastElementCharacterization (α : Type u) [PartialOrder α] :
    (∀ S : Set α, S.Nonempty → ∃ a, IsLeast S a) ↔
    (∀ a b : α, a ≤ b ∨ b ≤ a) ∧ WellFoundedLT α := by
  constructor
  · intro h
    constructor
    · intro a b
      obtain ⟨m, hm, hmin⟩ := h {a, b} (by simp)
      rcases hm with rfl | hm
      · exact Or.inl (hmin (by simp))
      · have : m = b := by simpa using hm
        subst m
        exact Or.inr (hmin (by simp))
    · refine ⟨WellFounded.wellFounded_iff_has_min.mpr ?_⟩
      intro S hS
      obtain ⟨a, ha, hmin⟩ := h S hS
      exact ⟨a, ha, fun x hx => not_lt_of_ge (hmin hx)⟩
  · rintro ⟨ht, hw⟩ S hS
    obtain ⟨a, ha, hm⟩ := hw.wf.has_min S hS
    refine ⟨a, ha, fun b hb => ?_⟩
    rcases ht a b with h | h
    · exact h
    · by_contra hn
      exact hm b hb (lt_of_le_not_ge h hn)
abbrev LeastElementCharacterization := leastElementCharacterization

theorem descendingChainCharacterization (α : Type u) [PartialOrder α] :
    (WellFoundedLT α ↔ ¬ ∃ f : ℕ → α, ∀ n, f (n + 1) < f n) ∧
    (WellFoundedLT α ↔ ∀ S : Set α, S.Nonempty → ∃ a, Minimal (· ∈ S) a) := by
  constructor
  · rw [WellFoundedLT, isWellFounded_iff, wellFounded_iff_isEmpty_descending_chain]
    simp only [isEmpty_subtype, not_exists]
  · exact WellFounded.wellFoundedLT_iff_exists_minimal
abbrev DescendingChainCharacterization := descendingChainCharacterization

theorem initialNaturalSequence (α : Type u) [LinearOrder α] [WellFoundedLT α]
    [Infinite α] : ∃ S : Set α, IsLowerSet S ∧ Nonempty (ℕ ≃o S) := by
  have hh : Nonempty (ℕ ≤i α) := by
    rcases InitialSeg.total (α := ℕ) (β := α) (· < ·) (· < ·) with f | f
    · exact ⟨f⟩
    · classical
      by_cases hs : Surjective f
      · exact ⟨(RelIso.ofSurjective f hs).symm.toInitialSeg⟩
      · let g := f.toPrincipalSeg hs
        let h : α → Fin g.top := fun a => ⟨g a, g.lt_top a⟩
        have hi : Injective h := fun a b he => g.injective (congrArg Fin.val he)
        have : Finite α := Finite.of_injective h hi
        exact (_root_.not_finite α).elim
  obtain ⟨f⟩ := hh
  exact ⟨range f, f.isLowerSet_range, ⟨f.toOrderEmbedding.orderIso⟩⟩
abbrev InitialNaturalSequence := initialNaturalSequence

theorem twoRationalSequences :
    ∃ e : (Fin 2 ×ₗ ℕ) ↪o ℚ,
      (∀ b n, e (toLex (b, n)) = (b.val : ℚ) + 1 - (1 / 2 : ℚ) ^ n) ∧
      (range e).IsWF := by
  let f : (Fin 2 ×ₗ ℕ) → ℚ := fun x => (ofLex x).1.val + 1 - (1 / 2 : ℚ) ^ (ofLex x).2
  have hm : StrictMono f := by
    intro x y h
    rcases Prod.Lex.lt_iff.mp h with h | ⟨hb, hn⟩
    · dsimp [f]
      have hp : 0 < (1 / 2 : ℚ) ^ (ofLex x).2 := pow_pos (by norm_num) _
      have hq : (1 / 2 : ℚ) ^ (ofLex y).2 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hv : (↑(ofLex x).1.val : ℚ) + 1 ≤ ↑(ofLex y).1.val := by
        exact_mod_cast Nat.succ_le_of_lt h
      linarith
    · dsimp [f]
      rw [hb]
      have hp := pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℚ) < 1 / 2)
        (by norm_num : (1 / 2 : ℚ) < 1) hn
      linarith
  let e : (Fin 2 ×ₗ ℕ) ↪o ℚ := OrderEmbedding.ofStrictMono f hm
  refine ⟨e, fun _ _ => rfl, ?_⟩
  rw [Set.IsWF, wellFoundedOn_range]
  exact wellFounded_lt.mono fun a b h => hm.lt_iff_lt.mp h
abbrev TwoRationalSequences := twoRationalSequences

theorem finiteWellOrderCount (α : Type u) [Fintype α] [base : LinearOrder α] :
    Cardinal.mk {r : α → α → Prop // IsWellOrder α r} =
      (Nat.factorial (Fintype.card α) : Cardinal) := by
  classical
  let F : Equiv.Perm α → {r : α → α → Prop // IsWellOrder α r} := fun e =>
    ⟨fun a b => e a < e b, (RelIso.preimage e (· < ·)).toRelEmbedding.isWellOrder⟩
  have hi : Injective F := by
    intro e g he
    have hr := congrArg Subtype.val he
    let G : (fun a b => e a < e b) ≃r ((· < ·) : α → α → Prop) :=
      { g with map_rel_iff' := fun {a b} => (congrFun (congrFun hr a) b).symm.to_iff }
    apply Equiv.ext
    intro a
    exact (RelIso.preimage e (· < ·)).toInitialSeg.eq G.toInitialSeg a
  have hs : Surjective F := by
    intro r
    letI : IsWellOrder α r.val := r.property
    let t := IsWellOrder.linearOrder r.val
    let e : @OrderIso α α t.toLE base.toLE :=
      @OrderIso.trans α (Fin (Fintype.card α)) α t.toLE inferInstance base.toLE
        (@OrderIso.symm (Fin (Fintype.card α)) α inferInstance t.toLE
          (@monoEquivOfFin α _ t _ rfl)) (@monoEquivOfFin α _ base _ rfl)
    refine ⟨@RelIso.toEquiv α α t.le base.le e, Subtype.ext ?_⟩
    funext a b
    apply propext
    dsimp only [F]
    exact (@OrderIso.lt_iff_lt α α t.toPreorder base.toPreorder e a b)
  calc
    _ = Cardinal.mk (Equiv.Perm α) := (Cardinal.mk_congr (Equiv.ofBijective F ⟨hi, hs⟩)).symm
    _ = _ := by rw [Cardinal.mk_fintype, Fintype.card_perm]
abbrev FiniteWellOrderCount := finiteWellOrderCount

end Kaplansky.SetTheoryAndMetricSpaces.Section3_1
