import Kaplansky.SetTheoryAndMetricSpaces.Section3_1.WellOrders
import Mathlib.Order.WellFoundedSet
import Mathlib.Order.Cofinal
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Data.Rat.Encodable
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Lean.Elab.Tactic.Omega

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section3_1
open Set Function
universe u

theorem exercise_1 {α : Type u} [LinearOrder α] [WellFoundedLT α] (S : Set α) :
    WellFoundedLT S := inferInstance
abbrev SubsetsOfWellOrders := @exercise_1

theorem exercise_2 {α : Type u} [LinearOrder α] [WellFoundedLT α]
    {S : Set α} (hS : BddAbove S) : ∃ a, IsLUB S a := by
  obtain ⟨a, ha, hm⟩ := wellFounded_lt.has_min (upperBounds S) hS
  exact ⟨a, ha, fun b hb => le_of_not_gt (hm b hb)⟩
abbrev BoundedSubsetsHaveSuprema := @exercise_2

theorem exercise_3 {α : Type u} [LinearOrder α]
    (h : ∀ S : Set α, S.Countable → S.IsWF) : WellFoundedLT α := by
  rw [theorem_17]
  rintro ⟨f, hf⟩
  have hw := h (range f) (countable_range f)
  let g : ℕ → range f := fun n => ⟨f n, mem_range_self n⟩
  exact (wellFounded_iff_isEmpty_descending_chain.mp hw).false ⟨g, hf⟩
abbrev CountableSubsetsDetectWellOrdering := @exercise_3

theorem exercise_4 {α : Type u} [LinearOrder α] [WellFoundedLT α] :
    (∀ f : α → α, Monotone f → Injective f → ∀ a, a ≤ f a) ∧
    (∀ a : α, ¬ Nonempty (α ≃o Iio a)) := by
  have H : ∀ f : α → α, Monotone f → Injective f → ∀ a, a ≤ f a :=
    fun f hm hi a => (hm.strictMono_of_injective hi).le_apply
  refine ⟨H, fun a ⟨e⟩ => ?_⟩
  exact (not_lt_of_ge (H (fun x => (e x).val) e.monotone
    (Subtype.val_injective.comp e.injective) a)) (e a).property
abbrev MonotoneInjectionsAreInflationary := @exercise_4

theorem exercise_5 {S : Set ℝ} (hS : S.IsWF) : S.Countable := by
  classical
  have hh : ∀ a : S, ∃ q : ℚ, a.val < q ∧ ∀ b ∈ S, a.val < b → (q : ℝ) < b := by
    intro a
    by_cases h : (S ∩ Ioi a.val).Nonempty
    · let hs := hS.mono (inter_subset_left : S ∩ Ioi a.val ⊆ S)
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show a.val < hs.min h from (hs.min_mem h).2)
      exact ⟨q, hq, fun b hb hab => hq'.trans_le (hs.min_le h ⟨hb, hab⟩)⟩
    · obtain ⟨q, hq⟩ := exists_rat_gt a.val
      refine ⟨q, hq, fun b hb hab => ?_⟩
      exact (h ⟨b, hb, hab⟩).elim
  choose q hq hsep using hh
  have hi : Injective q := by
    intro a b hab
    apply Subtype.ext
    rcases lt_trichotomy a.val b.val with h | h | h
    · have h1 := hsep a b.val b.property h
      rw [hab] at h1
      exact (not_lt_of_ge (hq b).le h1).elim
    · exact h
    · have h1 := hsep b a.val a.property h
      rw [← hab] at h1
      exact (not_lt_of_ge (hq a).le h1).elim
  exact Set.countable_coe_iff.mp hi.countable
abbrev RealWellOrdersAreCountable := @exercise_5

theorem exercise_6 {α : Type u} [LinearOrder α] {B C : Set α}
    (hB : B.IsWF) (hC : C.IsWF) (hc : B ∪ C = univ) : WellFoundedLT α := by
  exact isWF_univ_iff.mp (hc ▸ hB.union hC)
abbrev UnionOfTwoWellOrders := @exercise_6

theorem exercise_7 {α : Type u} [LinearOrder α] :
    (∀ F : Finset (Set α), (∀ S ∈ F, S.IsWF) → (⋃ S ∈ F, S).IsWF) ∧
    ((∀ n : ℤ, ({n} : Set ℤ).IsWF) ∧ ¬ (⋃ n : ℤ, ({n} : Set ℤ)).IsWF) := by
  classical
  constructor
  · intro F
    induction F using Finset.induction_on with
    | empty => simp
    | @insert S F hn ih =>
      intro h
      simpa only [Finset.mem_insert, iUnion_iUnion_eq_or_left] using
        (h S (Finset.mem_insert_self _ _)).union (ih fun T hT => h T (Finset.mem_insert_of_mem hT))
  · refine ⟨fun _ => isWF_singleton, ?_⟩
    rw [iUnion_of_singleton, isWF_univ_iff, theorem_17]
    push Not
    exact ⟨fun n => -(n : ℤ), fun n => by dsimp; omega⟩
abbrev FiniteUnionsOfWellOrders := @exercise_7

theorem exercise_8 {X : Type u} [Countable X] {C : Set (Set X)} (hne : C.Nonempty)
    (hc : ∀ A : ℕ → Set X, (∀ n, A n ∈ C) → Monotone A → (⋃ n, A n) ∈ C) :
    ∃ M, Maximal (· ∈ C) M := by
  classical
  letI := Encodable.ofCountable X
  have step : ∀ A : C, ∀ n : ℕ, ∃ B : C, A.val ⊆ B.val ∧
      ((∃ T : C, A.val ⊆ T.val ∧ ∀ x : X, Encodable.encode x = n → x ∈ T.val) →
        ∀ x : X, Encodable.encode x = n → x ∈ B.val) := by
    intro A n
    by_cases h : ∃ T : C, A.val ⊆ T.val ∧ ∀ x : X, Encodable.encode x = n → x ∈ T.val
    · obtain ⟨B, hB, hx⟩ := h
      exact ⟨B, hB, fun _ => hx⟩
    · exact ⟨A, Subset.rfl, fun ht => (h ht).elim⟩
  choose next hn hs using step
  obtain ⟨A₀, hA₀⟩ := hne
  let A : ℕ → C := Nat.rec ⟨A₀, hA₀⟩ (fun n B => next B n)
  have hm : Monotone (fun n => (A n).val) := monotone_nat_of_le_succ fun n => hn (A n) n
  refine ⟨⋃ n, (A n).val, hc _ (fun n => (A n).property) hm, ?_⟩
  intro B hB hMB x hx
  let n := Encodable.encode x
  have hh : ∃ T : C, (A n).val ⊆ T.val ∧
      ∀ y : X, Encodable.encode y = n → y ∈ T.val := by
    refine ⟨⟨B, hB⟩, (subset_iUnion _ n).trans hMB, ?_⟩
    intro y hy
    have he : y = x := Encodable.encode_injective hy
    simpa only [he] using hx
  exact mem_iUnion.mpr ⟨n + 1, hs (A n) n hh x rfl⟩
abbrev CountableAscendingUnionMaximality := @exercise_8

theorem exercise_9 (α : Type u) [base : LinearOrder α] :
    ∃ S : Set α, IsCofinal S ∧ S.IsWF := by
  obtain ⟨w, hw⟩ := theorem_22 α
  let S : Set α := {a | ∀ b, w.lt b a → base.lt b a}
  refine ⟨S, @isCofinal_setOf_imp_lt α base w.lt hw, ?_⟩
  have hh : ∀ a b : S, base.lt a.val b.val → w.lt a.val b.val := by
    intro a b hab
    rcases @lt_trichotomy α w a.val b.val with h | h | h
    · exact h
    · exact (@ne_of_lt α base.toPreorder a.val b.val hab h).elim
    · exact (@lt_asymm α base.toPreorder a.val b.val hab (a.property b.val h)).elim
  exact (hw.wf.onFun (f := (Subtype.val : S → α))).mono hh
abbrev CofinalWellOrderedSubset := exercise_9

end Kaplansky.SetTheoryAndMetricSpaces.Section3_1
