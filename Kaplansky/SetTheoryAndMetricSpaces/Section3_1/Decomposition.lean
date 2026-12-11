import Kaplansky.SetTheoryAndMetricSpaces.Section3_1.Exercises

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section3_1
open Set Function
universe u

theorem exercise_11 {α : Type u} [LinearOrder α]
    (h : ∀ S : Set α, S.Nonempty →
      (∃ a, IsGreatest S a) ∨ (∃ a, IsLeast S a)) :
    ∃ I : Set α, IsLowerSet I ∧ I.IsWF ∧ Iᶜ.WellFoundedOn (· > ·) := by
  classical
  let I : Set α := {a | Acc (· < ·) a}
  have hl : IsLowerSet I := by
    intro a b hab hb
    rcases hab.eq_or_lt with rfl | hab
    · exact hb
    · exact hb.inv hab
  have hw : I.IsWF := ⟨fun a => InvImage.accessible Subtype.val a.property⟩
  have hh : ∀ a : ↥(Iᶜ), ∃ f : ℕ → α,
      f 0 = a.val ∧ ∀ n, f (n + 1) < f n :=
    fun a => not_acc_iff_exists_descending_chain.mp a.property
  choose f hf hd using hh
  have hb : ∀ a : ↥(Iᶜ), ∀ n, f a n ≤ a.val := by
    intro a n
    induction n with
    | zero => exact (hf a).le
    | succ n ih => exact (hd a n).le.trans ih
  refine ⟨I, hl, hw, WellFounded.wellFounded_iff_has_min.mpr ?_⟩
  intro T hT
  let S : Set α := ⋃ a ∈ T, range (f a)
  have hS : S.Nonempty := by
    obtain ⟨a, ha⟩ := hT
    exact ⟨f a 0, mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨ha, mem_range_self 0⟩⟩⟩
  rcases h S hS with ⟨m, hm, hmax⟩ | ⟨m, hm, hmin⟩
  · obtain ⟨a, ha, n, hn⟩ : ∃ a ∈ T, ∃ n, f a n = m := by simpa [S] using hm
    refine ⟨a, ha, fun b hbT => not_lt_of_ge ?_⟩
    have hbm : f b 0 ≤ m :=
      hmax (mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨hbT, mem_range_self 0⟩⟩)
    exact (hf b ▸ hbm).trans (hn ▸ hb a n)
  · obtain ⟨a, ha, n, hn⟩ : ∃ a ∈ T, ∃ n, f a n = m := by simpa [S] using hm
    have hmn : m ≤ f a (n + 1) :=
      hmin (mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨ha, mem_range_self (n + 1)⟩⟩)
    exact ((not_lt_of_ge hmn) (hn ▸ hd a n)).elim
abbrev WellOrderReverseWellOrderDecomposition := @exercise_11

end Kaplansky.SetTheoryAndMetricSpaces.Section3_1
