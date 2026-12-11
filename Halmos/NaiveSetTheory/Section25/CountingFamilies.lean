import Halmos.NaiveSetTheory.Section25.Representatives
import Mathlib.Data.Fintype.Perm

namespace Halmos.NaiveSetTheory.Section25
open Set Function
open scoped Cardinal
universe u

theorem exercise_P109L011 (A : Type u) :
    (∀ h : Fintype A, letI := h; #(Equiv.Perm A) = ((Fintype.card A).factorial : Cardinal.{u})) ∧
    (Infinite A → #(Equiv.Perm A) = 2 ^ #A) := by
  classical
  constructor
  · intro h
    letI := h
    rw [Cardinal.mk_fintype,Fintype.card_perm]
  · intro h
    exact Cardinal.mk_perm_eq_two_power
abbrev CardinalityOfPermutations := exercise_P109L011

abbrev CountablyInfiniteSubsets (A : Type u) := {S : Set A // S.Countable ∧ S.Infinite}

theorem CountablyInfiniteSubsetBridge (A : Type u) (S : Set A) :
    S.Countable ∧ S.Infinite ↔ Section23.CountablyInfiniteSet S := by
  constructor
  · rintro ⟨hc,hi⟩
    haveI := hc.to_subtype
    haveI := hi.to_subtype
    exact inferInstanceAs (Nonempty (S ≃ ℕ))
  · rintro ⟨e⟩
    exact ⟨e.injective.countable.to_set,Set.infinite_coe_iff.mp (Infinite.of_injective e.symm e.symm.injective)⟩

theorem CountablyInfiniteSubsetsFinite (A : Type u) [Finite A] : #(CountablyInfiniteSubsets A)=0 := by
  haveI : IsEmpty (CountablyInfiniteSubsets A) := ⟨fun S => S.property.2 (Set.toFinite S.val)⟩
  exact Cardinal.mk_eq_zero _

theorem CountablyInfiniteSubsetsUpper (A : Type u) [Infinite A] :
    #(CountablyInfiniteSubsets A) ≤ #A ^ Cardinal.aleph0 := by
  apply le_trans ?_ (Cardinal.mk_bounded_set_le_of_infinite A Cardinal.aleph0)
  apply Cardinal.mk_subtype_le_of_subset
  intro S hS
  exact Cardinal.le_aleph0_iff_set_countable.mpr hS.1

theorem CountablyInfiniteSubsetsLower (A : Type u) [Infinite A] :
    #A ^ Cardinal.aleph0 ≤ #(CountablyInfiniteSubsets A) := by
  classical
  obtain ⟨e⟩ : Nonempty ((A × ℕ) ≃ A) := Cardinal.eq.mp (by
    rw [Cardinal.mk_prod,Cardinal.lift_uzero,Cardinal.mk_nat,Cardinal.lift_aleph0]
    exact Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_mk A))
  let G : (ℕ → A) → CountablyInfiniteSubsets A := fun f =>
    ⟨range (fun n => e (f n,n)),countable_range _,infinite_range_of_injective
      (fun n m h => congrArg Prod.snd (e.injective h))⟩
  have hg : Injective G := by
    intro f g hfg
    have hs := congrArg Subtype.val hfg
    change range (fun n => e (f n,n)) = range (fun n => e (g n,n)) at hs
    funext n
    have hm : e (f n,n) ∈ range (fun m => e (g m,m)) := by
      rw [← hs]
      exact mem_range_self n
    obtain ⟨m,hm⟩ := hm
    have hp := e.injective hm
    have hn : m=n := congrArg Prod.snd hp
    exact (congrArg Prod.fst hp).symm.trans (congrArg g hn)
  have hh := Cardinal.mk_le_of_injective hg
  simpa only [Cardinal.mk_arrow,Cardinal.lift_uzero,Cardinal.mk_nat,Cardinal.lift_aleph0] using hh

theorem exercise_P109L012 (A : Type u) :
    (Finite A → #(CountablyInfiniteSubsets A)=0) ∧
    (Infinite A → #(CountablyInfiniteSubsets A)=#A^Cardinal.aleph0) :=
  ⟨fun _ => CountablyInfiniteSubsetsFinite A,
   fun _ => le_antisymm (CountablyInfiniteSubsetsUpper A) (CountablyInfiniteSubsetsLower A)⟩
abbrev CardinalityOfCountablyInfiniteSubsets := exercise_P109L012

end Halmos.NaiveSetTheory.Section25
