import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Sylow

noncomputable section
variable {G : Type*} [Group G]
namespace Gorodentsev.Algebra1.Chapter13

theorem p325_l04 {X : Type*} (f : X → G) :
    ∃! g : FreeGroup X →* G, ∀ x, g (FreeGroup.of x) = f x := by
  refine ⟨FreeGroup.lift f, fun _ => FreeGroup.lift_apply_of f, ?_⟩
  intro g hg
  exact DFunLike.ext _ _ fun _ => FreeGroup.lift_unique f g hg
abbrev UniversalFreeGroup := @p325_l04

theorem lemma_13_1 : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
abbrev SimpleAlternatingFive := @lemma_13_1

theorem theorem_13_2 {X : Type*} [Fintype X] [DecidableEq X] (h : 5 ≤ Nat.card X) :
    IsSimpleGroup (alternatingGroup X) := alternatingGroup.isSimpleGroup h
abbrev SimpleAlternating := @theorem_13_2

theorem proposition_13_5 {p : ℕ} [Fact p.Prime] (hg : IsPGroup p G) (X : Type*) [Finite X] [MulAction G X]
    (h : ¬p ∣ Nat.card X) : (MulAction.fixedPoints G X).Nonempty :=
  hg.nonempty_fixed_point_of_prime_not_dvd_card X h
abbrev PrimePowerFixedPoint := @proposition_13_5

theorem p345_l38 {p : ℕ} [Fact p.Prime] [Finite G] [Nontrivial G] (h : IsPGroup p G) :
    Nontrivial (Subgroup.center G) := h.center_nontrivial
abbrev NontrivialCenter := @p345_l38

theorem exercise_13_23 {p : ℕ} [Fact p.Prime] (h : Nat.card G = p ^ 2) : IsMulCommutative G :=
  IsPGroup.isMulCommutative_of_card_eq_prime_sq h
abbrev PrimeSquareOrder := @exercise_13_23

theorem corollary_13_1 {p : ℕ} [Fact p.Prime] [Finite G] (P : Sylow p G) :
    Nat.card (Sylow p G) ∣ P.index ∧ Nat.ModEq p (Nat.card (Sylow p G)) 1 :=
  ⟨P.card_dvd_index, card_sylow_modEq_one p G⟩
abbrev SylowCount := @corollary_13_1

end Gorodentsev.Algebra1.Chapter13
