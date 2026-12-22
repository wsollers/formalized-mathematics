import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Sylow

noncomputable section
namespace Gallian.ContemporaryAbstractAlgebra.Chapter25
variable {G : Type*} [Group G]

def p435_l15 (A : Type*) [Group A] : Prop :=
  ∀ H : Subgroup A, H.Normal → H = ⊥ ∨ H = ⊤
abbrev OnlyTrivialNormalSubgroups := @p435_l15

theorem p435_l16 (A : Type*) [Group A] [Nontrivial A] : IsSimpleGroup A ↔ p435_l15 A := by
  constructor
  · intro h H hn
    exact hn.eq_bot_or_eq_top
  · intro h
    exact { eq_bot_or_eq_top_of_normal := h }
abbrev SimpleGroupCriterion := @p435_l16

theorem p440_l33 [Finite G] (q : ℕ) [Fact q.Prime]
    (h : ∀ d : ℕ, d ∣ Nat.card G → d ≡ 1 [MOD q] → d = 1) (P : Sylow q G) : P.Normal := by
  have hc := h _ (P.card_dvd_index.trans P.toSubgroup.index_dvd_card) (card_sylow_modEq_one q G)
  letI := (Nat.card_eq_one_iff_unique.mp hc).1
  exact P.normal_of_subsingleton
abbrev UniqueSylowFromDivisors := @p440_l33

theorem theorem_25_3 (H : Subgroup G) : ∃ f : G →* Equiv.Perm (G ⧸ H),
    f.ker ≤ H ∧ ∀ N : Subgroup G, N.Normal → N ≤ H → N ≤ f.ker := by
  refine ⟨MulAction.toPermHom G (G ⧸ H), ?_⟩
  rw [← H.normalCore_eq_ker]
  exact ⟨H.normalCore_le, fun _ _ h => Subgroup.normal_le_normalCore.mpr h⟩
abbrev CosetActionAndNormalCore := @theorem_25_3

theorem p444_l19 : IsSimpleGroup (alternatingGroup (Fin 5)) := inferInstance
abbrev AlternatingFiveSimple := @p444_l19

theorem p444_l20 (n : ℕ) (h : 5 ≤ n) : IsSimpleGroup (alternatingGroup (Fin n)) :=
  alternatingGroup.isSimpleGroup (by simpa using h)
abbrev AlternatingGroupsSimple := @p444_l20

end Gallian.ContemporaryAbstractAlgebra.Chapter25
