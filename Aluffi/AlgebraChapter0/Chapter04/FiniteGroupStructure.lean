import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.RingTheory.IntegralDomain

noncomputable section
variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
namespace Aluffi.AlgebraChapter0.Chapter04

theorem corollary_4_1_3 [Finite G] (h : IsPGroup p G) (S : Type*) [Finite S] [MulAction G S] :
    Nat.card (MulAction.fixedPoints G S) ≡ Nat.card S [MOD p] :=
  (h.card_modEq_card_fixedPoints S).symm
abbrev FixedPointCongruence := @corollary_4_1_3

theorem lemma_4_1_5 (K : Type*) [Group K] [Finite K] [IsCyclic (K ⧸ Subgroup.center K)] :
    IsMulCommutative K := isMulCommutative_of_isCyclic_quotient_center_self K
abbrev CyclicCentralQuotient := @lemma_4_1_5

theorem corollary_4_1_9 [Finite G] [Nontrivial G] (h : IsPGroup p G) : Nontrivial (Subgroup.center G) :=
  h.center_nontrivial
abbrev NontrivialCenter := @corollary_4_1_9

theorem exercise_4_1_1 [Finite G] (h : IsPGroup p G) (S : Type*) [Finite S] [MulAction G S]
    (hs : ¬ p ∣ Nat.card S) : (MulAction.fixedPoints G S).Nonempty :=
  h.nonempty_fixed_point_of_prime_not_dvd_card S hs
abbrev FixedPointExistence := @exercise_4_1_1

theorem theorem_4_2_1 [Finite G] (h : p ∣ Nat.card G) : ∃ x : G, orderOf x = p :=
  exists_prime_orderOf_dvd_card' p h
abbrev CauchyElement := @theorem_4_2_1

theorem theorem_4_2_5 (K : Type*) [Group K] [Finite K] (q : ℕ) [Fact q.Prime] :
    ∃ P : Sylow q K, Nat.card P = q ^ (Nat.card K).factorization q := by
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow q K))
  exact ⟨P, P.card_eq_multiplicity⟩
abbrev SylowExistence := @theorem_4_2_5

theorem proposition_4_2_6 [Finite G] {k : ℕ} (h : p ^ k ∣ Nat.card G) :
    ∃ K : Subgroup G, Nat.card K = p ^ k := Sylow.exists_subgroup_card_pow_prime p h
abbrev PrimePowerSubgroup := @proposition_4_2_6

theorem theorem_4_2_8 [Finite G] (P : Sylow p G) (H : Subgroup G) (h : IsPGroup p H) :
    ∃ g : G, H ≤ ((g • P : Sylow p G) : Subgroup G) := by
  obtain ⟨Q, hQ⟩ := h.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
  exact ⟨g, by rw [hg]; exact hQ⟩
abbrev SylowContainment := @theorem_4_2_8

theorem p222_l23 [Finite G] (P : Sylow p G) :
    Nat.card (Sylow p G) ∣ P.index ∧ Nat.card (Sylow p G) ≡ 1 [MOD p] :=
  ⟨P.card_dvd_index, Sylow.card_sylow_modEq_one p G⟩
abbrev SylowNumber := @p222_l23

theorem corollary_4_3_13 (N : Subgroup G) [N.Normal] : IsSolvable G ↔ IsSolvable N ∧ IsSolvable (G ⧸ N) := by
  constructor
  · intro h
    exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨hN, hQ⟩
    exact solvable_of_ker_le_range N.subtype (QuotientGroup.mk' N)
      (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype])
abbrev SolvabilityExtension := @corollary_4_3_13

theorem lemma_4_4_2 {A : Type*} {σ τ : Equiv.Perm A} (h : Equiv.Perm.Disjoint σ τ) :
    Commute σ τ := h.commute
abbrev DisjointPermutationsCommute := @lemma_4_4_2

theorem proposition_4_4_6 {A : Type*} [Fintype A] [DecidableEq A] (σ τ : Equiv.Perm A) :
    IsConj σ τ ↔ σ.cycleType = τ.cycleType := Equiv.Perm.isConj_iff_cycleType_eq
abbrev PermutationConjugacy := @proposition_4_4_6

theorem theorem_4_4_20 {A : Type*} [Fintype A] [DecidableEq A] (h : 5 ≤ Nat.card A) :
    IsSimpleGroup (alternatingGroup A) := alternatingGroup.isSimpleGroup h
abbrev AlternatingSimplicity := @theorem_4_4_20

theorem corollary_4_4_21 (A : Type*) [Finite A] (h : 5 ≤ Cardinal.mk A) :
    ¬ IsSolvable (Equiv.Perm A) := Equiv.Perm.not_solvable A h
abbrev SymmetricNonsolvability := @corollary_4_4_21

theorem theorem_4_6_10 {F : Type*} [Field F] (H : Subgroup Fˣ) [Finite H] : IsCyclic H := inferInstance
abbrev FiniteUnitSubgroupCyclic := @theorem_4_6_10

end Aluffi.AlgebraChapter0.Chapter04
