import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.ClassEquation
import Mathlib.GroupTheory.CommutingProbability
import Mathlib.GroupTheory.GroupAction.Quotient

noncomputable section
namespace Gallian.ContemporaryAbstractAlgebra.Chapter24
variable {G : Type*} [Group G]

abbrev p418_l17 (a b : G) := IsConj a b
abbrev Conjugacy := @p418_l17

abbrev p418_l20 (a : G) := conjugatesOf a
abbrev ConjugacyClass := @p418_l20

theorem p418_l18 (a b : G) : IsConj a b ↔ ∃ x : G, x * a * x⁻¹ = b := isConj_iff
abbrev ConjugationWitness := @p418_l18

theorem theorem_24_1 [Finite G] (a : G) : Nat.card (ConjClasses.mk a).carrier =
    (Subgroup.centralizer ({ConjAct.toConjAct a} : Set (ConjAct G))).index := by
  rw [← ConjAct.orbit_eq_carrier_conjClasses, ← ConjAct.stabilizer_eq_centralizer]
  exact Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (ConjAct G) a)
abbrev ConjugacyClassSize := @theorem_24_1

theorem p419_l09 [Finite G] (a : G) : Nat.card (ConjClasses.mk a).carrier ∣ Nat.card G := by
  rw [theorem_24_1, ← Nat.card_congr (ConjAct.ofConjAct : ConjAct G ≃* G).toEquiv]
  exact Subgroup.index_dvd_card _
abbrev ConjugacyClassSizeDivides := @p419_l09

theorem p419_l13 (A : Type*) [Group A] [Finite A] :
    ∑ᶠ c : ConjClasses A, c.carrier.ncard = Nat.card A := Group.sum_card_conj_classes_eq_card A
abbrev ClassEquation := @p419_l13

theorem p421_l04 (A : Type*) [Group A] [Finite A] : Nat.card {z : A × A // Commute z.1 z.2} =
    Nat.card (ConjClasses A) * Nat.card A := card_comm_eq_card_conjClasses_mul_card A
abbrev CountCommutingPairs := @p421_l04

theorem p421_l08 (A : Type*) [Group A] [Finite A] :
    commProb A = (Nat.card (ConjClasses A) : ℚ) / Nat.card A := commProb_def' A
abbrev CommutingProbability := @p421_l08

variable {q k : ℕ} [Fact q.Prime]

theorem theorem_24_2 [Finite G] [Nontrivial G] (h : Nat.card G = q ^ k) :
    Nontrivial (Subgroup.center G) := (IsPGroup.of_card h).center_nontrivial
abbrev NontrivialCenter := @theorem_24_2

theorem p420_l12 (h : Nat.card G = q ^ 2) : IsMulCommutative G :=
  IsPGroup.isMulCommutative_of_card_eq_prime_sq h
abbrev PrimeSquareAbelian := @p420_l12

theorem theorem_24_3 [Finite G] (hd : q ^ k ∣ Nat.card G) : ∃ H : Subgroup G, Nat.card H = q ^ k :=
  Sylow.exists_subgroup_card_pow_prime q hd
abbrev PrimePowerSubgroup := @theorem_24_3

abbrev p422_l30 (p : ℕ) [Fact p.Prime] (A : Type*) [Group A] [Finite A] := Sylow p A
abbrev SylowSubgroup := @p422_l30

theorem p423_l04 [Finite G] (hd : q ∣ Nat.card G) : ∃ a : G, orderOf a = q :=
  exists_prime_orderOf_dvd_card' q hd
abbrev Cauchy := @p423_l04

def p423_l15 (H K : Subgroup G) : Prop := ∃ x : G, H = K.map (MulAut.conj x).toMonoidHom
abbrev ConjugateSubgroups := @p423_l15

theorem theorem_24_4 [Finite G] (H : Subgroup G) (h : Nat.card H = q ^ k) :
    ∃ P : Sylow q G, H ≤ P.toSubgroup := (IsPGroup.of_card h).exists_le_sylow
abbrev PrimePowerSubgroupContained := @theorem_24_4

theorem theorem_24_5 [Finite G] (m : ℕ) (h : Nat.card G = q ^ k * m) (_hm : ¬ q ∣ m) :
    Nat.card (Sylow q G) ≡ 1 [MOD q] ∧ Nat.card (Sylow q G) ∣ m ∧
    ∀ P Q : Sylow q G, ∃ g : G, g • P = Q := by
  have P : Sylow q G := Classical.choice inferInstance
  have hd := P.card_dvd_index.trans P.toSubgroup.index_dvd_card
  rw [h] at hd
  have hc := (Nat.Prime.coprime_iff_not_dvd (Fact.out : q.Prime)).mpr (not_dvd_card_sylow q G)
  exact ⟨card_sylow_modEq_one q G, (hc.symm.pow_right k).dvd_of_dvd_mul_left hd,
    fun P Q => MulAction.exists_smul_eq G P Q⟩
abbrev SylowCountAndConjugacy := @theorem_24_5

theorem p425_l05 [Finite G] (P : Sylow q G) : P.Normal ↔ Subsingleton (Sylow q G) := by
  constructor
  · intro h
    letI := P.unique_of_normal h
    infer_instance
  · intro h
    exact P.normal_of_subsingleton
abbrev NormalExactlyWhenUnique := @p425_l05

theorem exercise_24_1 (A : Type*) [Group A] : Equivalence (IsConj : A → A → Prop) :=
  ⟨IsConj.refl, IsConj.symm, IsConj.trans⟩
abbrev ConjugacyEquivalence := @exercise_24_1

theorem exercise_24_4 (a : G) : conjugatesOf a = {a} ↔ a ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h x
    have hx : x * a * x⁻¹ ∈ conjugatesOf a := isConj_iff.mpr ⟨x, rfl⟩
    rw [h, Set.mem_singleton_iff] at hx
    exact mul_inv_eq_iff_eq_mul.mp hx
  · intro h
    ext b
    change IsConj a b ↔ b = a
    constructor
    · intro hb
      obtain ⟨x, rfl⟩ := isConj_iff.mp hb
      rw [h x, mul_inv_cancel_right]
    · rintro rfl
      exact IsConj.refl _
abbrev SingletonConjugacyClass := @exercise_24_4

end Gallian.ContemporaryAbstractAlgebra.Chapter24
