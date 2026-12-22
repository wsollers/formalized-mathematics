import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.Blocks

noncomputable section
namespace Gallian.ContemporaryAbstractAlgebra.Chapter07
open scoped Pointwise
variable {G : Type*} [Group G]

abbrev p153_l11 (a : G) (S : Set G) := a • S
abbrev LeftCoset := @p153_l11

theorem p154_l32 (S : Subgroup G) (a : G) : a ∈ a • (S : Set G) := mem_own_leftCoset S.toSubmonoid a
abbrev RepresentativeMembership := @p154_l32

theorem p154_l33 (S : Subgroup G) (a : G) : a • (S : Set G) = S ↔ a ∈ S :=
  ⟨fun h => by
    have ha := p154_l32 S a
    rw [h] at ha
    exact ha,
    fun h => by simpa using (leftCoset_eq_iff S (x := a) (y := 1)).mpr (by simpa using S.inv_mem h)⟩
abbrev IdentityCosetCriterion := @p154_l33

theorem p154_l36 (S : Subgroup G) (a b : G) :
    a • (S : Set G) = b • (S : Set G) ↔ a⁻¹ * b ∈ S := leftCoset_eq_iff S
abbrev CosetEquality := @p154_l36

theorem theorem_7_1 [Finite G] (H : Subgroup G) :
    Nat.card H ∣ Nat.card G ∧ H.index = Nat.card G / Nat.card H := by
  refine ⟨⟨H.index, H.card_mul_index.symm⟩, ?_⟩
  rw [← H.card_mul_index, Nat.mul_div_cancel_left _ Nat.card_pos]
abbrev Lagrange := @theorem_7_1

theorem p157_l23 [Finite G] (H : Subgroup G) : H.index = Nat.card G / Nat.card H :=
  (theorem_7_1 H).2
abbrev IndexFormula := @p157_l23

theorem p157_l24 [Finite G] (a : G) : orderOf a ∣ Nat.card G := orderOf_dvd_natCard a
abbrev ElementOrderDividesGroupOrder := @p157_l24

theorem p157_l27 {q : ℕ} [Fact q.Prime] (h : Nat.card G = q) : IsCyclic G :=
  isCyclic_of_prime_card h
abbrev PrimeOrderCyclic := @p157_l27

theorem p158_l06 [Finite G] (a : G) : a ^ Nat.card G = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard a)
abbrev GroupCardinalityPower := @p158_l06

abbrev p160_l08 (A : Type*) [Group A] {X : Type*} [MulAction A X] (x : X) :=
  MulAction.stabilizer A x
abbrev PointStabilizer := @p160_l08

abbrev p160_l13 (A : Type*) [Group A] {X : Type*} [MulAction A X] (x : X) :=
  MulAction.orbit A x
abbrev PointOrbit := @p160_l13

theorem theorem_7_3 (A : Type*) [Group A] [Finite A] {X : Type*} [MulAction A X] (x : X) :
    Nat.card A = Nat.card (MulAction.orbit A x) * Nat.card (MulAction.stabilizer A x) := by
  rw [← Nat.card_prod]
  exact (Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup A x)).symm
abbrev OrbitStabilizer := @theorem_7_3

theorem exercise_7_33 (A : Type*) [Group A] {X : Type*} [MulAction A X] :
    (∀ x : X, x ∈ MulAction.orbit A x) ∧ ∀ x y : X,
      MulAction.orbit A x = MulAction.orbit A y ∨ Disjoint (MulAction.orbit A x) (MulAction.orbit A y) :=
  ⟨MulAction.mem_orbit_self, fun x y => MulAction.orbit.eq_or_disjoint x y⟩
abbrev OrbitPartition := @exercise_7_33

end Gallian.ContemporaryAbstractAlgebra.Chapter07
