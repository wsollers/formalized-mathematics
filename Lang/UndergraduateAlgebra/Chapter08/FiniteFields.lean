import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.GroupTheory.Exponent
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

noncomputable section

namespace Lang.UndergraduateAlgebra.Chapter08

open Polynomial Module

theorem p322_l06 (p : ℕ) [Fact p.Prime] (f : ZMod p →+* ZMod p) : f = RingHom.id _ :=
  RingHom.ext_zmod _ _
abbrev PrimeFieldEndomorphism := @p322_l06

theorem theorem_1_1 (K : Type*) [Field K] [Fintype K] (p : ℕ) [CharP K p] :
    ∃ n : ℕ+, Nat.Prime p ∧ Fintype.card K = p ^ (n : ℕ) := FiniteField.card K p
abbrev PrimePowerCardinality := @theorem_1_1

theorem p322_l19 {K : Type*} [Field K] [Fintype K] (x : K) : x ^ Fintype.card K = x :=
  FiniteField.pow_card x
abbrev CardinalPower := @p322_l19

theorem p322_l29 (K : Type*) [Field K] [Fintype K] :
    (X ^ Fintype.card K - X : K[X]).roots = Finset.univ.val := FiniteField.roots_X_pow_card_sub_X K
abbrev DistinctFiniteFieldRoots := @p322_l29

theorem theorem_1_2 (F K : Type*) [Field F] [Field K] [Algebra F K] [Fintype K] :
    IsSplittingField F K (X ^ Fintype.card K - X) := inferInstance
abbrev FiniteSplittingField := @theorem_1_2

theorem p323_l04 {K L : Type*} [Field K] [Field L] [Fintype K] [Fintype L]
    (h : Fintype.card K = Fintype.card L) : Nonempty (K ≃+* L) :=
  ⟨FiniteField.ringEquivOfCardEq h⟩
abbrev SameSizeIsomorphism := @p323_l04

theorem p323_l19_existence (p n : ℕ) [Fact p.Prime] (hn : n ≠ 0) : Nat.card (GaloisField p n) = p ^ n :=
  GaloisField.card p n hn
abbrev ExistenceAtPrimePowerSize := @p323_l19_existence

theorem theorem_2_1 (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Finite K] [Algebra (ZMod p) K] :
    ∃ e : K ≃ₐ[ZMod p] K, ∀ x, e x = x ^ p := by
  refine ⟨FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K, fun x => ?_⟩
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card]
abbrev FrobeniusAutomorphism := @theorem_2_1

theorem theorem_2_2 (F K : Type*) [Field F] [Field K] [Fintype F] [Finite K] [Algebra F K] :
    orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic F K) = finrank F K :=
  FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic F K
abbrev FrobeniusOrder := @theorem_2_2

theorem theorem_2_3 (F K L : Type*) [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L]
    [Finite K] [Finite L] : Nonempty (K →ₐ[F] L) ↔ finrank F K ∣ finrank F L :=
  FiniteField.nonempty_algHom_iff_finrank_dvd
abbrev SubfieldDegreeCriterion := @theorem_2_3

theorem theorem_2_4 (F K : Type*) [Field F] [Field K] [Fintype F] [Finite K] [Algebra F K] :
    Function.Bijective (fun i : Fin (finrank F K) =>
      FiniteField.frobeniusAlgEquivOfAlgebraic F K ^ (i : ℕ)) :=
  FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F K
abbrev AutomorphismsByFrobenius := @theorem_2_4

theorem p327_l05 (F K : Type*) [Field F] [Field K] [Finite K] [Algebra F K] :
    ∃ a : K, IntermediateField.adjoin F ({a} : Set K) = ⊤ :=
  Field.exists_primitive_element_of_finite_top F K
abbrev FinitePrimitiveElement := @p327_l05

theorem theorem_3_1 (K : Type*) [Field K] [Finite K] : IsCyclic Kˣ := inferInstance
abbrev MultiplicativeGroupCyclic := @theorem_3_1

theorem lemma_3_2 {G : Type*} [CommGroup G] [Finite G] (z : G)
    (hz : ∀ x : G, orderOf x ≤ orderOf z) (y : G) : orderOf y ∣ orderOf z := by
  have he : Monoid.ExponentExists G := Monoid.ExponentExists.of_finite
  obtain ⟨x, hx⟩ := Monoid.exists_orderOf_eq_exponent he
  have h : orderOf z = Monoid.exponent G :=
    le_antisymm (Monoid.orderOf_le_exponent he z) (hx ▸ hz x)
  rw [h]
  exact Monoid.order_dvd_exponent y
abbrev MaximalOrderIsExponent := @lemma_3_2

theorem p328_l10 (p : ℕ) [Fact p.Prime] : ∃ a : (ZMod p)ˣ, ∀ x, x ∈ Subgroup.zpowers a :=
  IsCyclic.exists_generator
abbrev PrimitiveResidueClass := @p328_l10

theorem theorem_5_1 (n : ℕ) [NeZero n] (L : Type*) [Field L] [Algebra ℚ L] [IsCyclotomicExtension {n} ℚ L] :
    Nonempty ((L ≃ₐ[ℚ] L) ≃* (ZMod n)ˣ) :=
  ⟨IsCyclotomicExtension.autEquivPow L (cyclotomic.irreducible_rat (Nat.pos_of_ne_zero (NeZero.ne n)))⟩
abbrev CyclotomicAutomorphisms := @theorem_5_1

theorem p327_l10 {A : Type*} [AddCommGroup A] (x y : A) (h : (addOrderOf x).Coprime (addOrderOf y)) :
    addOrderOf (x + y) = addOrderOf x * addOrderOf y := by
  have hc : AddCommute x y := add_comm x y
  exact hc.addOrderOf_add_eq_mul_addOrderOf_of_coprime h
abbrev CoprimeAdditivePeriods := @p327_l10

theorem p331_l18 {n : ℕ} (h : 0 < n) : Irreducible (cyclotomic n ℚ) := cyclotomic.irreducible_rat h
abbrev RationalCyclotomicIrreducibility := @p331_l18

end Lang.UndergraduateAlgebra.Chapter08
