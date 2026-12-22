import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Sylow

noncomputable section
namespace Gallian.ContemporaryAbstractAlgebra.Chapter11
open scoped DirectSum

theorem p233_l15 (A : Type*) [AddCommGroup A] [Finite A] :
    ∃ (ι : Type) (_ : Fintype ι) (q : ι → ℕ) (_ : ∀ i, Nat.Prime (q i)) (e : ι → ℕ),
      Nonempty (A ≃+ ⨁ i, ZMod (q i ^ e i)) :=
  AddCommGroup.equiv_directSum_zmod_of_finite A
abbrev PrimePowerDecomposition := @p233_l15

theorem p233_l19 (A : Type*) [CommGroup A] [Finite A] :
    ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℕ),
      (∀ i, 1 < n i) ∧ Nonempty (A ≃* ((i : ι) → Multiplicative (ZMod (n i)))) :=
  CommGroup.equiv_prod_multiplicative_zmod_of_finite A
abbrev CyclicProductDecomposition := @p233_l19

theorem p240_l40 (A : Type*) [CommGroup A] [Finite A] {q e : ℕ}
    (_hq : Nat.Prime q) (_h : Nat.card A = q ^ e) :
    ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℕ),
      (∀ i, 1 < n i) ∧ Nonempty (A ≃* ((i : ι) → Multiplicative (ZMod (n i)))) :=
  p233_l19 A
abbrev PrimePowerCyclicFactors := @p240_l40

theorem supplement_11_12 {G : Type*} [Group G] {ι : Type*} (H : ι → Subgroup G)
    (h : ∀ i, (H i).Normal) : (⨅ i, H i).Normal := Subgroup.normal_iInf_normal h
abbrev NormalIntersection := @supplement_11_12

end Gallian.ContemporaryAbstractAlgebra.Chapter11
