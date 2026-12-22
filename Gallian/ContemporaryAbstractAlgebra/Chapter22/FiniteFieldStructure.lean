import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.IntegralDomain

noncomputable section
namespace Gallian.ContemporaryAbstractAlgebra.Chapter22
variable (q n : ℕ) [Fact q.Prime]

theorem theorem_22_1 (hn : n ≠ 0) : Nat.card (GaloisField q n) = q ^ n ∧
    ∀ (K : Type*) [Field K] [Fintype K], Fintype.card K = q ^ n → Nonempty (K ≃+* GaloisField q n) := by
  refine ⟨GaloisField.card q n hn, ?_⟩
  intro K _ _ h
  letI := Fintype.ofFinite (GaloisField q n)
  exact ⟨FiniteField.ringEquivOfCardEq (h.trans (by
    rw [← Nat.card_eq_fintype_card, GaloisField.card q n hn]))⟩
abbrev PrimePowerFieldClassification := @theorem_22_1

abbrev p398_l23 (p m : ℕ) [Fact p.Prime] (_hm : 0 < m) := GaloisField p m
abbrev FieldOfPrimePowerSize := @p398_l23

theorem p399_l20 (hn : n ≠ 0) : Module.finrank (ZMod q) (GaloisField q n) = n :=
  GaloisField.finrank q hn
abbrev DegreeOverPrimeField := @p399_l20

theorem theorem_22_2 (hn : n ≠ 0) :
    Nonempty (GaloisField q n ≃+ (Fin n → ZMod q)) ∧ IsCyclic (GaloisField q n)ˣ := by
  let b := Module.finBasisOfFinrankEq (ZMod q) (GaloisField q n) (p399_l20 q n hn)
  exact ⟨⟨b.equivFun.toAddEquiv⟩, inferInstance⟩
abbrev AdditiveCoordinatesAndCyclicUnits := @theorem_22_2

theorem p402_l17 (m : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    Nonempty (GaloisField q m →ₐ[ZMod q] GaloisField q n) ↔ m ∣ n := by
  rw [FiniteField.nonempty_algHom_iff_finrank_dvd, GaloisField.finrank q hm, GaloisField.finrank q hn]
abbrev SubfieldEmbeddingCriterion := @p402_l17

theorem exercise_22_11 (hn : n ≠ 0) :
    ∃ σ : GaloisField q n ≃ₐ[ZMod q] GaloisField q n, (∀ a, σ a = a ^ q) ∧ orderOf σ = n := by
  refine ⟨FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod q) (GaloisField q n), ?_, ?_⟩
  · intro a
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card]
  · rw [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, GaloisField.finrank q hn]
abbrev FrobeniusOrder := @exercise_22_11

theorem exercise_22_22 {K : Type*} [Field K] (H : Subgroup Kˣ) [Finite H] : IsCyclic H := inferInstance
abbrev FiniteMultiplicativeSubgroupsCyclic := @exercise_22_22

end Gallian.ContemporaryAbstractAlgebra.Chapter22
