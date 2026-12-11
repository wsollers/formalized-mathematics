import Kaplansky.SetTheoryAndMetricSpaces.Section1_5.InvariantPartition
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.Real.Cardinality
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Order.Cofinal

noncomputable section
set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section2_1
universe u v
variable {α : Type u} {ι : Type v}

abbrev countablyInfinite := Denumerable
abbrev CountablyInfinite := countablyInfinite
abbrev countable := @Set.Countable
abbrev CountableSet := @countable
abbrev algebraic (x : ℝ) := IsAlgebraic ℚ x
abbrev RealAlgebraicNumber := algebraic
abbrev polynomialDegree := @Polynomial.degree
abbrev PolynomialDegree := @polynomialDegree
abbrev transcendental (x : ℝ) := Transcendental ℚ x
abbrev RealTranscendentalNumber := transcendental
abbrev cofinal := @IsCofinal
abbrev CofinalSubset := @cofinal
abbrev denseOrder := @DenselyOrdered
abbrev DenseLinearOrder := @denseOrder

theorem theorem_1 [Countable ι] (A : ι → Set α) (hA : ∀ i, (A i).Countable) :
    (⋃ i, A i).Countable := Set.countable_iUnion hA
abbrev CountableUnionOfCountableSetsIsCountable := @theorem_1

theorem theorem_2 : Countable ℤ := inferInstance
abbrev IntegersAreCountable := theorem_2

theorem theorem_3 : Countable ℚ := inferInstance
abbrev RationalNumbersAreCountable := theorem_3

theorem theorem_4 : Set.Countable {x : ℝ | IsAlgebraic ℚ x} := Algebraic.countable ℚ ℝ
abbrev AlgebraicNumbersAreCountable := theorem_4

theorem theorem_5 : ¬ (Set.univ : Set ℝ).Countable := Cardinal.not_countable_real
abbrev RealNumbersAreUncountable := theorem_5

theorem infiniteContainsCountablyInfinite [Infinite α] :
    ∃ S : Set α, Nonempty (ℕ+ ≃ S) := by
  let f := Infinite.natEmbedding α
  exact ⟨Set.range f, ⟨Equiv.pnatEquivNat.trans (Equiv.ofInjective f f.injective)⟩⟩
abbrev InfiniteContainsCountablyInfinite := @infiniteContainsCountablyInfinite

theorem subsetCountable {A B : Set α} (hB : B.Countable) (hAB : A ⊆ B) :
    A.Countable := hB.mono hAB
abbrev SubsetOfCountableIsCountable := @subsetCountable

theorem algebraicIntegerCoefficients (x : ℝ) : IsAlgebraic ℚ x ↔ IsAlgebraic ℤ x :=
  (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).symm
abbrev AlgebraicIffIntegerPolynomial := algebraicIntegerCoefficients

theorem integerPolynomialsCountable : Countable (Polynomial ℤ) := by
  apply Cardinal.mk_le_aleph0_iff.mp
  exact Polynomial.cardinalMk_le_max.trans (max_le Cardinal.mk_le_aleph0 le_rfl)
abbrev IntegerPolynomialsAreCountable := integerPolynomialsCountable

theorem fixedDegreePolynomialsCountable (n : ℕ) :
    Set.Countable {p : Polynomial ℤ | p.degree = n} := by
  letI := integerPolynomialsCountable
  exact Set.to_countable _
abbrev FixedDegreePolynomialsAreCountable := fixedDegreePolynomialsCountable

theorem transcendentalsUncountable :
    ¬ Set.Countable {x : ℝ | Transcendental ℚ x} ∧ ∃ x : ℝ, Transcendental ℚ x := by
  have hn : ¬ Set.Countable {x : ℝ | Transcendental ℚ x} := by
    intro h
    apply theorem_5
    convert theorem_4.union h using 1
    ext x
    simp [Transcendental, or_not]
  refine ⟨hn, ?_⟩
  by_contra h
  apply hn
  have he : {x : ℝ | Transcendental ℚ x} = ∅ := Set.eq_empty_iff_forall_notMem.mpr (by simpa using h)
  rw [he]
  exact Set.countable_empty
abbrev UncountablyManyTranscendentalReals := transcendentalsUncountable
end Kaplansky.SetTheoryAndMetricSpaces.Section2_1
