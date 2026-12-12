import Abbott.UnderstandingAnalysis.Chapter01.CantorPowerSet
import Mathlib.Computability.Halting

namespace Abbott.UnderstandingAnalysis.Chapter01
open Cardinal
universe u

theorem definition_P049L019 (X Y : Type u) : Cardinal.mk X = Cardinal.mk Y ↔ Nonempty (X ≃ Y) :=
  Cardinal.eq
abbrev CardinalEqualityMeansEquinumerosity := definition_P049L019

theorem definition_P049L028 (X Y : Type u) : Cardinal.mk X ≤ Cardinal.mk Y ↔ Nonempty (X ↪ Y) :=
  Cardinal.le_def X Y
abbrev CardinalOrderMeansEmbedding := definition_P049L028

theorem definition_P049L029 (X Y : Type u) : Cardinal.mk X < Cardinal.mk Y ↔
    Nonempty (X ↪ Y) ∧ ¬ Nonempty (X ≃ Y) := by
  rw [lt_iff_le_and_ne,Cardinal.le_def X Y,ne_eq,Cardinal.eq]
abbrev StrictCardinalOrderMeansEmbeddingWithoutEquivalence := definition_P049L029

theorem theorem_P049L031 (A : Type u) : Cardinal.mk A < Cardinal.mk (Set A) := by
  rw [Cardinal.mk_set]
  exact Cardinal.cantor _
abbrev EverySetSmallerThanItsPowerSet := theorem_P049L031

def IteratedRealPowerSet : ℕ → Type
  | 0 => ℝ
  | n+1 => Set (IteratedRealPowerSet n)

theorem theorem_P049L014 : StrictMono (fun n => Cardinal.mk (IteratedRealPowerSet n)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact theorem_P049L031 _
abbrev IteratedPowerSetsGiveStrictCardinalHierarchy := theorem_P049L014

theorem theorem_P049L033 (c : Cardinal.{u}) : ∃ d : Cardinal.{u}, c < d :=
  ⟨2^c,Cardinal.cantor c⟩
abbrev NoLargestCardinal := theorem_P049L033

theorem theorem_P049L041 (X Y : Type u) (hXY : Cardinal.mk X ≤ Cardinal.mk Y)
    (hYX : Cardinal.mk Y ≤ Cardinal.mk X) : Cardinal.mk X = Cardinal.mk Y := le_antisymm hXY hYX
abbrev CardinalOrderAntisymmetric := theorem_P049L041

theorem theorem_P050L006 : Cardinal.mk ℕ+ = ℵ₀ := Cardinal.mk_pnat
abbrev PositiveNaturalsHaveAlephZeroCardinality := theorem_P050L006

theorem theorem_P050L009 (X : Type u) : Cardinal.mk X < ℵ₀ ↔ Finite X :=
  Cardinal.lt_aleph0_iff_finite
abbrev SmallerThanAlephZeroMeansFinite := theorem_P050L009

theorem theorem_P050L010 :
    Cardinal.mk ℝ = 𝔠 ∧ Cardinal.mk (Set.Ioo (0 : ℝ) 1) = 𝔠 ∧ ℵ₀ < 𝔠 :=
  ⟨Cardinal.mk_real,Cardinal.mk_Ioo_real (by norm_num),Cardinal.aleph0_lt_continuum⟩
abbrev ContinuumCardinalityAndStrictCountableBound := theorem_P050L010

/-- The source presents this as a conjecture, not as a theorem to assume. -/
def definition_P050L013 : Prop := ¬ ∃ c : Cardinal.{0}, ℵ₀ < c ∧ c < 𝔠
abbrev ContinuumHypothesis := definition_P050L013

theorem theorem_P050L029 (n : ℕ) :
    ¬ ComputablePred (fun c : Nat.Partrec.Code => (Nat.Partrec.Code.eval c n).Dom) :=
  ComputablePred.halting_problem n
abbrev HaltingProblemHasNoGeneralDecisionAlgorithm := theorem_P050L029

end Abbott.UnderstandingAnalysis.Chapter01
