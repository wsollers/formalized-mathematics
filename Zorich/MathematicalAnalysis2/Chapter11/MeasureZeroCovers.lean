import Zorich.MathematicalAnalysis2.Chapter11.CoordinateIntervals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace Zorich.MathematicalAnalysis2.Chapter11
open Set

variable {n : ℕ}

theorem CoordinateInterval.volume_nonneg (I : CoordinateInterval n) : 0 ≤ I.volume :=
  Finset.prod_nonneg fun i _ => sub_nonneg.mpr (I.ordered i)

-- PDF 127:4–8. The index type may be empty, finite, or countably
-- infinite. Require convergence explicitly when using a real sum.
def definition_11_1_9 (E : Set (Fin n → ℝ)) : Prop :=
  ∀ ε > (0 : ℝ), ∃ (κ : Type) (_ : Countable κ) (J : κ → CoordinateInterval n),
    E ⊆ (⋃ k, (J k).points) ∧ Summable (fun k => (J k).volume) ∧
      ∑' k, (J k).volume ≤ ε

abbrev MeasureZero := @definition_11_1_9

private theorem sumCoverBounds {ι : Type} {κ : ι → Type}
    (v : Sigma κ → ℝ) (nonnegative : ∀ p, 0 ≤ v p)
    (converges : ∀ i, Summable fun k => v ⟨i,k⟩)
    {ε : ℝ} {share : ℕ → ℝ} (sharePositive : ∀ m, 0 < share m) (total : HasSum share ε)
    {number : ι → ℕ} (distinct : Function.Injective number)
    (small : ∀ i, ∑' k, v ⟨i,k⟩ ≤ share (number i)) :
    Summable v ∧ ∑' p, v p ≤ ε := by
  -- All terms are nonnegative. Summing first over each cover
  -- gives a convergent series bounded by the geometric series.
  let row := fun i => ∑' k, v ⟨i,k⟩
  have rows : Summable row :=
    Summable.of_nonneg_of_le (fun i => tsum_nonneg fun k => nonnegative ⟨i,k⟩)
      small (total.summable.comp_injective distinct)
  have bound : ∑' i, row i ≤ ε :=
    (rows.tsum_le_tsum_of_inj number distinct (fun m _ => (sharePositive m).le)
      small total.summable).trans_eq total.tsum_eq
  have summable : Summable v := (summable_sigma_of_nonneg nonnegative).mpr ⟨converges, rows⟩
  exact ⟨summable, summable.tsum_sigma.trans_le bound⟩

-- PDF 127:10–11, 14–16. Number the sets starting at zero and
-- allot successive bounds ε/2, ε/4, ... as in §6.1.3(d).
theorem lemma_11_1_2_b {ι : Type} [Countable ι] (E : ι → Set (Fin n → ℝ))
    (null : ∀ i, MeasureZero (E i)) : MeasureZero (⋃ i, E i) := by
  intro ε positive
  obtain ⟨number, distinct⟩ := Countable.exists_injective_nat ι
  let share := fun m : ℕ => ε / 2 / 2 ^ m
  have sharePositive (m) : 0 < share m := by unfold share; positivity
  have total : HasSum share ε := hasSum_geometric_two' ε
  choose κ countable J covers converges small using fun i => null i _ (sharePositive (number i))
  letI : ∀ i, Countable (κ i) := countable
  let boxes := fun p : Sigma κ => J p.1 p.2
  have cover : (⋃ i, E i) ⊆ ⋃ p, (boxes p).points := by
    intro x member
    obtain ⟨i, inside⟩ := mem_iUnion.mp member
    obtain ⟨k, cell⟩ := mem_iUnion.mp (covers i inside)
    exact mem_iUnion.mpr ⟨⟨i,k⟩, cell⟩
  exact ⟨Sigma κ, inferInstance, boxes, cover,
    sumCoverBounds (fun p => (boxes p).volume) (fun p => (boxes p).volume_nonneg)
      converges sharePositive total distinct small⟩

abbrev CountableUnionOfMeasureZeroSets := @lemma_11_1_2_b

-- PDF 127:12, 14–16. Every interval cover of E also covers F.
-- Keep the same family and its convergent series of volumes.
theorem lemma_11_1_2_c {E F : Set (Fin n → ℝ)} (null : MeasureZero E)
    (subset : F ⊆ E) : MeasureZero F := by
  intro ε positive
  obtain ⟨κ, countable, J, cover, converges, bound⟩ := null ε positive
  exact ⟨κ, countable, J, subset.trans cover, converges, bound⟩

abbrev SubsetOfMeasureZeroHasMeasureZero := @lemma_11_1_2_c

end Zorich.MathematicalAnalysis2.Chapter11
